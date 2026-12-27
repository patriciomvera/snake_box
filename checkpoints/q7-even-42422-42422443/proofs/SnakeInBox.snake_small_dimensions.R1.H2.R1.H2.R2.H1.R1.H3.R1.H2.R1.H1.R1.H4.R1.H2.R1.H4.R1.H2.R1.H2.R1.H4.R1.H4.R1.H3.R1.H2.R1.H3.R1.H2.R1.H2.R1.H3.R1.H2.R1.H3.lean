import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s38274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 990868890009763852) (lf 57349)) (node (lf 90067113590792198824411146) (lf 16643981379) (lf 9002920942854914785348) (lf 90067113590792198824411146)) (node (lf 1941725) (lf 113261777895476) (lf 1941725) (lf 1941725)) (node (lf 8255283307) (lf 122608700391460) (lf 8255283307) (lf 8255283307))) (node (node (lf 13490004103) (lf 3473723) (lf 909820588183601188) (lf 13490004103)) (node (lf 133603213615283) (lf 900827140340645946) (lf 133603213615283) (lf 133603213615283)) (node (lf 12544308436063486623812) (lf 900814489111822380) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1974511) (lf 1004413779926663224) (lf 1974511) (lf 1974511))) (node (node (lf 1187981) (lf 3342691) (lf 7969822193439333613606) (lf 1187981)) (node (lf 32439015923739) (lf 7379400270195359711248) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407855771) (lf 8043708267617806041160) (lf 138003407855771) (lf 138003407855771)) (node (lf 9150697582724241866934) (lf 1044946171204460618) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129505521677) (lf 10469269532) (lf 9003074055346641010738) (lf 51129505521677)) (node (lf 118211393151111) (lf 9297933718055750565916) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990887) (lf 747672311309844488) (lf 1990887) (lf 1990887)) (node (lf 68727329235005) (lf 7305676339897124077576) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1138823) (lf 3408145) (lf 6789203536828359393292) (lf 1138823)) (node (lf 33538124898341) (lf 963877534184423468) (lf 8117540278809540624454) (lf 33538124898341)) (node (lf 16040714439) (lf 109963645616186) (lf 16040714439) (lf 16040714439)) (node (lf 16846250155) (lf 134155384815652) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3260743) (lf 909828284765110308) (lf 11476885643)) (node (lf 64325524332597) (lf 109962102210632) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164807) (lf 9150548925446248644652) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 122609103093820) (lf 16443662547) (lf 16443662547))) (node (node (lf 1482899) (lf 3482023) (lf 7969822195638356869162) (lf 1482899)) (node (lf 33539064438813) (lf 136349106503696) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718556701) (lf 963883575726997582) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955257345633878072) (lf 990910671653404760) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 221207) (lf 981874339434151964) (lf 7969885253729721565240) (lf 221207)) (node (lf 57730333745161) (lf 9150485866255372320796) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 972852292678778888) (lf 7315693605) (lf 7315693605)) (node (lf 1153060609204256988) (lf 7748461248061741924360) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 1044912086343712780) (lf 4630814725)) (node (lf 25841409253391) (lf 1080971124630487086) (lf 9003074068540780544074) (lf 25841409253391)) (node (lf 15101141137) (lf 131955220676686) (lf 15101141137) (lf 15101141137)) (node (lf 16980517101) (lf 1098969576328912934) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537246853) (lf 3227987) (lf 891820483057057828) (lf 10537246853)) (node (lf 65424767508519) (lf 117653516222499) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526963769429) (lf 8043681235024925491252) (lf 66526963769429) (lf 66526963769429)) (node (lf 112434676557187077582389300) (lf 1004418178778546244) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159239) (lf 3375485) (lf 8117477213021594533930) (lf 12282159239)) (node (lf 1597507) (lf 9298059812248247402512) (lf 1597507) (lf 1597507)) (node (lf 794719) (lf 1080981565829988436) (lf 794719) (lf 794719)) (node (lf 9445854497302812360888) (lf 1062977062656868447) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6509830173) (lf 13087653934) (lf 891820483057057852) (lf 6509830173)) (node (lf 15638143177) (lf 9150593952646429409308) (lf 15638143177) (lf 15638143177)) (node (lf 6912794663) (lf 801717705861644300) (lf 6912794663) (lf 6912794663)) (node (lf 2056439) (lf 7748515291257270468616) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 8707836057283482812428) (lf 11208351879)) (node (lf 1417361) (lf 1080962877555081268) (lf 9003074085033454960744) (lf 1417361)) (node (lf 1089990970954113218) (lf 131956428636256) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040943823) (lf 1004413779524010034) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 3277149) (lf 990907372917112868) (lf 11745222791)) (node (lf 1107986125593821334) (lf 1008923977362178134) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1794139) (lf 9298239976024551850036) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 972886377539240006) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959660571) (lf 119859854393379) (lf 1062947375842558002) (lf 3959660571)) (node (lf 15369576645) (lf 102265050841116) (lf 15369576645) (lf 15369576645)) (node (lf 843877) (lf 9150593986731289870426) (lf 843877) (lf 843877)) (node (lf 16980599019) (lf 8707493781512778776584) (lf 16980599019) (lf 16980599019))) (node (node (lf 30239724199943) (lf 13825065027) (lf 1044953867785797692) (lf 30239724199943)) (node (lf 15772377291) (lf 136350985551916) (lf 15772377291) (lf 15772377291)) (node (lf 66527500738633) (lf 990868890211549196) (lf 66527500738633) (lf 66527500738633)) (node (lf 17249050849) (lf 9002983960264349253640) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 548869) (lf 3482023) (lf 6272640659568023879692) (lf 548869)) (node (lf 102816082665643) (lf 16912449603) (lf 9002956971651933814852) (lf 102816082665643)) (node (lf 14832672909) (lf 123157382692916) (lf 14832672909) (lf 14832672909)) (node (lf 7449960491) (lf 122609103093796) (lf 7449960491) (lf 7449960491))) (node (node (lf 1138699) (lf 3277117) (lf 1044928579017981988) (lf 1138699)) (node (lf 8929061901273753084066) (lf 963872585778118714) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106587207) (lf 8855337969871575646252) (lf 48934106587207) (lf 48934106587207)) (node (lf 1974509) (lf 1004421476508172344) (lf 1974509) (lf 1974509))) (node (node (lf 5570256915) (lf 3342697) (lf 1044926379994873894) (lf 5570256915)) (node (lf 102816351084699) (lf 94567664025616) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 1008916274136907848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528440295481) (lf 1098989367538212938) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10478164998020239958042) (lf 774708756574732316) (lf 990893079265771576) (lf 10478164998020239958042)) (node (lf 8486466154191170060422) (lf 8264952078723155656732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 828737104602660872) (lf 1925315) (lf 1925315)) (node (lf 114852675792889672121417788) (lf 6789203534629336137736) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1204363) (lf 3375389) (lf 7231952416195958210572) (lf 1204363)) (node (lf 59927477723179) (lf 1008913530458210348) (lf 9003002008747719229510) (lf 59927477723179)) (node (lf 1695945) (lf 136351925076026) (lf 1695945) (lf 1695945)) (node (lf 68727060930667) (lf 882796792805621798) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1155085) (lf 3195211) (lf 1044936275599491108) (lf 1155085)) (node (lf 11363716799950764785700) (lf 1008916278633300040) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8191327264458147414166) (lf 9150593961442522431532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315731) (lf 120952655151164) (lf 16846315731) (lf 16846315731))) (node (node (lf 98966516678788) (lf 3195253) (lf 972870983906459690) (lf 98966516678788)) (node (lf 68723570810925) (lf 8264916043329066860560) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839492372788973043740) (lf 1135020364117213262) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 136905775456441) (lf 1062968266563772504) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 778263) (lf 1008913529384468508) (lf 9002920936257845018680) (lf 778263)) (node (lf 110514274869385) (lf 8265069172313467502620) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906709733) (lf 1044909887320743944) (lf 15906709733) (lf 15906709733)) (node (lf 1056863) (lf 8707691939896383438856) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1155205) (lf 3162407) (lf 7969876222341210996748) (lf 1155205)) (node (lf 11142328850567594819598) (lf 837768497676632116) (lf 8560280157574954451026) (lf 11142328850567594819598)) (node (lf 63227757764691) (lf 14630469716) (lf 63227757764691) (lf 63227757764691)) (node (lf 15906676909) (lf 1004411579963850794) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973579) (lf 3424597) (lf 990899676335603748) (lf 1140973579)) (node (lf 65424633258007) (lf 119852807913507) (lf 65424633258007) (lf 65424633258007)) (node (lf 12691792317210438565960) (lf 7896134304032744914996) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905641320629) (lf 990899676537126980) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1515671) (lf 3506557) (lf 8707854088174666743850) (lf 1515671)) (node (lf 680003) (lf 1008885487811330064) (lf 680003) (lf 680003)) (node (lf 1843423) (lf 1080983764853276756) (lf 1843423) (lf 1843423)) (node (lf 9445854496202495295672) (lf 1099005867393450088) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 319523) (lf 13087703092) (lf 1044942872669356092) (lf 319523)) (node (lf 8560262138234951729288) (lf 9298275991627431346204) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 76972189777932) (lf 15638257831) (lf 15638257831)) (node (lf 2023647) (lf 8707745983091911983112) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13356032135) (lf 3227955) (lf 8707908114877520871436) (lf 13356032135)) (node (lf 1466419) (lf 837769597188259894) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 138554572243056) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8855513644349823500462) (lf 990889780932476978) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 3375457) (lf 1062968266563715108) (lf 1187857)) (node (lf 171531867463734) (lf 1008926176385433690) (lf 171531867463734) (lf 171531867463734)) (node (lf 67626206978123) (lf 9298059835337991585850) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986896951) (lf 1044943972181205062) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537361555) (lf 13087408144) (lf 9002893911361545863218) (lf 10537361555)) (node (lf 47834058006599) (lf 117658213859356) (lf 47834058006599) (lf 47834058006599)) (node (lf 942183) (lf 9298276029010826690656) (lf 942183) (lf 942183)) (node (lf 16846315707) (lf 74770817515528) (lf 16846315707) (lf 16846315707))) (node (node (lf 10847144912192639614982) (lf 14362632278) (lf 1062970465587003452) (lf 10847144912192639614982)) (node (lf 1810635) (lf 102266258800686) (lf 1810635) (lf 1810635)) (node (lf 13282196222757368004680) (lf 1062926485121916940) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 2105593) (lf 9003056017858387312648) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 6789167508031340363788) (lf 155659)) (node (lf 102816082649227) (lf 819749701120606252) (lf 8560280149878373056580) (lf 102816082649227)) (node (lf 1695823) (lf 102266795671606) (lf 1695823) (lf 1695823)) (node (lf 109412288176133265261412394) (lf 122610042732580) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2885902347) (lf 3195205) (lf 97860561813540) (lf 2885902347)) (node (lf 1482805) (lf 1008908582051905594) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 8043708252224643252268) (lf 65426781003847) (lf 65426781003847)) (node (lf 1990771) (lf 1062950674377728056) (lf 1990771) (lf 1990771))) (node (node (lf 1466515) (lf 3260781) (lf 8560262118987189125158) (lf 1466515)) (node (lf 102816283967642) (lf 102264245534736) (lf 102816283967642) (lf 102816283967642)) (node (lf 68725987057755) (lf 8265105225299742343240) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528305946681) (lf 990907373118521426) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537361549) (lf 878301993364799516) (lf 7305793459875714990136) (lf 10537361549)) (node (lf 57729259987013) (lf 837755298235498524) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 882780300131205128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224719085) (lf 7969795155348894924808) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597587) (lf 3522845) (lf 8707691942095406694412) (lf 1597587)) (node (lf 59926403915789) (lf 878301994572759086) (lf 8117513259410799607882) (lf 59926403915789)) (node (lf 15101190345) (lf 117661166649416) (lf 15101190345) (lf 15101190345)) (node (lf 68727060930605) (lf 1004413778718703654) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887580933094851559428) (lf 3342667) (lf 108856349261860) (lf 9887580933094851559428)) (node (lf 16443154611) (lf 1135017070347386952) (lf 16443154611) (lf 16443154611)) (node (lf 1777753) (lf 9297969756748374245422) (lf 1777753) (lf 1777753)) (node (lf 66528306159701) (lf 129757338239036) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691175943) (lf 3252619) (lf 1098971775351881770) (lf 3691175943)) (node (lf 11658900734477227884572) (lf 7896017190651223769104) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16980353243) (lf 9298122896727891165262) (lf 16980353243) (lf 16980353243)) (node (lf 141303956283577) (lf 1099000919121363032) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269911) (lf 1135014318951071772) (lf 8707836081472738623544) (lf 1269911)) (node (lf 128107668906183) (lf 1116978477548601372) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676933) (lf 1098953083654496264) (lf 15906676933) (lf 15906676933)) (node (lf 974959) (lf 909801896486076424) (lf 974959) (lf 974959)))) (node (node (node (lf 1543577607) (lf 3326247) (lf 9002893890470824935436) (lf 1543577607)) (node (lf 11745419407) (lf 900827139937992756) (lf 8707854113463434182744) (lf 11745419407)) (node (lf 50033618214931) (lf 16912449620) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584211051) (lf 1062972119015325738) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154239499) (lf 3178841) (lf 972886377069330468) (lf 3154239499)) (node (lf 101717107957927) (lf 123156241842260) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 1008905279020630068) (lf 15101272279) (lf 15101272279)) (node (lf 1135043461982863588) (lf 1062957271447494724) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1515657) (lf 3408255) (lf 7231952437086679138354) (lf 1515657)) (node (lf 1728707) (lf 8265123208911926280208) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 1135030259721961556) (lf 1843297) (lf 1843297)) (node (lf 8389615707) (lf 6272523563778688778248) (lf 8389615707) (lf 8389615707))) (node (node (lf 1400995) (lf 12482723875) (lf 1044943972181000252) (lf 1400995)) (node (lf 12175328519692063694914) (lf 102266124582956) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781927) (lf 891789698409218060) (lf 16577781927) (lf 16577781927)) (node (lf 8658067577) (lf 8560181037701221892104) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 40133315338245) (lf 3359031) (lf 91263491948580) (lf 40133315338245)) (node (lf 63225878470707) (lf 107214598209590) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995625029) (lf 810742496564248620) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323242088) (lf 1062972119552196658) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224988445433233416) (lf 3490145) (lf 1098999263142838308) (lf 1224988445433233416)) (node (lf 16711622839) (lf 1117015865977405536) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357895706) (lf 981886979388637242) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130791) (lf 1098987168514957382) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 878304191582781456) (lf 9002920932959310135346) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 136349911810076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942115) (lf 122609103093823) (lf 942115) (lf 942115)) (node (lf 9298289549712696230074) (lf 990866690986508296) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 819750800901554310) (lf 15033172003) (lf 1099008059235991612) (lf 819750800901554310)) (node (lf 15906463941) (lf 119858445107246) (lf 15906463941) (lf 15906463941)) (node (lf 136904835899593) (lf 122606686879780) (lf 136904835899593) (lf 136904835899593)) (node (lf 3187075) (lf 801717702841630732) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 7969759128750899150860) (lf 1138821)) (node (lf 8633859947400709554314) (lf 900827139401121836) (lf 9003074065242245660740) (lf 8633859947400709554314)) (node (lf 12322920488879339945998) (lf 123157516910646) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15906726059) (lf 127558314950692) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3342661) (lf 1098976173398310948) (lf 11476770955)) (node (lf 33538661834789) (lf 1135009371618508858) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748167) (lf 1008900880974118956) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255332435) (lf 122608700391484) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013756563) (lf 3375473) (lf 801734196187250730) (lf 12013756563)) (node (lf 1126002723126591642) (lf 117657408552976) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718605853) (lf 9150593976835685220424) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445950943288) (lf 1062964968028889170) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270363) (lf 927848736091652124) (lf 8117450199120411656248) (lf 270363)) (node (lf 57729259986953) (lf 7896107269240841109532) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 909801897895477256) (lf 7047258181) (lf 7047258181)) (node (lf 1153060609606975724) (lf 828737102253850632) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 909804095509331980) (lf 2483101701)) (node (lf 130303739125901) (lf 107214061338670) (lf 9002983996548232970314) (lf 130303739125901)) (node (lf 1646737) (lf 136352864600136) (lf 1646737) (lf 1646737)) (node (lf 13429788191944845590572) (lf 1004423674323501094) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537246859) (lf 3490127) (lf 120952453562404) (lf 10537246859)) (node (lf 31339772796967) (lf 1008919577168183374) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348809) (lf 7896134300734210031662) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306045013) (lf 1004411581708681284) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1499287) (lf 3449251) (lf 8560172049193664806954) (lf 1499287)) (node (lf 516151) (lf 837748701165731856) (lf 516151) (lf 516151)) (node (lf 15101304989) (lf 9150593980134220103758) (lf 15101304989) (lf 15101304989)) (node (lf 141303956185305) (lf 1062972122370768988) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1826967) (lf 13087637548) (lf 9003002001051137835064) (lf 1826967)) (node (lf 15638012101) (lf 8265123215508996046876) (lf 15638012101) (lf 15638012101)) (node (lf 7047274567) (lf 747674510333100044) (lf 7047274567) (lf 7047274567)) (node (lf 2105595) (lf 1044909887320457224) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 8707754992490189996044) (lf 9597689991)) (node (lf 1433773) (lf 981883680853491747) (lf 9003074076237361938520) (lf 1433773)) (node (lf 102158438002440724053245970) (lf 138552827412566) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449960527) (lf 1004410480989077554) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956875) (lf 3391835) (lf 1098987168514752548) (lf 9731956875)) (node (lf 828762948696850582) (lf 136347495596067) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101272265) (lf 8855401024664405458996) (lf 15101272265) (lf 15101272265)) (node (lf 1135041812513980596) (lf 909835982755938374) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118759605059720) (lf 3539327) (lf 882803388063383602) (lf 118759605059720)) (node (lf 11953868501719538221060) (lf 94568469331996) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 12987084341976450695200) (lf 9298140915524447191126) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8255266907) (lf 7305541231908302716936) (lf 8255266907) (lf 8255266907))) (node (node (lf 10773348923200854310916) (lf 13423108168) (lf 990907372917112892) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 117659287601196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642343) (lf 945832893937762316) (lf 66528037642343) (lf 66528037642343)) (node (lf 8658034785) (lf 8117513223126915891208) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1188989884648439812) (lf 3277113) (lf 828755793682972708) (lf 1188989884648439812)) (node (lf 92487031319405306755432466) (lf 1080971125167358006) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672078421) (lf 7379535393577343860780) (lf 64327672078421) (lf 64327672078421)) (node (lf 1657395039200706664) (lf 1004410481391730744) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956877) (lf 3195235) (lf 765703200144965670) (lf 9731956877)) (node (lf 16711622837) (lf 1135039060579942512) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439131) (lf 8265123232001670463546) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577880247) (lf 972888576562495562) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 107212048072720) (lf 9002983983354093436978) (lf 14698373275)) (node (lf 118211393167559) (lf 7379472334386467536924) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990885) (lf 630578720997998600) (lf 1990885) (lf 1990885)) (node (lf 68727732019293) (lf 6789149491433807593480) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8486322024707295297670) (lf 16107462768) (lf 8707755023276515573828) (lf 8486322024707295297670)) (node (lf 15906463885) (lf 138550143057966) (lf 15906463885) (lf 15906463885)) (node (lf 1117020816129425608) (lf 122607894986788) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3252619) (lf 891789696731217932) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3326211) (lf 1044912086343516172) (lf 90117)) (node (lf 90068884478223274941366282) (lf 16644595832) (lf 7969939303522319876164) (lf 90068884478223274941366282)) (node (lf 1810573) (lf 12080283700) (lf 1810573) (lf 1810573)) (node (lf 7315742795) (lf 108858027065380) (lf 7315742795) (lf 7315742795))) (node (node (lf 13490004101) (lf 3506491) (lf 945849385739436068) (lf 13490004101)) (node (lf 102816619585683) (lf 927843788759089210) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544308438262509879364) (lf 7896107278036934131756) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175177961) (lf 945857083193573432) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187977) (lf 3178857) (lf 9002839861568947552294) (lf 1187977)) (node (lf 67623924949035) (lf 702640712344371216) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675210) (lf 8265069196502723313736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2039929) (lf 1044957722653294666) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 10940022812) (lf 882806686598266936) (lf 51131384569869)) (node (lf 8486466157489772093634) (lf 7379481341585722294300) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892547) (lf 1004393985495842824) (lf 1892547) (lf 1892547)) (node (lf 68726792364093) (lf 8117333079141820743688) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1204359) (lf 3457297) (lf 801717703512834060) (lf 1204359)) (node (lf 24741897609229) (lf 981879287706239020) (lf 8560262136579375169606) (lf 24741897609229)) (node (lf 13893165199) (lf 12482936890) (lf 13893165199) (lf 13893165199)) (node (lf 15772246187) (lf 1004400584578973734) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 3293511) (lf 945857082320945188) (lf 13624369291)) (node (lf 64325255864357) (lf 109964249694280) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 8265123224305089069100) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662515) (lf 122609640030268) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286277) (lf 3506545) (lf 8707691958588081111082) (lf 1286277)) (node (lf 68723570860077) (lf 138548129792016) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441861204) (lf 981897974504915022) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 136905775554793) (lf 1004423677678944344) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 221199) (lf 981891931620196380) (lf 8560181064089500958776) (lf 221199)) (node (lf 13490512069) (lf 9298059818845317169180) (lf 13490512069) (lf 13490512069)) (node (lf 7852564549) (lf 1004421473286946824) (lf 7852564549) (lf 7852564549)) (node (lf 1056891) (lf 7969822176946659196936) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 1062926485121630220) (lf 9463472261)) (node (lf 61026049810471) (lf 1116999921649516590) (lf 8117540285406610391122) (lf 61026049810471)) (node (lf 1080987069697294480) (lf 136353267253326) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 139104396091565) (lf 1099000915765919782) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11611119757) (lf 3277139) (lf 909834881834975268) (lf 11611119757)) (node (lf 65424767508503) (lf 117658683621460) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526426865737) (lf 8265042163909842763828) (lf 66526426865737) (lf 66526426865737)) (node (lf 112434528969722038816768052) (lf 972885278027612228) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642887) (lf 3391869) (lf 8117540263416377835562) (lf 14429642887)) (node (lf 565315) (lf 8265069165716397735952) (lf 565315) (lf 565315)) (node (lf 778331) (lf 1117010363385823316) (lf 778331) (lf 778331)) (node (lf 9445854497302812229816) (lf 1062977070374420584) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6509830161) (lf 12080021539) (lf 945863679390810172) (lf 6509830161)) (node (lf 14564270217) (lf 9298167905236374257692) (lf 14564270217) (lf 14564270217)) (node (lf 16040927463) (lf 1004400582834143244) (lf 16040927463) (lf 16040927463)) (node (lf 2056431) (lf 7969876220142187741192) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 9002983962463372509196) (lf 13355835527)) (node (lf 1974445) (lf 1080971125033140276) (lf 1974445) (lf 1974445)) (node (lf 981902380672499858) (lf 136354475212896) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040943791) (lf 1004418177570586674) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 3293533) (lf 1098993765584617508) (lf 13892706439)) (node (lf 1515577) (lf 1117010368419266646) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 963870381587464246) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147479) (lf 1004421477447696454) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 734172510832263184) (lf 1098976173398392882) (lf 6107144219)) (node (lf 13490495621) (lf 109961632350236) (lf 13490495621) (lf 13490495621)) (node (lf 876645) (lf 9298167939321234718810) (lf 876645) (lf 876645)) (node (lf 16980599003) (lf 765686706262540296) (lf 16980599003) (lf 16980599003))) (node (node (lf 56628540203047) (lf 13826023502) (lf 1062968266563715132) (lf 56628540203047)) (node (lf 14698504331) (lf 138550008840236) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642313) (lf 1004423672578670604) (lf 66528037642313) (lf 66528037642313)) (node (lf 2105597) (lf 8560280116893024223240) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 90119) (lf 3383707) (lf 747674507984289804) (lf 90119)) (node (lf 96218878664843) (lf 16913031292) (lf 8117540277710028996676) (lf 96218878664843)) (node (lf 15906414733) (lf 131953475846196) (lf 15906414733) (lf 15906414733)) (node (lf 8255266891) (lf 115455096930340) (lf 8255266891) (lf 8255266891))) (node (node (lf 1812045835) (lf 3350935) (lf 1062942977795899428) (lf 1812045835)) (node (lf 8929043885775664726162) (lf 963877535123947578) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254355) (lf 9150485875051465343020) (lf 65426915254355) (lf 65426915254355)) (node (lf 17248952553) (lf 1004423675531460664) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570453523) (lf 3506539) (lf 1062940778772791334) (lf 5570453523)) (node (lf 138001260109995) (lf 95667175669776) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 1117002666804412488) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926621122665) (lf 1099000918181838922) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663781805736280076) (lf 878296495806578716) (lf 1044936275599523896) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 8855247889082935050268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925283) (lf 1004403881100640264) (lf 1925283) (lf 1925283)) (node (lf 114852675792886373586534460) (lf 801715504489578504) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335435) (lf 3391773) (lf 7748461250260765179916) (lf 1335435)) (node (lf 59926403964941) (lf 1080971124496269356) (lf 8707908146763358076998) (lf 59926403964941)) (node (lf 1843407) (lf 138550948364346) (lf 1843407) (lf 1843407)) (node (lf 62129722712109) (lf 1004410480183771174) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 15944059559947) (lf 3244363) (lf 1062950674377408548) (lf 15944059559947)) (node (lf 11363716799950966136868) (lf 1008916280780783688) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 9076798002144061571222) (lf 9298167914032467279916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315699) (lf 122610311200828) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 3277173) (lf 990885382684377130) (lf 1237015)) (node (lf 68723570810909) (lf 7379481334988652527632) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101305051) (lf 8043744299713359953998) (lf 15101305051) (lf 15101305051)) (node (lf 136905775325369) (lf 1062972122102333528) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 516111) (lf 1080953531236483100) (lf 7969939296925250109496) (lf 516111)) (node (lf 14564270279) (lf 963856087936303132) (lf 14564270279) (lf 14564270279)) (node (lf 16443580645) (lf 1044957718224109576) (lf 16443580645) (lf 16443580645)) (node (lf 1007735) (lf 9002839845076273135624) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 8117450174931155845132) (lf 13221601413)) (node (lf 11745452199) (lf 878304193998700596) (lf 9003002015344788996178) (lf 11745452199)) (node (lf 47834460741651) (lf 15033172052) (lf 47834460741651) (lf 47834460741651)) (node (lf 16980484269) (lf 1004418177033715754) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973575) (lf 3408215) (lf 1044942872669356068) (lf 1140973575)) (node (lf 93696104730989123407855654) (lf 119857706909780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900403601495457864) (lf 8265069185507607035956) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139104933028069) (lf 1004423676336767044) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1777815) (lf 3539325) (lf 9003001993354556440618) (lf 1777815)) (node (lf 1614019) (lf 1116971880478834704) (lf 1614019) (lf 1614019)) (node (lf 1827035) (lf 1117012562409111636) (lf 1827035) (lf 1827035)) (node (lf 2056315) (lf 1099008059235991647) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 12214255651) (lf 1062957271447273532) (lf 352291)) (node (lf 1663051) (lf 95669054717996) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 122604942229516) (lf 16040911047) (lf 16040911047)) (node (lf 1958111) (lf 9002893888271801679880) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7305658333200028598407) (lf 3309875) (lf 9003056020057410568204) (lf 7305658333200028598407)) (node (lf 32439284441139) (lf 878304194132918326) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076883) (lf 138555109113976) (lf 51133264076883) (lf 51133264076883)) (node (lf 1974385) (lf 1004423675128807474) (lf 1974385) (lf 1974385))) (node (node (lf 9346855575561) (lf 3408225) (lf 1098997064119549988) (lf 9346855575561)) (node (lf 12416639157) (lf 1080983770423492698) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694859) (lf 7896134307331279798330) (lf 67626072694859) (lf 67626072694859)) (node (lf 7986667575) (lf 1044957722384859206) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 878296495001272336) (lf 7969885250431186681906) (lf 10537361547)) (node (lf 56630151028807) (lf 119857237147676) (lf 56630151028807) (lf 56630151028807)) (node (lf 942187) (lf 9298276037806919712880) (lf 942187) (lf 942187)) (node (lf 16846250203) (lf 882780298319003656) (lf 16846250203) (lf 16846250203))) (node (node (lf 100617059360903) (lf 14362894422) (lf 1098999263142838332) (lf 100617059360903)) (node (lf 1941707) (lf 109962840309806) (lf 1941707) (lf 1941707)) (node (lf 136905372803303) (lf 1098955282677751820) (lf 136905372803303) (lf 136905372803303)) (node (lf 2105585) (lf 9003074032256896827400) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 286739) (lf 3293449) (lf 765688906493804556) (lf 286739)) (node (lf 129205167055019) (lf 837764099630121004) (lf 9003002007648207601732) (lf 129205167055019)) (node (lf 61028197556295) (lf 109963377180726) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 120952655151140) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3227973) (lf 882803388063301668) (lf 5033517067)) (node (lf 33538930286643) (lf 1008913531397734458) (lf 33538930286643) (lf 33538930286643)) (node (lf 47834326425623) (lf 8265069181109560524844) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852679251) (lf 1062972119954849848) (lf 7852679251) (lf 7852679251))) (node (node (lf 1728659) (lf 3309933) (lf 9002983976757023670310) (lf 1728659)) (node (lf 137451504287914) (lf 109960827043856) (lf 137451504287914) (lf 137451504287914)) (node (lf 53332555816989) (lf 9298122893429356281928) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926621024345) (lf 1004423677276291154) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14832345243) (lf 837759151358033948) (lf 7453367412465659838520) (lf 14832345243)) (node (lf 40136939708425) (lf 8264979100320919928860) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 1004410478170505224) (lf 1876069) (lf 1876069)) (node (lf 141304224719069) (lf 8117369107938839773192) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 9002839847275296391180) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 878304193596047406) (lf 9002956974950468698186) (lf 59927477723149)) (node (lf 13893181585) (lf 119860189937736) (lf 13893181585) (lf 13893181585)) (node (lf 13429788193594314408036) (lf 1004418176765280294) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652990688889487364) (lf 3359055) (lf 111055640952868) (lf 9887652990688889487364)) (node (lf 16443187381) (lf 113262784577614) (lf 16443187381) (lf 16443187381)) (node (lf 53332287348821) (lf 9297996778346138517550) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 134148203995196) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5838921751) (lf 3277175) (lf 7305793452179133595690) (lf 5838921751)) (node (lf 95509714816837451367415836) (lf 8855247882485865283600) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 14832853149) (lf 8265123242996786741326) (lf 14832853149) (lf 14832853149)) (node (lf 136905641238745) (lf 1044956066809110620) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269903) (lf 11543085091) (lf 9002983986652628320312) (lf 1269903)) (node (lf 119310502125705) (lf 1134992876326518812) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547845) (lf 1099000913752653832) (lf 16443547845) (lf 16443547845)) (node (lf 974943) (lf 945830694041911304) (lf 974943) (lf 974943)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 7969885229540465754124) (lf 2617319431)) (node (lf 16040452263) (lf 927848737702264884) (lf 9003002018643323879512) (lf 16040452263)) (node (lf 63228026183699) (lf 123159664394326) (lf 63228026183699) (lf 63228026183699)) (node (lf 7584211047) (lf 1004403883919212594) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301723147) (lf 3211609) (lf 990900775847247908) (lf 5301723147)) (node (lf 101717107957911) (lf 123158389325908) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762043081) (lf 1135006070466052148) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298276040563618513076) (lf 1062972120760156228) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1777801) (lf 3441023) (lf 7748461271151486107698) (lf 1777801)) (node (lf 1613893) (lf 9298140877041540218896) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450695256) (lf 1135043453861691476) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8389615675) (lf 6789032397843495747592) (lf 8389615675) (lf 8389615675))) (node (node (lf 1466531) (lf 12483584058) (lf 1098987168514752572) (lf 1466531)) (node (lf 12175256455500754599946) (lf 109962706092076) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15503777959) (lf 1004411577950584844) (lf 15503777959) (lf 15503777959)) (node (lf 8658067569) (lf 8707754990291166740488) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1188959098322862084) (lf 3424567) (lf 882796790993436708) (lf 1188959098322862084)) (node (lf 63225878437907) (lf 963877534855512118) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327672045651) (lf 7896017206044386557996) (lf 64327672045651) (lf 64327672045651)) (node (lf 1657386792662171752) (lf 1099000916571226162) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971784716) (lf 3514795) (lf 1062977062656868388) (lf 1224996691971784716)) (node (lf 16711622839) (lf 1135030264486920288) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825607806998102042) (lf 1008908577555513402) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130775) (lf 1099000917913403462) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 900809545336029200) (lf 9002956961756329164850) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 138548935098396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 122610042732607) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072701) (lf 1044909887320260616) (lf 2072701) (lf 2072701))) (node (node (lf 1035927981531652258) (lf 15033720928) (lf 7969885260326791331908) (lf 1035927981531652258)) (node (lf 13624713357) (lf 123156980039726) (lf 13624713357) (lf 13624713357)) (node (lf 9150666052579048063176) (lf 93464864047140) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195139) (lf 828739301008506892) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 8117333081340843999244) (lf 1204357)) (node (lf 8633913990596238000266) (lf 927836092177694764) (lf 7969939304621831503942) (lf 8633913990596238000266)) (node (lf 12322920488879339913230) (lf 131953610063926) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943819) (lf 129749620613156) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3162439) (lf 101159096746020) (lf 13624254603)) (node (lf 64325524299827) (lf 1135014320964337722) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804250415315) (lf 1116987273641623596) (lf 135804250415315) (lf 135804250415315)) (node (lf 7718199347) (lf 108858027065404) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 3408241) (lf 9002812842170206535722) (lf 14161240211)) (node (lf 33539064504365) (lf 119856431841296) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057749) (lf 9298167929425630068808) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643749955258445950812216) (lf 1062972121699680338) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270359) (lf 89620667334684) (lf 8560172056890246201400) (lf 270359)) (node (lf 57730333745221) (lf 8043681221830785957916) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 1004413776705437704) (lf 7047258149) (lf 7047258149)) (node (lf 1153060609606975708) (lf 7231952413996934955016) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 945832893065166860) (lf 4630585349)) (node (lf 15906218125) (lf 963877534318641198) (lf 8560280153176907939914) (lf 15906218125)) (node (lf 1974497) (lf 138551887888456) (lf 1974497) (lf 1974497)) (node (lf 13429788193594314358828) (lf 1044926379995160614) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11610988683) (lf 3539279) (lf 127550328635428) (lf 11610988683)) (node (lf 31339772796951) (lf 1008919579315667022) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769431) (lf 7379535397975390371892) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305913909) (lf 909834883244310596) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1761431) (lf 3506553) (lf 8707746001783609655338) (lf 1761431)) (node (lf 516143) (lf 9150422809263519252496) (lf 516143) (lf 516143)) (node (lf 16980353181) (lf 9298167932724164952142) (lf 16980353181) (lf 16980353181)) (node (lf 141303956185273) (lf 1098999263142838335) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1826959) (lf 11677319203) (lf 8707908139066776682552) (lf 1826959)) (node (lf 13490495625) (lf 9150566931048665137180) (lf 13490495625) (lf 13490495625)) (node (lf 7047274535) (lf 1004393985764278284) (lf 7047274535) (lf 7047274535)) (node (lf 2105591) (lf 1062924286098374664) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10134560903) (lf 3359023) (lf 8117513225325939146764) (lf 10134560903)) (node (lf 11745468561) (lf 981891933230809140) (lf 8707908158857985982556) (lf 11745468561)) (node (lf 102158438020455122562727954) (lf 123159932829786) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449927727) (lf 891810589130145842) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956871) (lf 3490139) (lf 972888576092618788) (lf 9731956871)) (node (lf 1107986675685277862) (lf 136352529055828) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16711950553) (lf 8265123228703135580212) (lf 16711950553) (lf 16711950553)) (node (lf 1135043461982748852) (lf 1004413780866187334) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1269787) (lf 1335363) (lf 972875381952970802) (lf 1269787)) (node (lf 11953940559313576148996) (lf 95667980976156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 12987084341976450662432) (lf 9298167937122211463254) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8255266875) (lf 7969624018563054534664) (lf 8255266875) (lf 8255266875))) (node (node (lf 10773348927598900822020) (lf 13422362691) (lf 1044950569250865212) (lf 10773348927598900822020)) (node (lf 14698537163) (lf 119858310889516) (lf 14698537163) (lf 14698537163)) (node (lf 62129454243913) (lf 1004418175020449804) (lf 62129454243913) (lf 62129454243913)) (node (lf 8657969249) (lf 9002956938666584981512) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1188989885118226438) (lf 3326265) (lf 93462515236900) (lf 1188989885118226438)) (node (lf 102816619602099) (lf 1135007172595253302) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327403610181) (lf 8264979109117012951084) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107241) (lf 891813887665029176) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187983) (lf 3228003) (lf 801731997163995174) (lf 1187983)) (node (lf 2039993) (lf 85771570872336) (lf 2039993) (lf 2039993)) (node (lf 138003542139035) (lf 9298167921729048674362) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577781975) (lf 1004421477716131914) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 963877532305375248) (lf 8560280139982768406578) (lf 8043618171440365453450)) (node (lf 127008023060679) (lf 774704903452196892) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 1004379691844468744) (lf 1876163) (lf 1876163)) (node (lf 68727732019261) (lf 6789167505832317108232) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1400875) (lf 16107724912) (lf 9002902928456405270596) (lf 1400875)) (node (lf 1810629) (lf 100067638165556) (lf 1810629) (lf 1810629)) (node (lf 1117024664621465800) (lf 6375833636) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3260675) (lf 909804095509135372) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 1062926485121433612) (lf 155653)) (node (lf 90068884532266470469812234) (lf 16912449571) (lf 8117513256112264724548) (lf 90068884532266470469812234)) (node (lf 1941645) (lf 117659824472116) (lf 1941645) (lf 1941645)) (node (lf 7315742763) (lf 122608834625572) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490069641) (lf 3522875) (lf 972870983906312228) (lf 13490069641)) (node (lf 133603213631667) (lf 927848738104918074) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544308438262711230532) (lf 8043681230626878980140) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16175177961) (lf 1004418177973239864) (lf 16175177961) (lf 16175177961))) (node (node (lf 1204243) (lf 3211625) (lf 882796790993616934) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 7895909104260166680592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 963880277192114248) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528440393833) (lf 1062960569982378058) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478020867438799962124) (lf 10469531676) (lf 945857082320977976) (lf 10478020867438799962124)) (node (lf 7896134315035445444742) (lf 7379508363183486566428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892515) (lf 1004400582565707784) (lf 1892515) (lf 1892515)) (node (lf 114852675792889672658419804) (lf 8560054936911655288840) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1335431) (lf 3490065) (lf 9002812825677532119052) (lf 1335431)) (node (lf 59926403964965) (lf 981891932693938220) (lf 9002983994349209714758) (lf 59926403964965)) (node (lf 16040714383) (lf 123157785346106) (lf 16040714383) (lf 16040714383)) (node (lf 9224444023324234301610) (lf 1004403883113906214) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3342663) (lf 972878680487821348) (lf 13624500363)) (node (lf 64325524299813) (lf 963880284506996808) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116066455) (lf 9298140892434703007788) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 118753631862844) (lf 16577880275) (lf 16577880275))) (node (node (lf 1482909) (lf 3539313) (lf 882798990016872490) (lf 1482909)) (node (lf 68723570860061) (lf 7379472327789397770256) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839366271999406669852) (lf 1008919572671791182) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905775554777) (lf 1044953867785855064) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 778267) (lf 1008892084880695324) (lf 7969903268128231079992) (lf 778267)) (node (lf 119310502125765) (lf 927827290783072284) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564517) (lf 990866691188293640) (lf 7852564517) (lf 7852564517)) (node (lf 1056887) (lf 8117396129536604045320) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1122437) (lf 3309861) (lf 1098955282677465100) (lf 1122437)) (node (lf 11142328850567594852390) (lf 1135014320159031342) (lf 8560262143176444936274) (lf 11142328850567594852390)) (node (lf 1728595) (lf 138552290541646) (lf 1728595) (lf 1728595)) (node (lf 16175177901) (lf 882798991828877354) (lf 16175177901) (lf 16175177901))) (node (node (lf 6346382602072256233604) (lf 3293523) (lf 945863679390810148) (lf 6346382602072256233604)) (node (lf 30239992635415) (lf 117653516222531) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 8855337974269622157364) (lf 66526963769417) (lf 66526963769417)) (node (lf 112434676543674628493180980) (lf 1004421477313478724) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429905047) (lf 3416479) (lf 8560262121186212380714) (lf 14429905047)) (node (lf 581699) (lf 963849490866536464) (lf 581699) (lf 581699)) (node (lf 778327) (lf 1135024762163740756) (lf 778327) (lf 778327)) (node (lf 9187586568371679461560) (lf 1099005860212703295) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1335331) (lf 12080930868) (lf 972885277557686332) (lf 1335331)) (node (lf 15638012041) (lf 9150666010240467468316) (lf 15638012041) (lf 15638012041)) (node (lf 16577798375) (lf 828739303625916428) (lf 16577798375) (lf 16577798375)) (node (lf 2056415) (lf 8117450172732132589576) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208417415) (lf 3522863) (lf 8560280119092047478796) (lf 11208417415)) (node (lf 1974417) (lf 1135006073083625524) (lf 1974417) (lf 1974417)) (node (lf 1089988771729391762) (lf 138553498501216) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16040911055) (lf 972875382422962226) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 3342685) (lf 990910671452045348) (lf 13892968591)) (node (lf 66524279136309) (lf 1135024766928781398) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626206978131) (lf 981884780365381686) (lf 67626206978131) (lf 67626206978131)) (node (lf 8121147447) (lf 990900776048754758) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644179) (lf 878287698908119056) (lf 7969876243231931924530) (lf 3959644179)) (node (lf 1026930679425286276) (lf 113260167282716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942181) (lf 9298276025712291807322) (lf 942181) (lf 942181)) (node (lf 16980598971) (lf 801715503818375176) (lf 16980598971) (lf 16980598971))) (node (node (lf 10846928735012479320070) (lf 1335380) (lf 1098997064119550012) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 98967723868206) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751488355205487820872) (lf 1044912086343999500) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 17249018097) (lf 9003001974662858768392) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155655) (lf 3178761) (lf 7969741114352389636108) (lf 155655)) (node (lf 102815948431499) (lf 810742501865848876) (lf 8560262135479863541828) (lf 102815948431499)) (node (lf 15906611341) (lf 136351522422836) (lf 15906611341) (lf 15906611341)) (node (lf 8255266859) (lf 122609640030244) (lf 8255266859) (lf 8255266859))) (node (node (lf 2885787659) (lf 3547567) (lf 1098971775351734308) (lf 2885787659)) (node (lf 8929061900174174208146) (lf 981886984287633466) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106587159) (lf 9298059827641410191404) (lf 48934106587159) (lf 48934106587159)) (node (lf 1974505) (lf 1044936275599810616) (lf 1974505) (lf 1974505))) (node (node (lf 1237139) (lf 3178861) (lf 1098969576328626214) (lf 1237139)) (node (lf 138001260109979) (lf 98965710602256) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810525) (lf 1135017065582329928) (lf 1810525) (lf 1810525)) (node (lf 66528306077785) (lf 972892974609006674) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10478164998020038606860) (lf 878297595318222876) (lf 1062950674377441336) (lf 10478164998020038606860)) (node (lf 1646665) (lf 9297969746852769595420) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 74773166522376) (lf 1990851) (lf 1990851)) (node (lf 139105067245805) (lf 7231925392399170682888) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1597579) (lf 3473693) (lf 7969822179145682452492) (lf 1597579)) (node (lf 33538124849165) (lf 1135001675037114412) (lf 9003056051943247773766) (lf 33538124849165)) (node (lf 1974479) (lf 113263120072776) (lf 1974479) (lf 1974479)) (node (lf 68727060930661) (lf 1004411579695415334) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 15944059559941) (lf 3260747) (lf 1098979471933243428) (lf 15944059559941)) (node (lf 12416622771) (lf 1080973874818842696) (lf 12416622771) (lf 12416622771)) (node (lf 9076798002144061472918) (lf 9298276000423524368428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16309182643) (lf 127558314950716) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 3309941) (lf 1044928579018129450) (lf 3691175955)) (node (lf 68723570745373) (lf 6715425569931664982032) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218715) (lf 8265105228598277226574) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956283625) (lf 1098997064119550015) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778255) (lf 1080971123422527516) (lf 8117540271112959230008) (lf 778255)) (node (lf 15638012103) (lf 981870486714220572) (lf 15638012103) (lf 15638012103)) (node (lf 15638241477) (lf 1062924286098661384) (lf 15638241477) (lf 15638241477)) (node (lf 1007727) (lf 882780298319200264) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1613957) (lf 3227943) (lf 8560172032700990390284) (lf 1613957)) (node (lf 11745452175) (lf 900818886352863267) (lf 9003056058540317540434) (lf 11745452175)) (node (lf 63228026200147) (lf 16107044948) (lf 63228026200147) (lf 63228026200147)) (node (lf 9298240007368016167084) (lf 990885382885965866) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3154255887) (lf 3424599) (lf 1062957271447273508) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 119859854393428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900407449987498056) (lf 963869282075836468) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139104933028021) (lf 1044942872669577284) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12416376969) (lf 3359103) (lf 8707908131370195288106) (lf 12416376969)) (node (lf 1630403) (lf 1134986279256752144) (lf 1630403) (lf 1630403)) (node (lf 1827031) (lf 1135026961187029076) (lf 1827031) (lf 1827031)) (node (lf 8389615731) (lf 1099008066416705644) (lf 8389615731) (lf 8389615731))) (node (node (lf 417827) (lf 12215148598) (lf 1098986069003108412) (lf 417827)) (node (lf 58829979639883) (lf 98967589650476) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911015) (lf 882782499154460684) (lf 16040911015) (lf 16040911015)) (node (lf 1153058960071049438) (lf 7969885227341442498568) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1122313) (lf 3375413) (lf 9003074034455920082956) (lf 1122313)) (node (lf 30240126951443) (lf 900827140072210486) (lf 30240126951443) (lf 30240126951443)) (node (lf 48933972369477) (lf 6862999537914772619308) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856946281) (lf 1044932977064927282) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143082815497) (lf 3440993) (lf 1044956066809085988) (lf 18143082815497)) (node (lf 12416639157) (lf 1135026965952036954) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 8265069188806141919290) (lf 50033349713947) (lf 50033349713947)) (node (lf 113038991888536552793096246) (lf 1062958370959122502) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12550643867) (lf 878297594512916496) (lf 8560181060790966075442) (lf 12550643867)) (node (lf 47834057990151) (lf 123155772080156) (lf 47834057990151) (lf 47834057990151)) (node (lf 876579) (lf 14965792804) (lf 876579) (lf 876579)) (node (lf 16846250171) (lf 891787497707962376) (lf 16846250171) (lf 16846250171))) (node (node (lf 127005875364007) (lf 14631067738) (lf 1062977062656868412) (lf 127005875364007)) (node (lf 1663117) (lf 113261375242286) (lf 1663117) (lf 1663117)) (node (lf 136904835915977) (lf 1099000914021089292) (lf 136904835915977) (lf 136904835915977)) (node (lf 2105569) (lf 747674506507878412) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 7231889365801174908940) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 878304193461829676) (lf 8707908145663846449220) (lf 6862972516324592599178)) (node (lf 43435743043599) (lf 12214501430) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 122610311200804) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 3260741) (lf 972875381952888868) (lf 9597722763)) (node (lf 31339638579237) (lf 1080966176089964602) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 963864884029325356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679219) (lf 1099000916973879352) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 3342701) (lf 8560280133385698639910) (lf 12013723795)) (node (lf 137451504287898) (lf 113259361976336) (lf 137451504287898) (lf 137451504287898)) (node (lf 68725718605909) (lf 8265123239698251857992) (lf 68725718605909) (lf 68725718605909)) (node (lf 66527500640313) (lf 1044950569250971730) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14832345229) (lf 878304192388087836) (lf 7748515317645549535288) (lf 14832345229)) (node (lf 57730333745223) (lf 9150422815860589019164) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 891787499385962504) (lf 7315726437) (lf 7315726437)) (node (lf 139104664527069) (lf 8560090965708674318344) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1089541) (lf 3440927) (lf 882782497342455820) (lf 1089541)) (node (lf 11611234445) (lf 900827139535339566) (lf 8117540281008563880010) (lf 11611234445)) (node (lf 1843401) (lf 123158724870216) (lf 1843401) (lf 1843401)) (node (lf 13429734148749317144620) (lf 972868785353195558) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652997285959254020) (lf 3440975) (lf 115454224334884) (lf 9887652997285959254020)) (node (lf 134152768102578) (lf 963883583041880142) (lf 134152768102578) (lf 134152768102578)) (node (lf 48934106603593) (lf 9150485876150976970798) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727597867093) (lf 134155384815676) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237139) (lf 3375481) (lf 7969876238833885413418) (lf 1237139)) (node (lf 11658900734476825231388) (lf 9297969740255699828752) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 139103053766813) (lf 9298140911126400680014) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905641238713) (lf 1044957723861254236) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1826971) (lf 11544059948) (lf 8560280143281303289912) (lf 1826971)) (node (lf 128106595147913) (lf 8043744272225569259548) (lf 128106595147913) (lf 128106595147913)) (node (lf 1099008067021611204) (lf 76972189581324) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 909407) (lf 972852292208787464) (lf 909407) (lf 909407)))) (node (node (node (lf 4764803079) (lf 3195179) (lf 8117459182130410602508) (lf 4764803079)) (node (lf 131403384971407) (lf 107214463991860) (lf 8707908156658962727000) (lf 131403384971407)) (node (lf 102158438020456222141603906) (lf 131955757547606) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584211023) (lf 122607492366386) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723143) (lf 3277145) (lf 1044943972181000228) (lf 5301723143)) (node (lf 135802102669491) (lf 131952334995540) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384969) (lf 8043744285419708792884) (lf 14564384969) (lf 14564384969)) (node (lf 1135043461982863540) (lf 1098986069003329604) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1777849) (lf 3473791) (lf 7969822200036403380274) (lf 1777849)) (node (lf 55531042054213) (lf 9298167898639304491024) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517664) (lf 8265123247394833252438) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8255332443) (lf 630578718649188360) (lf 8255332443) (lf 8255332443))) (node (node (lf 10773132750418740527108) (lf 13087752250) (lf 1044946171204288572) (lf 10773132750418740527108)) (node (lf 12175328513094792527882) (lf 113261241024556) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9076870068535266164902) (lf 909804096918732812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658067553) (lf 9002902895471056437256) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9740205138888510980100) (lf 3473719) (lf 972868784883023908) (lf 9740205138888510980100)) (node (lf 92487031319406406334308386) (lf 981891933365026870) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327135158341) (lf 9297969755648862617644) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657395039200723052) (lf 122607895019576) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971784712) (lf 3539297) (lf 1099005860212703268) (lf 1224996691971784712)) (node (lf 1515701) (lf 1117024659922944112) (lf 1515701) (lf 1515701)) (node (lf 121510733439179) (lf 1135009369000935482) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130743) (lf 945866978798223434) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 900827137522073616) (lf 8117540267814424346674) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 6641602571436743295004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 127558314950719) (lf 1892581) (lf 1892581)) (node (lf 68727732084845) (lf 1062924286098178056) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1035923583015338118) (lf 15033172035) (lf 8117459212916736180292) (lf 1035923583015338118)) (node (lf 15906611403) (lf 131953073193006) (lf 15906611403) (lf 15906611403)) (node (lf 1117024664621465828) (lf 122606955348004) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3219847) (lf 76969840771084) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 8560054939110678544396) (lf 1335429)) (node (lf 8633913991695749628042) (lf 927848737165393964) (lf 8560235114981610897478) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 136351656640566) (lf 13893198023) (lf 13893198023)) (node (lf 16040943787) (lf 129757338239012) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3211591) (lf 882806686598234148) (lf 11476787339)) (node (lf 64324987412517) (lf 927851485340483656) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 1135001672419541036) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896691) (lf 122608834625596) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 3441009) (lf 828755793951522858) (lf 14161436819)) (node (lf 33539064504349) (lf 123154966773776) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555767837) (lf 9150666034429723279432) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643491687329514818043960) (lf 1098993765584724050) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 270351) (lf 107212853379100) (lf 8707746009480191049784) (lf 270351)) (node (lf 48933166948361) (lf 8265042150715703230492) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 945830694914506760) (lf 7852630117) (lf 7852630117)) (node (lf 1153060609606910172) (lf 7305739390291907379208) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 972854491232043020) (lf 2483134469)) (node (lf 129753983303820) (lf 981891932828155950) (lf 9003002010946742485066) (lf 129753983303820)) (node (lf 1843345) (lf 13825114190) (lf 1843345) (lf 1843345)) (node (lf 16980484331) (lf 1044957720237375526) (lf 16980484331) (lf 16980484331))) (node (node (lf 95118293082253) (lf 3162451) (lf 129749620326436) (lf 95118293082253)) (node (lf 65424767508531) (lf 1080977173353726030) (lf 65424767508531) (lf 65424767508531)) (node (lf 66526426882121) (lf 900818887158333492) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329169461) (lf 1004413780731969604) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159251) (lf 3187075) (lf 8560181056392919564330) (lf 12282159251)) (node (lf 2105529) (lf 9297996761853464100880) (lf 2105529) (lf 2105529)) (node (lf 1135030266232520860) (lf 981902372551442516) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 136904835801273) (lf 1098999263142862940) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 122056126677134) (lf 11678277678) (lf 9003056044246666379320) (lf 122056126677134)) (node (lf 128107668906181) (lf 9298140883638609985564) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798663) (lf 765688908842614796) (lf 7986798663) (lf 7986798663)) (node (lf 2105583) (lf 1098953083654209544) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208302727) (lf 3408175) (lf 8117540246923703418892) (lf 11208302727)) (node (lf 1433745) (lf 1008905283517022260) (lf 9003056064037875679324) (lf 1433745)) (node (lf 102158438020456222074355730) (lf 131956025983066) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7449731119) (lf 1004411580500721714) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 3178845) (lf 1044946171204288548) (lf 11745222795)) (node (lf 1107986675685277846) (lf 138551552344148) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16711885001) (lf 9298140896832749518900) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 945864779774967878) (lf 2023543) (lf 2023543))) (node (node (lf 1946378259) (lf 13086916643) (lf 990889780730888242) (lf 1946378259)) (node (lf 97926681115941660810297348) (lf 98966515908636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305049) (lf 9298276023513268551766) (lf 15101305049) (lf 15101305049)) (node (lf 8255135803) (lf 8117197971152999383048) (lf 8255135803) (lf 8255135803))) (node (node (lf 88255274414894044026257412) (lf 13423370312) (lf 1098993765584617532) (lf 88255274414894044026257412)) (node (lf 15772278987) (lf 123156845821996) (lf 15772278987) (lf 15772278987)) (node (lf 66527500755017) (lf 972854491702034444) (lf 66527500755017) (lf 66527500755017)) (node (lf 17249050873) (lf 8117540244724680163336) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1188989885118226436) (lf 3359035) (lf 882798990016725028) (lf 1188989885118226436)) (node (lf 133602945179827) (lf 1135014320695902262) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045637) (lf 9150422824656682041388) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175194349) (lf 1004411580903374904) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 3260771) (lf 7231925408891845099558) (lf 9731940489)) (node (lf 1531963) (lf 6641530507245635469328) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 9298276008120105762874) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781943) (lf 990902975072010314) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 981891930814890000) (lf 9003001997752602951730) (lf 1286173)) (node (lf 118210990497927) (lf 8043555121041219354652) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 74773166325768) (lf 1876131) (lf 1876131)) (node (lf 68727329366109) (lf 765686707470549000) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 32438747504683) (lf 16643981347) (lf 7969903274725300846660) (lf 32438747504683)) (node (lf 1941701) (lf 102266661453876) (lf 1941701) (lf 1941701)) (node (lf 1117024664621449416) (lf 14965768228) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3285391) (lf 945832893064970252) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 1098955282677268492) (lf 286725)) (node (lf 90068884532267569981440010) (lf 16912769148) (lf 8560235113882099269700) (lf 90068884532267569981440010)) (node (lf 15906611397) (lf 119858847760436) (lf 15906611397) (lf 15906611397)) (node (lf 7449960523) (lf 111057050353700) (lf 7449960523) (lf 7449960523))) (node (node (lf 900799099506311300) (lf 3178813) (lf 990885382684229668) (lf 900799099506311300)) (node (lf 6863008549520194945170) (lf 107214866645050) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 8265042159511796252716) (lf 1761367) (lf 1761367)) (node (lf 17248952557) (lf 972878680957845560) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570224147) (lf 3309929) (lf 909818389160493094) (lf 5570224147)) (node (lf 94905178124558541550600218) (lf 9150287701274697891856) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 981894675970031688) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528440295513) (lf 1062972121162809418) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10478164982626875817996) (lf 13087506460) (lf 972878680487854136) (lf 10478164982626875817996)) (node (lf 8486430125394151096454) (lf 810733700471226396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 828737102455177224) (lf 1990891) (lf 1990891)) (node (lf 114852675792889672658288700) (lf 8707628889501600137224) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597575) (lf 3522833) (lf 828739301277106188) (lf 1597575)) (node (lf 33538124898317) (lf 1008900885470511148) (lf 8560280150977884684358) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 131953878499386) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 122606687060006) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 990893079265738788) (lf 7453250302387237781643)) (node (lf 11363716799950966136882) (lf 981894683016511560) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9076798002144061571270) (lf 8855446056262632734764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 122610042732604) (lf 16577880243) (lf 16577880243))) (node (node (lf 1482885) (lf 3178869) (lf 891806189405831210) (lf 1482885)) (node (lf 33538661785629) (lf 774698306382430224) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839492374438441861148) (lf 1117005965339295822) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 136905775456473) (lf 1044957723592818776) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 188431) (lf 1008895937198424092) (lf 8560199078488010473528) (lf 188431)) (node (lf 128106595147973) (lf 7896134290838605381660) (lf 128106595147973) (lf 128106595147973)) (node (lf 6778560549) (lf 1004423672310235144) (lf 6778560549) (lf 6778560549)) (node (lf 1056879) (lf 8560117987306438590472) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 7305793435686459179020) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 878301994975412276) (lf 9002984000946279481426) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 14362001492) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980484325) (lf 1004410480452206634) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 3391829) (lf 972885277557686308) (lf 1171471)) (node (lf 65424633258023) (lf 117660831105108) (lf 65424633258023) (lf 65424633258023)) (node (lf 103972048137830297584173128) (lf 9298059832039456702516) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 139104933028083) (lf 990899676335603775) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237129) (lf 3441021) (lf 8707836073776157229098) (lf 1237129)) (node (lf 614467) (lf 981863889644453904) (lf 614467) (lf 614467)) (node (lf 778319) (lf 1008926169741606996) (lf 778319) (lf 778319)) (node (lf 9445854497302006923448) (lf 1099005860212703327) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 303139) (lf 12080144436) (lf 990899676335603772) (lf 303139)) (node (lf 128107668906121) (lf 9298239962830412316700) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 1004403881369075724) (lf 15638257863) (lf 15638257863)) (node (lf 2023663) (lf 8560172030501967134728) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355901063) (lf 3162419) (lf 9003001976861882023948) (lf 13355901063)) (node (lf 131953073684624) (lf 1135014320561684532) (lf 131953073684624) (lf 131953073684624)) (node (lf 1089990970752647314) (lf 136355548954736) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16040714415) (lf 1004421476105519154) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 1044953867785797668) (lf 7600842263877932630150)) (node (lf 1405189058262908980) (lf 1008926174237950042) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 51133398278171) (lf 8265105215404137693238) (lf 51133398278171) (lf 51133398278171)) (node (lf 7986896983) (lf 1004423676470984774) (lf 7986896983) (lf 7986896983))) (node (node (lf 6107389979) (lf 10939924496) (lf 8117450195821876772914) (lf 6107389979)) (node (lf 1630279) (lf 10469670940) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 9298240000213807661152) (lf 876647) (lf 876647)) (node (lf 16846315739) (lf 828737101985251336) (lf 16846315739) (lf 16846315739))) (node (node (lf 10847144907794593103878) (lf 1597524) (lf 1044956066809086012) (lf 10847144907794593103878)) (node (lf 1663173) (lf 100067235512366) (lf 1663173) (lf 1663173)) (node (lf 13282160193960349040712) (lf 1044957718492545036) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 17249018081) (lf 8707908112678497615880) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 286727) (lf 3211529) (lf 8707610877302113878028) (lf 286727)) (node (lf 129205167038635) (lf 878300894926897196) (lf 9002983993249698086980) (lf 129205167038635)) (node (lf 1062970471896088716) (lf 138550545711156) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7181262891) (lf 118753631862820) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3178821) (lf 828760191729549348) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 981891933633462330) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426915254343) (lf 927836086876094508) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105585) (lf 1044957721445335096) (lf 2105585) (lf 2105585))) (node (node (lf 1269907) (lf 3244397) (lf 9002893904764476096550) (lf 1269907)) (node (lf 138001260044443) (lf 100065222246416) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817045) (lf 8043744296414825070664) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528306077753) (lf 1004421478253002834) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478164998020239958028) (lf 810737553593761820) (lf 1098979471933276216) (lf 10478164998020239958028)) (node (lf 48933166964805) (lf 7379535384781250838556) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 122604673794056) (lf 1990819) (lf 1990819)) (node (lf 139105067245789) (lf 7305712368694143107080) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1335443) (lf 3490077) (lf 8560117989505461846028) (lf 1335443)) (node (lf 59927477723173) (lf 878300895061114926) (lf 9003074066341757288518) (lf 59927477723173)) (node (lf 1695889) (lf 13422461000) (lf 1695889) (lf 1695889)) (node (lf 62129722662957) (lf 909818390569893926) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 24740957921293) (lf 3293515) (lf 107756703416356) (lf 24740957921293)) (node (lf 134702591025331) (lf 1117002671837872200) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798001593970114710) (lf 7379508373079091216430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 129749620613180) (lf 2007157) (lf 2007157))) (node (node (lf 5838659603) (lf 3342709) (lf 1062942977796046890) (lf 5838659603)) (node (lf 11658900734477227950124) (lf 7379508356586416799760) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 123709890977949) (lf 9150548944137946316878) (lf 123709890977949) (lf 123709890977949)) (node (lf 141303956283609) (lf 1098997064119607384) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 86441664369572614215221262) (lf 1116999920441557020) (lf 8560262128882793775160) (lf 86441664369572614215221262)) (node (lf 13490512009) (lf 1008892084881096732) (lf 13490512009) (lf 13490512009)) (node (lf 16443613413) (lf 1062972116733624328) (lf 16443613413) (lf 16443613413)) (node (lf 1007711) (lf 891787497708158984) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1105927) (lf 3309863) (lf 8707745985290935238668) (lf 1105927)) (node (lf 16040452267) (lf 900818886352986164) (lf 8560280160873489334360) (lf 16040452267)) (node (lf 63228026216531) (lf 16643981396) (lf 63228026216531) (lf 63228026216531)) (node (lf 1957999) (lf 1004423674591936554) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 3490135) (lf 1098986069003108388) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 123151745450019) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136904298930391) (lf 981883680853753908) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104664461493) (lf 1044957722250641476) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14564139159) (lf 3383707) (lf 828760191998033970) (lf 14564139159)) (node (lf 1663171) (lf 9150548910053085855760) (lf 1663171) (lf 1663171)) (node (lf 1827023) (lf 1117015860944044116) (lf 1827023) (lf 1827023)) (node (lf 8389615723) (lf 630578717038575624) (lf 8389615723) (lf 8389615723))) (node (node (lf 1368227) (lf 13087719478) (lf 972886377069330492) (lf 1368227)) (node (lf 50033081278475) (lf 100067101294636) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781959) (lf 1004410478438940684) (lf 16577781959) (lf 16577781959)) (node (lf 2105473) (lf 8117459179931387346952) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133315338247) (lf 3424565) (lf 765703198936973348) (lf 40133315338247)) (node (lf 63225610018867) (lf 927848737836482614) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327403610195) (lf 7379508371979579588652) (lf 64327403610195) (lf 64327403610195)) (node (lf 70926084186217) (lf 1044957721042681906) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10035172900632860393480) (lf 3473761) (lf 1062970465587003428) (lf 10035172900632860393480)) (node (lf 1515703) (lf 1080987068958376032) (lf 1515703) (lf 1515703)) (node (lf 104576584825608357357961242) (lf 9298086856935755857978) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130803) (lf 1062972120894373958) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698127515) (lf 878301992559493136) (lf 9002902918560800620594) (lf 14698127515)) (node (lf 98531217821735768226848834) (lf 131951865233436) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942147) (lf 122608834625599) (lf 942147) (lf 942147)) (node (lf 16846119099) (lf 972852292208590856) (lf 16846119099) (lf 16846119099))) (node (node (lf 127005338427527) (lf 14631329882) (lf 1099005860212703292) (lf 127005338427527)) (node (lf 14832722117) (lf 11677630510) (lf 14832722117) (lf 14832722117)) (node (lf 136905372803301) (lf 91265840758820) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162371) (lf 765688905285795852) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 7305676342096147333132) (lf 1106053)) (node (lf 8633913991695816810658) (lf 900814494413422636) (lf 9003056050843736145988) (lf 8633913991695816810658)) (node (lf 12322848423038629232654) (lf 117659958689846) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15906726091) (lf 127550328922148) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 3293509) (lf 990889780730806308) (lf 10403029131)) (node (lf 64325255864371) (lf 1080971125435793466) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215052822) (lf 981879282807242796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896947) (lf 107758515421244) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 3285391) (lf 9003001991155533185062) (lf 14161207443)) (node (lf 137451504222362) (lf 9664364560) (lf 137451504222362) (lf 137451504222362)) (node (lf 51133398294557) (lf 9150566955237920948296) (lf 51133398294557) (lf 51133398294557)) (node (lf 113643749955258445950943320) (lf 1044957723190165586) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 120956816408716) (lf 900827138327379996) (lf 7969876246530466807864) (lf 120956816408716)) (node (lf 48933166964745) (lf 7600959364060951412764) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 1004411577682149384) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513900345131228) (lf 9002812823478508863496) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3473695) (lf 891789696731414540) (lf 872488965)) (node (lf 15906218155) (lf 927848737299611694) (lf 8560262138778398425162) (lf 15906218155)) (node (lf 1974473) (lf 131954818023496) (lf 1974473) (lf 1974473)) (node (lf 13429788193594314407980) (lf 1004421475300212774) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731940491) (lf 3457359) (lf 118753161871396) (lf 9731940491)) (node (lf 1499191) (lf 981897981551394894) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 9298059828740921819182) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727597867061) (lf 891820484734795844) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237127) (lf 3424633) (lf 8117450191423830261802) (lf 1237127)) (node (lf 516155) (lf 7896026197850478526480) (lf 516155) (lf 516155)) (node (lf 16980386013) (lf 8855446074954330406990) (lf 16980386013) (lf 16980386013)) (node (lf 136905641107641) (lf 1062970465587028060) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1237135) (lf 11543273516) (lf 8707854095871248138296) (lf 1237135)) (node (lf 14564270277) (lf 8265105201110486532124) (lf 14564270277) (lf 14564270277)) (node (lf 1892455) (lf 122604942032908) (lf 1892455) (lf 1892455)) (node (lf 115457138689183988937637950) (lf 990866690986704904) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4765048839) (lf 3244331) (lf 8560181039900245147660) (lf 4765048839)) (node (lf 1071952929991475342) (lf 963877534721294388) (lf 9003056061838852423768) (lf 1071952929991475342)) (node (lf 102157552558725185994768402) (lf 136353804124246) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584210991) (lf 882803389875388466) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3359067) (lf 1062958370958917668) (lf 5301985295)) (node (lf 101717107859607) (lf 131954482479188) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 8265105214304626065460) (lf 16711885015) (lf 16711885015)) (node (lf 1117027414004498612) (lf 1099000917779185732) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14564139145) (lf 3506559) (lf 9002839868166017318962) (lf 14564139145)) (node (lf 11953940565910847266882) (lf 9298275985030361579536) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 106390194929471084095537184) (lf 9150566962934502342742) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8255332411) (lf 7231754255613330292744) (lf 8255332411) (lf 8255332411))) (node (node (lf 10773348927599370608674) (lf 13422362659) (lf 972892974139195452) (lf 10773348927599370608674)) (node (lf 12175328519691862294538) (lf 11543412780) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1908841) (lf 1004413776973873164) (lf 1908841) (lf 1908841)) (node (lf 8658034801) (lf 8117477194329896861704) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9740205138888510980100) (lf 3522871) (lf 801734195516096548) (lf 9740205138888510980100)) (node (lf 92487031301390908245950482) (lf 1008913531129298998) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076869) (lf 8264961094718503436332) (lf 51133264076869) (lf 51133264076869)) (node (lf 1657395039200723048) (lf 882806688410271800) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971768328) (lf 3162467) (lf 1099008059235991588) (lf 1224996691971768328)) (node (lf 16711622837) (lf 1117024662070427760) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139091) (lf 8265105217603160948794) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880279) (lf 1004418179181199434) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 927848735286345744) (lf 8560262125584258891826) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 6862963500321660567580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925349) (lf 134155384815679) (lf 1925349) (lf 1925349)) (node (lf 68727732084797) (lf 1098953083654012936) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1035927981061849222) (lf 15033983072) (lf 8560181070686570725444) (lf 1035927981061849222)) (node (lf 14832722061) (lf 136351119769646) (lf 14832722061) (lf 14832722061)) (node (lf 1080992019110461640) (lf 122607492284452) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227907) (lf 882782497342259212) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 8707628891700623392780) (lf 1597573)) (node (lf 1417261) (lf 963864889196724268) (lf 9002956972751445442630) (lf 1417261)) (node (lf 13893197967) (lf 138550679928886) (lf 13893197967) (lf 13893197967)) (node (lf 16846250187) (lf 134148203995172) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624270987) (lf 3227975) (lf 891813885987192868) (lf 13624270987)) (node (lf 33538930286629) (lf 927851487487967304) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 8265105209906579554348) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846332147) (lf 111057050353724) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286291) (lf 3457393) (lf 7231952432688632627242) (lf 1286291)) (node (lf 68723570860085) (lf 131951059927056) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057693) (lf 9298276015816687157320) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445145505848) (lf 1099000918718709842) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 778273) (lf 963877533110681628) (lf 9002893914660080746552) (lf 778273)) (node (lf 57729259970569) (lf 8855337961075482624028) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 1004418174752014344) (lf 7315693637) (lf 7315693637)) (node (lf 1139548161054703836) (lf 7453313342881852227592) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 990868890009960460) (lf 4630618117)) (node (lf 1433647) (lf 1008913530592428078) (lf 9003056054142271029322) (lf 1433647)) (node (lf 1974417) (lf 123159127523406) (lf 1974417) (lf 1974417)) (node (lf 15906726061) (lf 1062972118746890278) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537279629) (lf 3195219) (lf 134148203708452) (lf 10537279629)) (node (lf 31339772698647) (lf 1135020368882270286) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 7896107282434980642868) (lf 53332287332425) (lf 53332287332425)) (node (lf 112434676557187077582389332) (lf 945863680263340100) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 3219847) (lf 8707755008982864412714) (lf 14429642899)) (node (lf 2097336) (lf 9150485859658302554128) (lf 2097336) (lf 2097336)) (node (lf 1826911) (lf 1008923970718318676) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812360920) (lf 1099000919389798492) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214830097) (lf 11677491246) (lf 9003074058645175894072) (lf 2214830097)) (node (lf 128106595131529) (lf 8855446047466539712540) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 1004396184787566604) (lf 7986798631) (lf 7986798631)) (node (lf 2105567) (lf 7305793433487435923464) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355786375) (lf 3440943) (lf 8560262104693537964044) (lf 13355786375)) (node (lf 1974447) (lf 1008913530995081268) (lf 9003074078436385194076) (lf 1974447)) (node (lf 133605361344659) (lf 136354072559706) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175194319) (lf 909824987639660594) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 3244381) (lf 972892974139195428) (lf 13892706443)) (node (lf 1107986675685179542) (lf 981902379597906006) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1117015867454570696) (lf 9298167918430513791028) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147507) (lf 1004418178912763974) (lf 8121147507) (lf 8121147507))) (node (node (lf 1946378251) (lf 117660831105059) (lf 1044932977064640562) (lf 1946378251)) (node (lf 11953940565910645915652) (lf 100066027552796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1153045214564942040) (lf 8855446081551400173658) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 16980599027) (lf 8559919828922833928200) (lf 16980599027) (lf 16980599027))) (node (node (lf 1368103) (lf 13825761358) (lf 990910671452045372) (lf 1368103)) (node (lf 13893197963) (lf 131952938975276) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642341) (lf 1004421473555382284) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249050865) (lf 8560262102494514708488) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9731907719) (lf 3391803) (lf 891806189405683748) (lf 9731907719)) (node (lf 102816485367955) (lf 900822190994817082) (lf 102816485367955) (lf 102816485367955)) (node (lf 12544308438262711230546) (lf 7600959372857044434988) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16175194345) (lf 909828286174543928) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 3309923) (lf 7231952430489609371686) (lf 9731940489)) (node (lf 33539064487979) (lf 6862891436130552741904) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 927851480038883400) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577650871) (lf 1004423676739420234) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537319477261) (lf 1135014318145765392) (lf 9003056040948131495986) (lf 33537319477261)) (node (lf 127008023109831) (lf 8264916049926136627228) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925351) (lf 122604673597448) (lf 1925351) (lf 1925351)) (node (lf 68727329366077) (lf 7231889363602151653384) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 58827831894059) (lf 16644333688) (lf 8117477227315245695044) (lf 58827831894059)) (node (lf 1613965) (lf 109963242962996) (lf 1613965) (lf 1613965)) (node (lf 1925227) (lf 107758515421220) (lf 1925227) (lf 1925227)) (node (lf 3293443) (lf 972854491231846412) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p38274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16dc9614ffd83a60ac493c460d807600e486585ab0b2615f42bd857707da4a543018e01006a3ff40fd8099043618340b688509ffb00ec01c907d240242ba404c00900062022451d28b0379214609a81bc900b2014428480b8012001c00085c103ce0dcc403c84f06c3239c4514207819a01c4067803b007200dc01a8009000600049518ff706964a647f68207200e16cc9604207807200dc01d8ff706964a8c2ca80090006201c2ba83e707f60d847fd90010c060f543be88a711521fc43fa8903121a249c44e880b0c6624142ec8ff9040e01a4239847907123ff424c8ffea5334a8c2dd92cb1092213c3f888011206228c4829298a56f4adc42952d38f6e19dc4a692d1929e2462967c93d114d4b363f8889aa597001c00085bb03cd4aae003800505364aaa949c89b127a240a0d5c1ab07fe4a4a964c93d10a506ae949803b007206ac962c405219906ae01c803b252606ac0be80cf01d200d400480030b2a4b12963c29102514b161f68403252a432430183d5114e1fc448683a7a58a1e0c31c821f04520e9a962c03b007242ba958c02902514a4e01d8039006e3fdc9588039006e00ec7fb834b035601c406780350012000c000929325830d941f383a31ff63fe430183d50b720dcc30488a8900f00e401b803b1fee0d2c01a800900060f9c7fd860307aa22a43fa889d120a201c7fc52938356165401c803700763fdc0be8071019e00d400480030b66401c1f383fb1ff6400430183d50efa229c3f88903121a249c40586330ad2176435f86c108e60a4494952b9800e000c3028202a54f04ec0de487b900a21ea900c009000e000c114820310a621643f88801121a22bc31c83d50efe4802461c7fd11852416004800110ab16e41b946c98fea2412103c5e90ad21afa0d5d2a307fe03a40678071019a06ac103821f254605f401d8039006a00240038003000241cc86584810b921a3411d90cd0c0a080c42a87f5113a4a9c2fa85f7075a0f0486090c706e2121c24490c506a2044c094846505f21b2435682b4a54f00e401d80e9019e033410392a30902087c003800304764334302820310a61fc448690cb215e164c95c92978efe18e2103d2a302fa00ec01c8037006a00240038003252e0e9c30792c107aa22bc4008859040e0c8495352ab85fe1a5413c46098fea22720d5c17d019a01c406780e9007600e401a8009000e00040d5860d0b76079c424884f0fe2200448188a306e6182494cc03b007200dc01a8ff71ff20d2c1d183651017164c2d985e9200e1c3c3868ff302aa3ffa404c60307a9201e1d183648c1b00ec01c8035254618261d383ff090308d483e43a7818a02641ff907c865f22ac49888c084030d2c1b241ab819a01c40d681ab0346067401d8037000e000c00092ab065e16ec0f3884910961fc43fa88dd1206215445f82030402158c2b586050c12183430785e70bd21f5c33a89191236247c40588071012235c4a6882b118e23bc3db8185030e1b8c3838705064a1202197d2ab02fa033406780e9074e4a8c960832f25320ffc01d8039000e000c000868d04764334302820310aa1fd442581e70b6e170486092c3875a17da197c03b0072001c00180010af215f494c85ad0b524ae484990af219a0444302877f0406214c42a87f10fea221c42581e5056e0a2c147829105fa0cba94cc03b00724a62960c03b007200d4004800700064a5c307820307aa4ab442c52a3807600e401b803525463fdc80192bf86960ee41b252bd8c724aee45392b7927a2432952c7d30ced21a649f884a874f4aac06680cf007600e4003800300020e9c0f3884b0fea2154454820105fe4a9495b43a7807600e40038005000600042b385690b6e1704101885510ae21643fa87f91002212c43488af03ca0ae495b83a705fe09e414d929907fe427486090cf075a1a3439a85faa57316ac2d690cea5330ffc86543a7a17642bc2d690b1074e13ce34685f689034a642ad848109e6148a955c21f02fa033406780e9007600e401a8009000e000c00092ab03ce212c3fa88a9256e031404d92950c1e0f5295bc03b007200dc00480031fee4acc30283e707aa3fea955c21f02fa033406780e9007600e401b80350012001c001856725560c84114820710b2200445792b3018a026c95ac3d525294ace7fb92b187fa4012957c11102514ab640088aea55700ec01c8037254d4aa63eb871aa54f3fd4952c3ff215d4a8e7fb85ad20054a8649e8848a53f21a494ec93110ad4a6e2dd85e8a53306b40d18009000a117422c851709e14a5e062809b252b0ffc86152939ffa4a460898128a51f23bc946c92110454a2e09f814300654a260a0813d006504d609b813500654a1e03481f6a50b21f44a78940a5070274126821ca5030ab436dc11105151b5636d85790da949fe5a58b4909762d1293ed27d08d611dc8ca527da32e11c48d5527b871210a41c5527982221a8c14552778362065a93ac13902b149ce0e780270b0607e2938c1b3032d49a68dc82a5214d3f361c8839f07363f32933c1c703b1453e9339269229d408e8118ff5053a4112934d269217e0a548b1526f8f72083418b5267a4ce0a84149829f213149b63dc926b82da0c52934c297054642428a7d14f24cf499c14d82a5211d499e856829922ad453e84d914f053a463a932c06100ca06f2931c0490251) (ReplayFast.packedGroup 6 0x15e42ba81f708ce228a973c59307de16c48cb836b2402225c4008845214a4b9c933822d230d1ff63fe90a4a4030d0c1ad803f205a025c90047fd8c4e0fbc96e85d70b6a4a643fe52e3921a24f447b47fda5ba0fbc95991b3234a026c816803d0ffa440444d88530fe220f495c489b87de469405291210c0a4acc0e38089004215f42ba8203047e07d23fec3ef013640b401e80a5224218142eb862725ba16d495981c70042164c2bd85750b76499c41e87f111ee15cc1a291a107520f7c1c343ef913615f42bd92dd2366429497b92f5232e011c01981050b6246c40e385930aee04448aa869525c620f43f8886704f20bf497e9121043a0fbc125910087df4b748d9889b214a4bdc2be857b25ea465c0238033022245540e386950b2616c48d892e3107a1fc408991ab0ffa11cc8d688f7069216ec2b9860307de469297ed0a5038e4b748d9889b0afa15ec97b92f5232e011c019811122aa1a5408285930b6246c4971883d0fe2219c13b82b7022646ac47b83490aea18142b985bb03ee4402971c1c725c6075a974c1c7007a08c40ee47fd90861ff449592e9230d4bee3018634a5ef15f42bd829d22aa01140888032a5eb01148528041038e226c96e91b30b2615f42bd803325ea225c400884503b60a7497b52f9838e0a9411081dca5ef04448aa52f586860d7c23a811323554aae302822b0c69226e44d92e723624aac8c352e78b6242940209196a5574b9c890889b00be46842dc805d2202013c01190a50452181400181c925ba46cc2c9857d0af20a940eb883d0fe22124429886703d2081495582b705fa0a3c8aa52e79136017488081c925ba46cc2c990a500820a948cb85b123624b9c11781d6a5db03140c881bc9137226c97690a4a5e70d6c31c92f191264bbe498890ea5db017488081c925ba46cc2c992eba56a076a0ecc1c90b2616c485281d92361226e8528023009e017c8d0889b232e16c48d8883d0fe223dc429884900ba44040e485b9068a4b748d985930afa15e40f482b725d6448430282250ae61a548aa828f05fa08140468093205a0fcc8d2489b908a200444b883d0fe2226c2dc834525ba46cc2c9857b0af20e441ba835d090e11d423291aaa5d7017c8d085b900ba440441e87f11092013c0e481e7047e15f42bb821925ce19248d852e78aee15f402f91a10b720174880883d0fe2212402781c903ce08fc10c92dd2366175c2c9862725ce16d2974c2a50efe1b12973c21f10821fe4487918707ce1dfc3cf91a4a5cb2114400889706b54b169628852a5c34b8c8d852dda5c242942d991970082071c2d791b10b264b740ecc1d925c708bc8c352e1a14a16cc8cb80410686164c970835b06d70e341b552e1a14a16bc8d892b30b66465c020859325bf225c400884524cd4b764228801112e42942d9919700820d0c2c9835b0b66465c2d591af0afa15ec2ba8e89071a0e441cf91a11f46017c1c3804508464b6601a8032a573071c2c981dd256b0a948c34b658dfe051416e436b86d64694052809b224240b45b2822321492d961b591a5256a225c40088450b264ae21b5d2d90686164c2ba8089005a00845b2888f1126225c3f887f91002229c47b890f108a4b748d785a90b5642948d891b3038e4acc301863903ba0f5435984110ae60e1c1b591a0a5bb008400c839f1f464b6e0818086a5b33a2401f803b205a3e8c482c09712092d961a185930aea0224016802116ca46cc2d785ab236246bc852860307224acc8d0838708220f5445387f125af20f49334b658686164c1af8579005a00a474484752356119c0bb92d923420e4c96b8b64a5b300b42bc802908ce05dc232857500423a241c384a301be06f296bc4e1068602241c88393235e3e8c94a85a901d242948d892b30c0602cc42583d6a56b0d0c2c98579005a00a404d902d007e0d7c95a91a1072246bc2d591b308fa11d48d692d5a35613d423352b58aea00b401092b4a597229c962c93d111d4b0e3fc890f0c724b063bf9186a573026c816803f014a44840e581d921494ad620e8386a56708941189121013240b294cc5b12362180c1a390a50b6646cc2c98579011200b401483ff205a08c41fd91ad0efa1e7c48687f1114e0f5c27084e308ce46aa94ac0210032021a93cc8a7127a20f2900c3431d120d6c01f803b16cb40b47d18905812a22be0a381bc91471bfc0a284aa913b07040d785571066253c4744851816a212e453893d102d202e391872d0f991fd604c80c48c770f042f987270e721f3216bc5c905ae01940fb46378c76158c31b47a1829206f23cfc6030c71081e1a583bd06c906ae3b68312821f1644334869f0f99043604c80718496086201ac10f021a06f2003c007006a0ffc01a803b00724b1201ac03b007200dc95940078356033403880cf01d2031c103800707fe00d2306c54f0cce109a1d3c229210d00d62ca803b007200d400480031c020fb420192952192180c1ea88a711521fc43fa890d10962274965890520e643040e7834d00d2174c93d83a7032202e4451400787fe001a240c79f0f721e82003c03b007200240018007043e120430292b910b2200445783ed2569001e01d803921961a3470080350c1a001c83981cf0b9217dc21489e316ca064405c8850800f183401c803b07da4a5440488a90fea212c865868d000e000440581e72182)) (q (ReplayFast.packedGroup 6 0xe0a1c2c34d0709119e1a88466894f153425344a98a9a12a22afc5490abd142e2a5850a8a0f152c28345058a961412284c54b0a110e2e1a6838aa71b0bcc9c6538989aa4e229a8c35126a14cd60e8933491471534451484983a6212216bc1cf05ad07d62e981f4919f23cc4674873927221ca9cbd3970d854e761048310a7371b0c9ccc35d272f225c4965395849a027410c539380ba01a41e4438b80d2174c1c5539181c20374019435d86860d729c7c583004e4b029c6c6f5271704e416e526f82ea49ba232c35108c94e2609d9362a70f05840c453858fb215149be844711ae23644a7894511d2232c42b819b09294e0e2d485f8a7031f64260851d26d24dfe0e088f5031220c64468830a6fb059c3ae844709dd4dee3b283128ab715042ad5379898212dc6294365808e0d929bbc54d0a92137a9bac5c90bf14dce09c82d8a6e3070428e936f8a821f6442b936d8e2e4dae4768937927224da9b4c541038214742ab53678b9217d29b2c24b042d11963568464a6c7153437d837b0959119608e8464a6c301249afc2350fe94d7626c855ea6b7044c2335359a6b211c423590c6a6b3437c23b90c4a6af3854706846b1c214d560ba8316a6a701740fb53518a961534230534f8ba217343e64277839a09da9a6c351022611929a5c76506294d2630281cb045220029a3c7e3067d4d161a88464a68716e402a85e900f24d06483881391ce204a99fc13905bd4b460e785c903e5216e968885aa67b033412445bf8b7e1a5c163857303d22014480533b8a764cda99cc765062d4cde0b68196a66b188c052821aa6671f4435b8786a66316642f4532f8912132a1acc34306b14cb60e5808d0409488e1e4842107154836911920d073247ca98ec22b263949ee93d83c8a4470e7c1c99222a6570e7c2cc835ca6531f4c3c35327827612aa992c03f263d4c8e34f86a306254c860e5809304094c7e2cf835ea63b167c30283430396023401f8205258a0d7a44bc8e7112d4c6e0d88158a6331a2c33f87cca62f3f647f284751f894c562bf85810ee14a1e2e9928691f716a42e492d483df1f0c0f7825690af13042ab484d8fda0cfa411c7e30f391ba60e187db0a82195c19d80cd05fa23a4477894f124220cc42d894d1046247c989824901e603d433a867703f616ec029808d006e18142ca820510b2215c47389310ffe23ec42680150ae607a409686e9035e1edc0ad874b062d4c4e32b833b019a091a48dc943128a246a988c6570c6219d2987c5410fb6156236dc59d00721b6a94bc59d252d4c362d0860503960234974820326174b2441e5309869a153c2a6838aa60f1ca439d87cca60b024c1014867927a219a981d3030b4a168490c5303a19a16748675301823a11a2166c33905994bfe03a92fd86d6224297ac03b06b507d60e7806904a607d2975c94f10b54b9e2a08559030e4b9647592e3928a20aa96ec13b02b14b663ed85410caa106c33b92d111654b563b0875f0b214b0e30d8668a583073c0fa5287839e4a1a95cc5ab0e6a17d295ac7630a6a1e72959c6570ced23c647988f0a533012496c520182720bbc0ac490f8eba059c182489b8a961dbc3e648498d5a0474145480f8d3a164437886d6900315cc97186388ffb166c0ed47f98b82015c1ba47f180ee1d2641f836b927e203a038c59300e246bc85285a9236216ac8d985ad232e01041b591870db7071c2b7c2a5045e07721b5d187108a200444b88410ff2243c03891af0b5a465c1a190a5008216ac8d985a92362164c3bf822f06be18e42b786032349076685292b5236501c62c9857d0af24b748d9836b1f46226c3fe91a5068e42940e38071220216ec02981d9232e0e7c3a487f1109207a415b920103b60a4414e86db22a948061cf834725c907661b58fa3214a226c3fe91a525ba46cc2c985b12362180c0ec9267258621020ecc5b123620dac7d180712202014c2dd90a5038e226c2be8577043e0894959912103b2086441e823f0fe221240f348a780aa01e2038c36b1f46429444d8593114e16c48d8807124ce21043fc890f0ffa469496e91b325821e7a038c57d0aee087c11292b300e24482453c36b1f4642940e3889b25ba46cc2c992eb06d63e8c8cb839f11361ff48d283470b264b923a4c1c7107a223c48181db06ba1aec2f447458e921eec3a2489b807242923fec7fd07ce465a429d2ef10811ff696e83530bae0fac2da4571809e01e22b7c47d08ea46b48d5811325a90fbe3be863886d74b748d9857d0af615e42ba83ef004200a404487fd0ad215ac2b886930d2a46ac8aa836b232e16c485291b1256615bc8d280a501364484816803d257220f43f8884910a6081444d82fd22020a3c15b81e900ae46841d483890946128416f456f87de0dac94c919686d74b748d987fd0d2646ac2b7856b07de022401485930af615e490091ad08fa0dac1ab888f0fe2229c973902d01364bd48d25201a4020fa48d252f7a59a223a900c3ef25ba46cc3fe8693235615bc2b580890052164c2bd857906d6480444787f1114e4bd61eb84e108cd4b9e1a992dd0bae4b9c2da52d58af615e423a92d48ffb1ff48d885b1232e0d0c85281c707de022401480210b2615ec2ba8e8906d6480444787f1114e23dc973902d013602648d291210c1e15cc1eb83d50b76138420891010b7246841c5857d0af6) (q (ReplayFast.packedGroup 6 0x65aa2cc1790629515e2bb85870dad0a0e1068282a8ab233447654538b561b5aa28c8d911d5513e177884ca89b033c079544ba7f20d72a24c655019e4c32a23c13b095d0a0e1418032a80f0584a03544582d205ac0195407864a501aa21c41b072a19daa20c16f032d50fe350934ca87b4a3441b543b923219d2a1cc16d267150de2d986d6a847195c06688bb1166209c4328919284550d632b80cd11d223bc975928d123e508e989942301e550ce3dd87c10f3950c640e8914a85f030c3259337032e1e740b58761043a08f2a16c7650f3950ae320879ca8531bdc3e654278cba1062353c6a70f99509632e8246a84708ac33a54218bd2507e364883ea74b4e94207541da55a20e2a0dc03f01695066310821ca82f1d8c296879ca82b033432b930ca8274ec407953e9864a4fa2a08c0cd01e5503e424850aa81b07ac16f87c704ad502e28f87d50ab150260b094078ea60c1aa02c5b304014a9e2a692a68ddb1bb42b954038246047c019540183fa0c1a9ffc8cd092d4ff626892dca7834f0433a53fb8c4e103a9d3c7db274e4e829fcc84711314fde947855aa7eb4bac40f53f3a5120b7a9f8c0d708354fbe28f93eaa7db1dbc285415d82ba06229f5c1c1015e4e849e888ef03464a3407953e982c2147c9bf53cb8caa4f2a4a5c83112954f9e0b3875d060d4f962e493e380ba4b029f0d3a70ab14f7e2e492c0a7bb05bc28453db8ba60e229ecc5a104624ba49ebc8530c714f460e093d0a7ab1f4c9ea93a0a77f1d4c4a1865703fa2464975887d277e091a3d3c1790ede142233cc7c7095919ce33c87a70ce54f5647588ef122e247c3c487ad0ce94f4e0fe8246a7a34e849e7d2e503154f364788862a797033c20c53c98b5617e29e3c91f0ced4f160b0818aa78719541b4841aa7834ed42ad53bf83460c1a9ded33d010d4eee0b187512773111c27753b78ab24ed64788922a767249407a53b19166207a9d7c5c926a54eb64618894a7571d44277491b92361e229d4c1b702b14e9e3c49385922e23aa9bed3a126e34a3c07a536f86b64d9644b8838a68723f4474533d80b2016c0de532b8ffe20e298fc5a90be94c460d78900a61b03cc33a8925904e2492982c5a327354be61bc84aca5eb033c07a52f38faa147c2ab52ed910a23d2973c11d0d5a0a324acc017004604a24abc04925d922762a0889c92ab0d0c97949538dc64e124a8c4c126dd16fe0e485be929f0e649a1494d83824b9a4a2c4c126e1215e3ec885692871f4c98843ef8b3a0fba49fc54326f924f601d932a9273073c9b2493186764cf247dc1cf11f524861a1931e91e708c498648e786864bd246dc60f260921561a28854911b169497c47fd838e1ff2086c1d1021907560e381d4848f0cec123420583960812101c1cb04050f661a383d88ab315042ac436f868a0dba1bac34506e90b3e19c82ce83d307240f441e78392079a0f2c1c903c9092619d824887ab0d1c1ea42cb86720b2a122c33b0489076e0e381da83af071c0eb41dd838e077213cc1cd04f109d60e6827486b70d0c1ad435786860d5a1afc34306bd11661a4845886e30d141b84373868a0dca1bbc34506ed11561a4845488bb0d2422e44578692115a278c54309e110662a38418906b223441a4885911a221243bc88d10ed21964468864904f223441341af91e606ba417c8f3105d22e647988b8911723cc46d482591e6209200ac88b0029211e4458846903b222c40e4815911620523ffc8e70ffd238e47388e29037239c40d48c591ce231248fc921123d22de49088b690c3248443048c992722322437c93910dd233649c88cc922f25144a148d9928a2362463c945118d21fe4a2887e91fb253c47e4803929e200a46bc94f11ad22ce4a788b290fb253c43e4871929e21c2376c9170dd924ae48b892a91c3245c47048d5922e2352444c917111121e648b887891bf24c446f48ab926222aa40cc9311031234e49f88d291ef24f447b47ef927a1fba45ec93d11791ede4aa87b6926725643db490b92a21eda480c9570f6d23fe4a987b691fb25343db46ed92661bb2308c90b0c2115ce47e857291f323e42b948f791ee15ca41dc9010ae520e647f8572835f20e40d74837906e06ba41ac83b035d20ce41a81ae900720cc0d74015900600523ffc7ff00291fee3fd80148fef1fdc00a47f38fe600523f7c7ef002920ae0e085410ab223ac4a2882b270d4e9620e83e48adf071c2ce856e860b0cdc1824307866e0c1a277c54309dd12562a28494892f151424b44178a8e105a20dc54708350f4e1a383d287af0d1c1eb43d1868e0f4222dc34908b5155e2a085568aa715042a945558a8215529cac1d127290d961a58364a6bb15249ae5353839e4d4a993c54d264d4cee05f933aa6b70d449ad53a385ea0cfa9d0c1c3261d4c86307932083df03840f753018d5a4c02974c5a125d1243e19b890e8ff30d143fc539f8b5a081a213c54f084d08560e882148433074410c421783a2085a281c54b0a050f961a783e4a503074c940446186a211820fbc1cf03ed07ce0e781f283f3073c0fc421b83a2086a941c1d125050a1e0e982868517074c145446986a211a2231c35108c507c60e781f087130d341c444af8a9a12ba256c54d095912ae2a684aa851f074c147428983a60a22146c1d3051908760e8821c870f0d341c34383869a) (ReplayFast.packedGroup 6 0x577c6ed539babaa377c6f395d10b321efc3e48ded0e7e11ec38695d905225784aee939aabc315342a586910d2611846ed55d9981a372c1528db6abab57646f395e12bba577c6ed95d10b32575440a889912120d74ae684710e06540c6f155e1abbe376c6f395d10b3237b4aee847506ba226440a95d4abbf15342a595d6abbb01046db55d9abb200ec0a98d7aabb357646f355db8d424d42aecc2912ba21664aa78db6abaf044c231530186a24c02ae9d5d31ba557562a6854f02a635ec45380791ba6014cae9c38b1b7557462a6854f071a0e7c1c88d7b1ba6573e02f8384ab9b16642a6854f29f6374c1c58dbb0b7617a41c6839f070a017c6bd478b8faa1e2aae5cbb32b9314445d655c78ede05e418b55798c06167cabc53db80d24f6aae2c5410a361ad442b936b0e35570e2cc84430cd60d5cae0d4670bcd56fe02b81e6aacf023cab34f8784463e1aadec5c7070d56ee22c800d06e956e6152822d03b956de3b185028bcb1c342f255b5845e4112ad9c08f0165022e1a4810901161fbaad8c16f0a1556be04783d4ab5b16e41cc805506e50f5630183d4ab571814115932cab530b440fb55a78eca1e62a50c5bb294156962dc83990bd1568e43487f2a4bf157492f55a1827612a2acfc38f06b5530e37f94c2a617023411182052616567602081dca57b023c30192bd07a9566e01e80391ead5646085829904f256440ee54b1856252c2accd3ad06bd565e27a935aab2b01042d3835eab270c94362559190ce20f2ac7c10b2b1d56162e39584ab1f1a6c22d558d8f2a562e2d786d8ab13004413c55738b4e0104ab9556daada0772ac3c6050c71561620e8382ab0715dcac0c5870da155fe95081e6aafb181431a557b8b0215e42fc557986be4bc431a557786ba4eb422c55758c0a18e41929320aae755b40ed557180a601e2ab7c0ff010d55b6422889706bd55ae1189266aad318141f7556789c60f5aab2c39f06b5558e0eb956190a618d2aafc0b50a321e7aaaec5a10072499aa85c2ff2a15556e2dc85e6aab34b3c1ea5557802e0802aaac85910365422aa9c6a12689081e2d58206aa93180caa455518f0654a2aa7c1db27f20d6aaa6c58704394bfe01d92ff06b954ce01d9532aa9700eca9c52c5a58a0d6aaa4c66b0c6920ce4398832aa8f04441475545a9ce216c49855438b5e1e5436855418b0e1b4aa9fd44b03b554f6a9b81daaa7702340595539aa660d6aa9bc03b2a570e6402a952aaa6b188c052821caa67226440a8078aa6354ac933552f902601e2a96c60f07a950862cd94210ff954ae3a48078aa5316840ee88530f3d549e2d584f2aa4b023ca91c845103602d2a90c4891a85547e2dc836eaa3b1264a8dc05f07115466049860f07ad545e04780b4aa2b210c49586c0aa271a843685511823a1ab4147539f809a4e7aa87c1d52a1b541c059550b80060014102929f04f1542604680b4aa0f206442054f5a9ea076aa82c19524c5540e3ca86d4aa03026410a54ff873216e402a8374a9fb16cc1b254fb872216e499854f989324d32a7bc69b02161162a7ac6c31256210aa79c53b0f3953b61df94eca9e316b4a77c04d040153b62d68364a9d71a849ad54e980ba07c2a73c6570ce9539619b875311f932ee5c28cc7064a32ea353c6ab0d4d538e3a98788a9c304ec2af87bb0959537e37184bd0e2d509e06b94268ae7230c2b9540b8a221d443ea81c128160caca4554998386033ca4c855aa9bb02fc0cb54db87364cc2a6cc053007601e497e83588a0f05e43b78506a91b1f54a4654d78fce1d0a06cc0d901b600caa6ac7e70abd534e0b08753060953463ea85110ab151360e1944ca99f070c2ad5409865a07f4a0454cd8a3e3142a65c5a706b94e169c2878aa993195433a482d923e20b294cc09903a24a62a63c5190a2e35429e7d3cf0aad531637282cea37753148dd871124c153163868715237d35766ab8ca50a262e026abc5110a3e2df268bc5e318d5344e6ab8d130976345c2888d1e9a272e6428f8d129aaf131425c8d570a223572a61c145095d5306371871a822f046c08b81bca97f065c99b816b043552f61e285faa97705b40de54b982da0c5aa43c133290d52de1489495229d51a6a34835aa96b186410c54b382da4d2aa58c6a30dad52be0b18517031150ee0d99395062d17f647e943a8bf717ec2ba85fca95b033c0df94aba81652a694780f2a8931f6c0e19448a94f230c22d543da87a03caa52c0430189528e2d786d2a943014c0f4549f8382502aa4ec7510f11526ea3d8188827b04f416c4943819a4ecc4a154998832525e45b88ee90ef04cc43b549582220a1aa49c1450959524609d84aca91f146c9ea548d8aae522e9c2878690ef151419b86eb04d60b3443b8932a7c31f549f0548986a20d3c28254878dd60b32a42c3e302ee1422a21c655103e209445989232885520e3e981bf0c624ffe057930c916b4ffc45a5481906a22eaa3fc1330dd64c429d8d3b101e951f64a5818aa8f720bc441485d90fe21729eac63127a951e602985bb265551de02487f4a8eb0124062482b8a3e20aaa39c13b25f151c613482dca83b106c20c85b9283a0f5aa37c165060951b640e8898a8d722ac3fb54698bd2519e3648890a8cb1db41078316a8c7011499e8032a8c34e142ab545f81ae07eca12545d8b9e0e22a2dc16f0a5e)))) (q (q (ReplayFast.packedGroup 6 0x42434c94a69ae70d1c29f8489092235cc795855b0b2a180c47488b311fa1a64a0e5357811e0d1caed854d1e463c4c79c8da71dce1654301803700aa16e42448375114a227c304836111560f5c9ab8ac11072114c00a53579e26113447c92d9838e4d5a7a4c5490a963d0c6a38c970a3e192c6a64f438a92152c28e85211946192c6b14f358b3600f40ee4f2789c6563a781d2ef1e053c5e351811105620a32781c08f0c06559c1eb8f0304623832781c08f2abd3bae7fe8e709d9f00f42cd92de9d5b0b447fe4e8f807a166c2a6854f045a3a647558ea71d463a84271835f111e4a8496788bd2ace563c2b3856b1caa116c22a8ffd001a122415b8e9d071607a47134e6f8d12193270cc5a72b3923fe38b893711fd0dce02b85c106e51fee46187fa9bcf4dac38f4b05a596248206ac0d51c310f3e30188c1118622ac44a83d70006248206acb051d9e0f3c79a95df1e2e11c4af48f0301aa167c30180411242224c9778ead0f0608bc31c485180be4c221e7c0d52bd23c0c5828ecf0c060f3c2a4854b0806379c047803f1cde14f40be8e8f2bbe3c5c7568447046621441eb4e8f8a92152c737853d02fa2c1476784031bce00fcaf48f03011e03544908899103a574405a4e6f8806379c3b98b051d9e00fcaf48f03011e03542cf86030c4e0f3c3e287bf1d5a1e6411995db0c723c5c4868913259e225c1eb844712412c161fd95df1e2e2c147a480d50c4e57a478187c50f7e152c79a879708e6138c672c77d1a992c165828ce51e4e38f62d98dab809a0edc1004ce58b660f3c2448eeb009a0e8c1004b458a9a153c5a240d581aa379c2028f4281ab3d0caf48f03037215343e4854b0a9e03542d784011e6a0ff4767803f2bb63c5c271847125b205540a98e8f1b5657bc1c98eeb071638f416f8ffd19ca0ae473755efabb63c5c2a583591a0e223c26e88bd2962563c73752d98a9615246a383cf0f7e1f2479384bb1a960bec3a34b4580be0ea41c240d59e8603542008f3481ab3d0c06a803f07fa3b3a06ac3fd168a3d24767847d0b460d7c44788bd259e57a4781808f0d26138cab383d308b6182c08480d49aeb06e42a687c90a9e0e2c1c182df0b020a2a06ad5e91e06138c7a48ecf08fa0f3c6ba87bf0a9215343e4854b1a8e035468384b91e4e05543a084de81ab15242a58d470a7e10dc21c8d49168e1f6c0e180cf01aa4b62ab4c22b2ad157b62c38468abd357a41f68de6abd715242a58bb31a9a144c6a855e9abce0fac7a180a91c3208c411e83e91d5a3d0c05487c50f7e06d479a879d032e1e0c0c18b80abcf152c2a795d5814a188c1f244938ee614f206ac49309221054209931081a7034c06a87eea84b24ac35f4d418a9a152c9804c738a9a152c2a78383070a15fc01083e4976b010496f835e928b035ca1246358c82110a1e7c5490a9a152c1e786351e6a25146aa95df1e2e138c2388f0307ce3b3a4a2cf350f8a1efc6ac8d45128a2b16202879c928b153479a850f0a9614745da81b5032d18d61fd8ecf079e577c78b84751e9211b479389451d1e15242a583e9080610047818de71e86180c01f859f0c6a35046398ac50a7a4ddc3b9838d1d5a08cc4aa4d418b3e379c04781531b56087c70c803f24ce2114409881b112e01cc059806f06b518d62008f4307d23c0c30184031bce15242a6866b086e137c562821f0c6a245470c884724cd2b162a4854d0a9631cc29e86cd158931ce2a68125158b3ab41198e19053e31ca1e7cac5079e3b3c1fd8ac58a96153469e8f35158a3c0c2718b45abbe3c5a562cf350a9a152c69e85491a7e144c5d581b507da065a1e7c3cf07d23c0a1e7c50d0a96153469e85491a7e153c6908ac5079e2d146a086550802100c7a18de7264a00fc44c881d2bca1f6c05895cd838255e6aee8558968b19ac20084031e86379c01f9578928b251433595cd08020fa41fd84031e863c0c7678de7007e2d14abcd5d12af12d160aa95df168a3c9aae6c66b1e6a575420283ff07da3d0c7678f030b3e573430195e71ab218cc489889706be0d6c25f81551e4d579e2a4854d0a96355469f84e308fa3c5ca758f48abab3cd42a4854d036a152caea8d551a7e145c0cb8bb6abab3cd43e287bf1ab250ac6a24d598a9a152c288851b1a7935162a6854b1a8a143c6ac55cd8082386265cc4c9169f234c4484b4588da3c5a582d5db1e2d2516ae6854d18aa15242a68c5304b22c1413082fb05de1f143df854d2baa192c3cc88230d5e143429d95e512892c162a6854f0cae195465c4945966e2d3c5828b450dca2512af2c7db274257769da8676abab0bec17a854d02aa577c79386d51e2e3d242378c46ab9b15345ec95cd1e863ab41178e18aba308cc75655cd880a379c756822d1c3101ce2a4854f00f201cc1c6939b81d2110a2f0c5490a9a1784402c4bd098a130c69f45e1871a15342a5854f1e4e368c2ee85e1073e0e647628ee307160e141c18e37009e0084011857f0b0207241f284691df63c3c1fd83fd07fe0d1c7918f2b1bbe138c3018037011e0f5c45892ad100a005441c94a102161a4c15b8e671ffa3cc2483cde70b325744aea8ddf2736578448387032bba0d7444c88471b6e57340ed55e3902a229aae6d5cd1b860a646e555cd8b5e52c2483d5d51bbe57846f395d10b32573448388972bba0d72af0c46d2bb3) (q (ReplayFast.packedGroup 6 0x536471840158eb20e7c6b8803f0b3211c41af888f117a4b3444c856d068612c429f870b1cde114400a80d3011a1842737c5490a9a39bc6888e8f87563b6a00ac54d0a9e11441b680151db6014c1c58e308c2302a4308470b8cb21d6401f859908e20d7c44a892b0ad6144435f87050e1623f448088e91d1e06742ad4ecf82a61782308c659081e189c3084e8f91721062737c56b0ace56ea1b6c45106da1fba735c3cd00e61784229803f01aa1664238835f111e22f42b584e308b600347378e6b02a636ca735c899102a00fc7354e6f8ad601cc1e685e108a611c401f80d50b320d7c44788bd09c6116c00688910d922254495856702a639bc35f87811b1e16641cf85e89cdf16641af8899102a1c3c0aa8d8b1cd70e7c03c4e61819e070c9fb80f49aef05546fc445381aa3af476b84530e1e055473c401389c60d1cab388ad255a230c41c801308b535ce2a6854f0b7616e45d6ce2b07163ae2303c24b03e1114e76b95df1d8211cc27187bf0f92114c30347fb868e3c9c08587fa8bc30f3403980d50f7e1f2439f85e11d7a3b5c762870d08f2181c2718ac9abbe3b02303c54b1a9517863e480730f7e1cfc1e680d50a92153c2cc803f175a0d7c44c88150c0e2b24387870d1d1235dc2dd81511b46014c73085e11ae539866d1803f071a01e26bbc0d50a9a153c71b838b0c162b3c0a88da300aa16e41c885990a92153c6b9d5c301d24bfa567c54d0a9e38dc1c58ee28c0f035430385bb0b722dea303c0d51e620e6c01f8599175a0d7c44792cf1e162b3c44886c9113220541a187c90f7e1cfc56487130e0e1c5474a8d7326a216043038151114e36ca305c1510791181e6bb92a101aa153429f854f16f63bcc0e488f70c1e181c305893310ca0e0c98483af009e36cc2f380772626079a6b9cf310a9215342a58f1f1adf138c6a384bb1a792eb623e84771e612dee2a6854f1c860e2c7794ac995923c2c79884772bbe152c78f8ad989c6352a567c54d0a9615ac348956708c23c7a564c7c50f7e15242a5847d1a96353c288879b1aa52b0e088828c916f0a7472a43cd80e60f3241dc10308850f361e6803d1c290f3679f95df1e261a4c06a844f0b2e3bfc047834701521efc2a687c90a960f342078f390c061a6439f8f2308de1c346a18d4b15b21144244883b116e005234cc7bf0f920edc246d37708a705543a043cd879a0ff476543cd8d32577c7898693089e165c77f808f068e152c23a835f111e226440e884711ee0f3470a8453091a325a229c54b043e192c05a8f351a9a0cac75543cdabbe3c4c1a3854d0a9e2b241e68d20889f15342a785bb0b72105e71c838b1dcd01ce06a95db00e6113c7898ecb0b3200fc20b846d1e46054c6d3839f06b622644238452916f22dc77344539c2a12349334417815203540398417089e3b2c207803f0b32576c789808f036a152c1af888f117a114cac78e6b0562333c70a81971d563b3c1938bac88a71a642d780d50b32576c78983470a9a153c5648ac71a422b0c1e68acf0216114c73588f70d460ac42db86d90c7a1642567c8bd2bb63c4c06a87bf0a9a1f243f78459116e1a6c7738e6b0722015402b8ffd296234146d38e3907860b443a34ac988a21fbc45b8ee70912015479181531b4d22de027854d0a9e0e2c1c28e39075e014c6d34699838e3852246c22d1d55113e20b808f0152103c22788b7091a11c42358ec50d32054c7a18d93006e11c434c808f159202d234cc6991c012b26238881710364b3c42295670ac638049338699845a3a62246d5db1d8212342cc803f08ee3d0c34c48b7811e576c27185171d8212342cc803f08ee1a6605a8f0f103a22641ad839f09cf054c6cf444f882e023caed844f09c63b042cc803f06be226440e848d016a13960c18ea2891b38341168ea289171864326444f8152103c2d78417011e576c2458ec10b3200fc1af888f11322254967881d11c20f5c2ff844f016a14a410f87731cdd122e05481b50a96122c0cb8e9903062eb2245c54b0152105c0da8599007e0d7c44792cf2ace113c0cb8bac889f105c30385490a96351c054840f0c4e576c0be818303023d2428f95eb0c8237f46a48e8f0fb612c49e0444ba76a19d220bd5db1dee3bfc75e8599007e11c41af888f117a112c78385af082e563c73086a305621b6424581831d41105e77f95db1dee11c4783803f0b320d7c44783490a9215342a784e709ca1a6469f8d25159e113c22880d3082e3bec2468edb0b720db447b87ef0cb20234308c41911721842246c5490a9a153c1d583851a12017c1cf8d9a882f15242a78d250a9a34fc6b8853f073612342448d091db6105c21c83af11762d246cd80ed10691a6677f80a9036a1444289848b032e2eca245c0a9036a192c0cb8ea11c1208b45bd444b81524fea039d5db01aa1f143df85490a9a152c2d9804d04020e341fe83b707760e8c21c843700e63bdc77d8eff1db611ac2448d3f1a7a14443ce8d4480e7576c1a3808f26ae01cc245846b1e56368c77185950c0600dc02a85b92ace1a64458889f06ea112c96c801480e73c6c6cf8edf0b2a00dc02a80730d3322ac34c4073902201ca34cc8191e05122e04785490a9a14fc2a5854f09c6351c6918ac91a7a2d1c6a481c3019e19543ed8d731ade3bbc771841b0c06123424588bb116e559c41a87b7115a) (ReplayFast.packedGroup 6 0xb9c567801525b2577c43c933108d611b422784091ae54cc62dd85b925fe175c1738acf0e2a1f243df8747189d4c26020839b2a7d397672e838b1c4521e62a6854f1c660e2c76f42e7a66216ec2dc92ff02a6360c98485610f8a1efc2eb801525b206040888ffd0562012401c82b70252076c0ca884310f20b9c38186d50c0e1e72998c5bb0b72054c6c185d7002a4b640c08039266204229abc4751dbd4c260dc87c905ba16ec2dc85610b6e175c00a818125b2054c6c1803903b6211440985711c5a4c241cf9356a61301e402781f68ae315342a7838326120e342b84d838a9a153c6cb838b1b054cc61c6856103b6211444b933126af0ffc6b953318ac20d6a98ece9d261715342a7838b1c4d4bfe2a6854f1cfa0e2c71252d98a9a153cae952d7a54220327a4c0412a7d06062a6854f03013d0e34482669e0f026410c4f038472043277bd5df02aa3a1414f8ea29d9f15342a795ce9d1f3a3c14a829f1ca93a3e73a82991ca5181e00a84050c0d39be020835a9ca3152c2a7809b07c9392e02582009beb0e541c88ec4920f3c1c2718f1a8c0f241c1fe8dce802b00541f586069ae3089c385c1830169181e303856d002a579c06a8df507d2385438583e71c011c2e302822b011a16541a1803f0e163884aef8e0d08e24c9498e888f1132224c17e88bd103a4bbc78b80b50c7237dc28c958e9aaf146428f8d4698e7519c998470b868611f4ab492f12649181e70e856d802a03542b6870b0c0d1a662a6854f0b7616e434c46078b36579c3038c73007a499c422889706b60f9c7694c73871a31cc7778399072a36bc0a98f2a9a9702a411e470b8e160054af3856d0c0e00f406a859b1a9605f46ab4d4b8e160054af3856d0c0e00f406a859b1a96355ea84881b108a55aa6a5c0150ada1c2caf380a9047a352caf386070f8a1efc2a4854b07d21e747558d571956144c6524d578a92152c28c8d571945352e30295e70c0e03542cd80a90f8a1efc0da823d062e0f9c1f4879d1ae2060c6a58ecb0c720cac192930a9ae300f4a848b771702206c18f884525d1352e48689152592211cad5831d25d11c2e00a856d01aa579c1f483e71c9e394401e859b1c8e1c2c422889706be11c4aef8e4a8e1700f474746078462088c728456d87d60052246c31d2b2502c61af946d0169005600a848d0ada181c737870b011e180c06a85951a961dcc31c8913112e35c476780b09a970054246856d0c0e03542ca870b1cde023c3018d711d9e15242a5853d02fa02d440e889901630fec7008d4b016235fc0a98e109ae315242a588451082206c6b84ecf81aa181c3858e8f8b2a55aa737c70b01aa181c2ca8e092ad60354aef8ef7108a225c7378d9b1d1e0fec75e4e8f86924c9423681531df539be42288970b2a0fec75e8e6b873e239a6b8d2ef016a18e46b7c17d0925352e06a856d002a12343038603011e1c2c2ca85490a960e7c473895511321dcc40e80b502fa14f256cc5bb00a6079a385c03d007e0fec70046078c0e00f470e460781aa181c44c8847168a3872303cad91b5e3c1c30380d51c3a166c96b870b011e0d1c0e3859b0fde499c08288451036339402695651da53396094817d01692d162cd926695b31efc0a8833e916f1c546064607811e0d1caef8f1b01aa0a4430382ad1c3a39c40e3803d1e6a042c41e87ef0e1605446d7470b8a9a153c02a80530d333bbc1c58e3e8c0f0a44aef8f1b01aa06e43e48e930d320ac47588e1d05ba39c40e3859b007a3cd4085869b2b2220f43f782ff10ce013c72882770572181c71f46998f8a1efc2a4854b0f321966092853c8adb12342b68eb1045a3872308c2a3181917861cf95328adb08c41198dfc89cb0554753448d88020052229c6190435114615c8e2a879b0a9445b41818b7616e4076cdf107163812075c6a305625632058c39b06b501cea36835a802b01cc1e68015016203ac34c80ec82131efc3e4848c81db577c3df87c90a961cfc076810909c611ac6a541098f8a1efc2a4854b1e3e11e46a58d4f0a22354c1fe879681db152c7988f0f08e62b62075c3cd00e6005405895df0d3215242a6854b01d63cc478f846b1add03ae06a87c50f7e152c3868f0f08e6138c1fe879719ca3caa069c0d30e1e1c3474440d39e621c5474a40b181aa3c2c06980b10e1e1c3474081551df5034e3df87c90d321cfa058cf0b2bbe3bdc23980d501621a6477d40b1abbe3bdc0588d0b07420e546cd8b451db502c62a683a32a423b6a00ac3cd00e603542f095df08a60d0c2cc803f002a02c477b8f0b08e21a4c1af888f01a623dc0e38e0881a715342a785bb0b7238c41c58eda816300fc06a85990686577c2a6854f01a63c7c058847d073e24f444c8815114e3b7c1c594d91c65034e01f84712ace4b2c1af40b1abbe139a00ac3cd00e6178422980d52bbe005477b8f1f011e180c78d84e7007e166423e835f11322054aef85490a9e0e7c05880e90d12110c1d588a71dbd02c623e803f0b320d7c44c881d09ca02c200ac56b079a01cc2f08453007e03542cc853f08e20d7c4478899259a22f440e8e6b1ae23c2c7678d9b073e005422d8011001a041c08480d30cb203b40c080eb25fd0606a40841881db00fc0c080ed0161034e2a5854f2b5a3a3c6804015873e00fc2cc847106be223c966854d0a9e0054ad68edb0716))) (q (ReplayFast.packedGroup 6 0x104ab642e982c60ba2224c4b3127e51442aa42e98382062a084c7d92981003e007856d021221446ef4109821215b417485d7002a0fec6f14109821215b417485d7089200542b984e307ce375a224c56d089115ce2a6854b091211ac69e456d87fe0ba60078109068a06042eb8df514b2166400a86072bbe0ba42b68ddf1c223cac7878e67038e010434d936f0bfe180c7288efa8adb0ba42eb95df002a29642cc800f021237d42b68dc31bb636dcaf0869b0216122402095768adb0ba42eb95df001e04246fa860714b216640c083ed0ada01041ad88910d9206042a4854d29b64de45d6456d868a37dc7068e1d1c120734244869b021611b4301857289db1224a7b42e98bae003c0848df5002a29642b68ffd05a2311c1748599030236dc6e395e100821c541ae946729b50ba6084800f1bea29642eb80150c0e15b47fe82d12bbe311c2cc81810a9a0fb41748df91d0a3a4c7408041091211b4301835d111e225496692cf11aa0dd499784c900161c4c1eb84e309da3a2c4a6819517550ba6084800f14b237d42b68ffd05a2311c15b87150302536c484887b05d1311e2cc8e111d1201041ad8899108e076c14f8ea6975b06042a4854d29b62b3e62384bb189529660078ec502123804aef8ec10912166c76281091bea0d9c2a4854d0bae29646c983c90072344468284c1129d296676287bf0a9a1f242eb81510e8e39e438a8c56801f175c0078e3d14b2181c76946d38d461b4a52cc00f1c7a380408481531b2600e4a958b45045e3a6243cd5cb175d003e43c800f021216642eb801502a636dc6e58a5900820a7ca9e4a598bae00546bd4879801e175c0aa84e7802a371a224d5db0bae0a4e00a8dda801f042400785992bbe38340208ef703b654dc273400f8212175c007860702aa38747498293053e3ac2149c3910b32175c3038e1d0082076c422881302a6229c6d7400f82aa042400783910b320a4c7a488790076112243cc3910b320d7444c881502a6229c6bf4293872216641498357113220540a98d7f0076229a149c2910c4e0e442cc81810f8a1efc0208a5906ba224436485e90e061e7436a400f821211c443c800f05262964745829f1d5529661488049032a4abc7474293852201246fc8e15032a37f40948293022237da43cc03b008211260a98d7e801f0e442cc83450302152c43c8acf259a112447b800f038e07341ba8df7088e0ac452c4449872206042a6854b0892113434d837519aa015415881531b092b3e447835a90f316642ff86031ca238240ed953702a6366a2b6c109068a06040dc87c90bae15b471b80151b7637c4aef81c70b3638cc7128e31159e055416f8ffd1c461a6c43c8e2b1ae6181c0ed8e3f107a2eb447b4acf9c8611d42398acf1c5538c62b68e371be238942cd810910f238ac1c88d732a7d38967128e43054a389a712c1b90f92055471282df052a5202716c54d0a964d442318579003608026c1c519176d35ce0208df096f700041ae456d90f238ac2b68e31021215342a588511b76100c71c84772bbe38cc24484e31a792b3e2048e3890f321441ff8dba90a3175c00a45738ae611622b6c5d707da00546dd444f84960c5a1c5d5ad06c22112084c10901db15342a780ec82134cc42eb801525b2113c6c180390b36071c0c0834910a22dec34981091c5a0e2c47b883d1ae50e2e2ff8e510ada3b6a084c85116f60d2408485d7002a4b642278d830a9a153c1c58acf1d5a211444b88789d5b113c6c180390b3635cea0e81da90f324f42058878959f21445bd86930692175c00a92d9089e360c01c859b038e060471f8bad11ee20f45678b44975b17fc3018e511c6121461a485d7002a4b6442883ff10f1214608485d7089e360c01c859b127a181c44c884703b62d14567885126392b3e71f822f263921e62a6854f175904262eb801525b215342a795df10f204241c58d731d7211c42018ee68213175caef88791c5a3ab45bd846f08ea2b3c71583a502113ab62eb95df10f2005496c80491d5a38ac23884031c713ab671685b30812080471c83a508d62b3a72ed5570709113e2b88e9d0ae2381422792d901fe010c2cd8e2d00ba175c043838d07763ae430380411dde08bc724d2df06b5214614c829f1cba3ab497f4571875e3b3a2b6c60f0c0639247818eee889f175c2b642e7808655ba0c0c5b70b7616e4173844f1b0621440c0930b0ae23972985c5b70b7616e42278d8310a251b442893f6889f16ec2dc94a71c5a113c72e82e703020a6498554a78b7616e42278e5d05ce15342a7838b030215c614c8e9c889f113c258806d037215c40ac469985a20a2c01195a88ae316e42dd85610bae181c0c086990072529c5bd8ffd05a238b42b8884524ce08bc98545718b6e204c2b854a7830216ec2dc82e7283b0a9498e4e5d8a9a153c72e444f8b7216ec56781550b7216ec17381b90a9a1f242a792ff089e2dec0c08295283a0e2c16f94819ffa388aa36d2ff283b0b9c2dc8181053e3a72227c2e705460602173c5b90b760b9c2278155159d4fee2a6854f074a0e0a9fbce2d00ba56a2227c44f0b7616e46b9c5d7002a0ffc96c444f9ae6113c2b093090301113e2dc85bb27ee2decaed844f10f211b46b953f78b7216ec2379331abbe21e2227c5b90b76175caed887908d60054227840925b10b9e2dc85bb0bae) (q (ReplayFast.packedGroup 6 0x45c2315681ab3e178caee567f8bc619dab3ec7c70b96583cb2456478dc6591ab3dc5a71c910b2e37282caacf356749dad3b50ce5415e1c99056acef1f6c9e0553b844654eab10d37b2c424d2ab3ad62d249d4c2623d9308ace70d341a583c8abe30824a5c47898ea60584af88788a5db527c9769406a9c31f1ca7046d38b5e1b4aac8c5cb2b2151ee18e890f28f652ba084c7d909764fbc0845671836206dc05381348f971f2c30e821d2c9a02740de566f9b860684182566d8d6a130428d948c90ff21fc735566ba5ce530ab34c05703d121d6430887492970cac4a5525fa4be4962b33c4030bfd59963258822acc7245c3c24de78fb21b8c25d8de6a8e71354a395661823a119ab2fc52d0f2d55de02b9576acbb0e0403554e18842538259bc6e3166d596e18f8b8eacb346848d78391232d518628f9460ac9b0284b2656578b0a162c33456558dae1e5ab29c6a30515036e06d806a9fbb482c7ee839324415946b28839b07423eb2b28d1c9073a3ee2b27d1e1238a0e7c7da564d8c3a0872b25c5130a3a341ab24c5cb0705488e91185cb0791591e3728ce6ac8b484c92e839124513f8e2f18fe3244e0e4c9085643812e02540de564180960312b1fc0170032039ab1ec063070d48363718369241a125ab1dc61d043158e663184b918ad58de05081bcac6b4ed4ace563389aa5242ad6c7bd0f8e1344a70855f0b9656b2b18c121006554fe0e0953eac5f0e7c7ad562d8e1e494aa40c541290222424a5c7510a32058c4a5526ba77e1c72140c28124d558ae50c8a170b2158a62e185f6ac4f00941c3560382225412ad6d5ad2c0558261769608ac4b16042c38668929706244a59332a8b30a04a2c562385ba0b6c0a092c0ac4305d410c561f91060c12af9c5212be558760b0831d0311586e309864cac33073c0e982daac2f1f0c3de8798ac2b53943a9832512821e1ab09c8d912151996735832502c2526a330c6650cc158463e886b50e35583e25584a702860e1ab06c1d306a21ab42c84a29944e28a42c8560b82720bcc0ac560984fa4e2ab03c75d02ce13bab02d605195212e46505605898a12f464f47a5a1aa0e4c86547218bc62f7a38ec7210f4a1c72b01c383070e008c6888193025158060b78466abff1ad43c355fd8a621422a33c6bd08fd066e372941d04d6519c49a819b10e2370aafdc6bb0d6e3142adec4ad2b7a129aafcc09d04314d169a2850aabef347c68686bb198d22d606b8133116957d63a881632be71e1caf8c94b031157be35e8c0cabd31adc35a8c02a8c35184a7148b586d21bac45a53dd8a6a4f72af0c7d90ab5574e014802301cd0b860a282e0aa7f0caca9f478ba8c21e2aae8c7d90d6e4e12ae5c13309294e1628f949f06564e129bfd37f0ab157161788740ab871f6463346718bc619c27cacf73053a3e52ae0c7d50a36155a45ac8b5083556fe35b91eeab7b04fc23355bb83620b8203bc0770fe70dac3f955ad802e0e1a9e2c1c106424f12ad4c5090a0605cc9a2559f8fb6156aacec7db0aa548360d3841a9f8748347e150c1873e0e64860559b80820d7aac9c7cb0f8e0b8418481bcab230de4334558da5924cb2abfc7830efe46e23bac77511f955de2e08376aadf05e40b88466aadb00e4747839900aa1fc2ab5c14505bd55962678746aac755fc41e522b9fce48541c9922a9c93010472454a7a94e20f2aafc5c12b7d54ee01e953b28fb541c933473d82c651f4a4e41998e7a17ea0c7d27907ad06360c68199031d555e1e28442aa8b05849c0553f8a3e527c972818e90571f54415553d80ca07daa9bc2fb0bf554ce3ec9466a5fb01a49604fcda5fa01f27e1cfdf1f9a3f0aa95cfd51fd20e447e5449f80ce127c1c4552188ce12baa70c4d12921536e5ea94db17a519c63eb8670a9b70da45ec54d38dca1c6aa63c1110515529e96488daa3f30e641cf91f8a9271c3c92c54818eba4d0a638cc71193a1adc64d546d80520312a33c4c51bcf379c2ad541d8dca1c7a9fbc3b500be56f29f7d36b0ab519c637286710e3e4efe49b891ca77723bc48f8670a74f1af435d8caca6df017c1c35351ab820d6a998c02104311fee0e687faa64b1684ab1531d8d3656424aac59f12a914a623885288893143c2244d71811a35c2984c59926114c2e01f959e9baf1f446eb52ff8cae551296cc323277d254e25d895290570c7c4154e3788f638da448c1c1112121ee0e1887a8adb169c2b642e98a260ba291bc03d2ad5356601f835e9a8b35646a24f038b3e1e7a77bc513298d3b6e19693ee9d5b145c9dd48578a82215a737c5a71cdd3a4e1158e389d1f00e45a24e8b8082566a740c4d129c139ae19294d29ca30d0c992493d868624f246dc1cb11b5043611a810c9c871f8c9d14e3f8b3239aa71cc08d0c0a080a71bc5a3073a0d72719c035025138c602081da9c4b1bfca494e238b561ccc1e393749c13170c2e287cc855f1a8c15786d69bb7147c9d34dd7898257126e1c6e5059936ee2ac94970835366e91b924f09c649126b9c5830af617ca69ec5cb070d34463e3854d028612b466ac0630379311e2dd81e6975b1a9c1464a59839e0d342e992d49123144c2ab410989760422294c4e31e4e14a446f88c0854f09ac15346618cc2164243dc0cd29524e82428c6310fa619d2389c0cf0caa106a2ffc7ed0abd15ce35186d08adb) (ReplayFast.packedGroup 6 0x1e2e3ea878aa437489423a921a88b71a4c22d541f8b4e0e7472448718b363a3ca0f95a490db558c93342a785ca09ac3a986b710e221b4153487190e221f4b37576b8a3e0704a4648d98a2a24fa465c8d911954f3e0e093ceaed3171c1c157678d424c9aba9c1772ea55d96ba586170a115d8e966836eaec311c478a575f8bc61c5abadc17927da1194bad575d82f25d6e3b78314aeb30bec19f551b8b8e546a97cc6f309a64be2babc57d0b1e1b42baac5ab0da1185e1a785af0c2d5d4e0b98032aea31f7417c8742ae9f06dc25753ed82f24fb2ba6c5430a82351aba5c7670ed616429d6c5a327595d264239574ae8f171437b8590ae8b151c2a08d24ae6b151c2a19734876753e42c083b2ae8711f479046178c2e1642ba0c6092a3d547601f972725960d6a33ec67d0f990ece1d9951cae7f151c2a180930c1e0f62319c6032e524aec3195725ae525c94b97573da9f23c62b9dc6db1d2d5ce61179296ae6f4af435e92e8ae6b227c96688ab111e0f4c001835aae4f151c2a19726ae6711f4b97c5430a825cba9d6c47506ba4eb4b98c5430a8a1a4c22a572d8a86151423a86932e5a2482b97c77d0a455cb69d68454ae57235445057298a8e150c30183d0aa3f151c2a2951eae4f023c1e95725a59e2372b91c1130065059602a837081234b24048820502ca1fba13bc69b04ed5c8627c846708c61bdca48407f80fe0562b8fc60307ad178602985e0a8ab195428e95cca4cb1c0c35a86d524ad117e26b845ea273567ca2a84968bdf01a4b9045eb8bde17ac2c851338de61d02860d26503f13dfe899913907323dfa829d04920a60e4482f47a5ae3e43043d257218ba60e1ab8fcf731ed60e447b6571d8df612b2afbc57f0aee17e2a4dc6a70511342eafb95ef197a1adc685540782c2526ca0355ef8d6a57ba352c6a90d4a1f32b8dc6f70f9a1aa4257571988e64312870c47521c15c5e2e481f6a8f709aca3d52858fa21d4ca0392850f0d5c5634f869d0f995c4e0df832d015e062a3c2c7510a2a1e129ffc1bf27fd522ea4585529d133a240de46ef8de21bbc2c857118fd20bdc19f42cd85e64cfa136c26d05995c3e3ed94ceae1b0ebcb71570b8fae533c47688ef126e247c38b87b10ced5c2625180670711117e37984ac80fb117c285407b80fa000403d57078b5a0802adec5750af2583cade846700460e1ab70d6e1185d5c162e787ccacab15dc2c39654adff57ecb7f57038b62080226dc7e709b6157a926c47108fa4932b80c123023e4e440de816b280559563b09654adff303462786bd18d55bf62f18c0aadf7073c12b56f98a725bc42ff56f7a66a095a935c5e324d659fab7ac57504015bce32b967eadcb178c95954df8bc6195cb7294de90b7195c124885b2cfd48fe91f925d09c64932b78c15510995bbe32b867510b60922b3fc7d72cfd5bb628a84472495483632a87d70bc619dc48e8923119a4832b47c5e32d1d483645c920cab0316bcac0864cadd716042f956278b0a589a50cc4b515b5285e50b8a1900655ba62ba857f0c995a3eb478676adcf422411490baadcb4efc33b56e380be021ab70cc4f0bc63132b6fc1bf065a02bc39e56dd8c2a1932b40c7d72d015b6e3b18b1aadb3003c06a56b38b8e0ed42fb55cd8fb65732b53d25707324892b4ec34d2d395a8e62d8c650a322db25b5c51d16d55a3e9df8716a617167c98549538a1e254a9aac20d26a959ce2d396b2ac13189cb4754598ede51629f8c65d27e138de01d8e368ffb00e43fe55758b4248daab5c6f92c110a063b48280a7bb1d8c9ee542f8dfe55aa97ec5d325f90db61a2836ca4f708a4aba52238a7650ba367d67324f519eeb3992228b871f0c3de85c30cf61e6436796a6900b2014b504d3d884234f233dc67b2d455a762e58590a7f34fe49745685846241e283ec7d90aad40567f79684a027404c118822b20f9404e80a82251fed3fbe7f79012a29b43cc8a690689fdf08cc114822f1fdd404eb4e8ff5044a404ab4ec2312d3919a62e18668adaf42ec820822322590d962d88364adab148cb69c8df1125553e2d380412a9d41be7f6822720dd5b0eb618221045a4052b68c51d0a2e316a225c7db08965672b67c5cd03e54ede3ed93b70ce95b36116901ead97166c1cc80550fe15b2685590310446448ab4ec22b046641eab28d69d045608c47b1564faca2593a7accf5907223d7ab63c39f072648b2b62c84703b954b6049952c96ef0bfc5bb56c3a0fa089c7fb5009845a088480456c1a07a42dc11191289ea308847a84fdb88fa11c47ed4b6b8a1e2daab5fc47d0ad95af61138f62a89738642d3804128955aee2d190f4ad7338649fc8e6ead6f11d498256b58b364982b59c59f0b3243cab58c59b0b42169c90a56af8b9a094c96056ad80764c12b55c6950d895aa644792cf07ad5a9e36685f8ad4b12f42618ac6ad47170c2d485f6ac73511c26f55798fb655e2402c8052c715a8661c9379185d5a7e61c8c2f098230d2b4ecf51044a3d3a8a6c22322993e1e7b08f871ee95a6e02987f0ad3316842ca90e68fe300e43f881daad2f04d40ac4fcd91ce00ec7e656958442478ab49c23127ad59863569660aa1f0234111950ead2316840ed568f8b3e4c0ab46c6cf0b695a2e3e187bd0f39525ea4b9426ad13135496e5687a08208c485d5685a08644bc11190bcad07))))) (q (q (q (ReplayFast.packedGroup 6 0x59dabe7d7cf268e163401880270b060cfc3dd87b90fd25f4412581f729724e2c092828cafa31eec99f81250b1a15ec36880310516453c4e457cf84be13ac17d834b069a3b9cb7c815502a25ed61e48442a07300b400f903904b2031281dc9912986267a81cc25f20725ed42bd858904b2193281cd7b50c965f3c4c38e43069e0d444f789c913720c9c057903f2076138c81c4f519eaa3d447a757cf869e0d44adb57cd8caa59dabe5c0cf0caa520abe4d7c90a42147c56957c9933a146c4d457c791de4a34a2657c58d7a57cabe1d1db23ce11c48e457c18062007c094452f8a5e5ee2b40c4c52d015efe1a683510276135425457bd864a538a7eec34f06a21d8c29885029d8f14ccbdc44eb8cce0d341a780e5084d03be21d89e7004e0d2c00f834d071a03bc2758ec704ca1fac0438fdd2f77055419f514986960d447e7d243241611d49294ec786a212fc26184b515e25e4457049af874e47a4895822521710e9e4d783a721dd26be110822f22912596061840e89d75ee44b28ae90a2a2bcc32084810fbe13aa4b2d7b906960d3c28d850f15da1f7c320840f0f3a02a405f80c3085a1d944be8a25156e2a3c12f8a3d03fa4fd2275c58d0af65de49d186d681df10ec4f3834f06a226a4077851b0a1e26c4adb89a281df279c21d89a9097e0d2c1a68351085a266407792211fba0da44cf8147095103be4f389af087626a421f8965038612fc2aa88ef251a23a41a680ef02a63f3c1cf868d244d03be2168999019e26a40e1834b069a0d3c1a8839107260da4077899f0152530c20789910d060ce492484eb247526be21d89a913ce10fc4b281c3097e1554474834b069a0d3c1a8920b240a47d48ff8ec709d610b44cc44eb935215041c6834d069e0d441b48413133e530c26b8991135e58e43ec86e50f8223f428184eb13455ee60b794889f8b0d2c1a692111f8a0e648fa57b7869a0d3c3278655084e2acabdac34b069e103a9fad44d27ea2512bd8c34d069e033406797b08c1b039430657b394e2530c56357b19566183451c57af854a4252b57c2f10dea0b7416d81b902825abc3e656a38d521182b4fd69f2d46318c2618c4aad47131425f8c4e96d72dacb5157ad8f9a13f4bc357ab898a3342bd4c2ef26e55e9e177942eaf4b30841538c3aa79f14749e757a38a3e07049f057a181460f92309c6130c2a1f3296fc5a725bd5e7e2d786a10db15e76151829f23c95e6e324863f0b215ac660484c1180559ce3ee8746aa8315dcaa046cbad6259cc866859521951b1e36386cb0b214b7e02092df06b95e66873870f21d5524ea499254aa931fa4aa44c57898212cc62b57978fc6569abcac219042a5e4e3108314a7334e6436253518b3216ec9a850a9a1521c34856558985fe56241024f498b4e3d22bc8c13b0de6135c255578f8382144c2ac578da5ee39baaf0c1c32bc10b8637f82e098e70e7c6398e3eaf1713d4b305555aaaa56aa0cdc5e303355e2620e85eeaf0f1a9423357858b0215e42f957838d1a17eabc0c41d070d5dfe2d986d8adff0a44b7f42cd8dea0b32bbed2bb2e3d4ade1148639256e4c82bbdc161064a062a39ec5190e795de63f49758acd759ac5b254f38fc653cabbbc5770b0e1b62bbac0c3032d1c2e047870aaee711f46ac54298a9a50a2bb8c6a7051d5dbe8a78c0caedb094496055b98b4a56e2b91c471033b169c6ac40f7808a5c8a078c0f1033a03da0cdc4c50fb6066ababc79926f608dcb10575183620c52b7dc557090a231e46388eaa763033c9d8871289e31564a2884f0ad771d94411566fadd24c7ab1bc5750b021b62998c1f303e215fc998562386524f52af4c7e9067d4ad69da93a0854f0c7c153453582de4f7429a92b507f2065aaeec215013a58daad1c7630f39558e175942eaa930bc437a8746a86b195ca18c7db2bba5c3a9e4c7db286a5c3a95fc57f0b0e0a34b11521babd2303a13bc10b04ed44ee2cd81d6a03f4014110901ea0275d5c15a4f3f84663fca79cc5a70b36466a791c5992d753c4e2bf85770be93bfe90d91f29dcf160c2bd85f49d9f16142be85f49d970744b7d4eab9c4a4bf4a174e4f8dea0b72724d01322764334111904e83cf568c0f34e15883a4fda6f1c5a12ac255d22f3c5bb0bcd369e39993c8916b197445a44178d9a5d421e3d4312a110efe70a83c71d960ffc1df43c7878e39246d343c78b4e010475583c701aa499c422889706b60e341c88ecf1dcd0f1e1df85490a9e03fc1e2976c877f0f1c76583bf07ce3bfa1dfc3c71d960efc2d083fd1e710efe6f184171b4e0f1c765803d1d56499c422884110364bbc04785490a9e00541df80b301d20ff422195491e710f1e20b8da71bc600f475585a724ce211444b835f0a921f242a78e4f1e7e576c789846d002a3c8c9fb83c70e6658e2727c4752ac5105e6f1803d1d56071c2a6854b082e4afc79f85a52ede3bfcaf38e4f011a499c41e8845112e0f9c76583432cde0d743f78475020a118c789576fa57e3cfc2d28de3011e00f475585490a9e499c72488451d96206c00a80b301d25dba20bc54d0a9e014c02a8416a57f392495f8ecaaedf1a341dc8442a57f16cc6f18015009a4afa724ceab0b4e59bc724576d8d1a110ab37c38d0a9a153c1cf839301aa5da47735563abbe3c4a755ceab045a08bc6f184051e7148962d486850c99) (ReplayFast.packedGroup 6 0x2a4a793c6550cae2aec2758a3e8a7328dc2148a34896b3c9c92284b5133e5de45638ae3098214e45704adba3ba11b48e644b5a48a12d4bbc8adb096612dc5784adbaef249cc56d4a5f824a297a939c4bb15a512d629c899d096a10d44cb5245a48a49cc25b84bd2b322a8ab52c2ef2501566621a924524e612ec9b8c4b715a549ce9228f2724e62b842608ac6a4e75a9421a8aa4a48b49cc92252ad89d628e2939c17d0062007c42692c724e54a7e177828aa4e75de417a8c0ca48b3c9c92292732ef22b6a939c4b32ef22bc2922d77915c546ae116944a9e4f12c46724ee78cae2af2718ca8b27da2b7a672c34d06a256825dac1b50f99295611890b6948f291ca618a56945301042d38a2894a303fca524a2b846240b2514d5991e4d28762d38e3084f3042c17f8279253e4c8250bc16d06212776be3970e9373473c1c891e092d70d2c1a683511dfe0e44922847524ad25762a2854308b9160e04389dc891b169c5da423982a22772049c093071a277408189dd004e007c0434093812608e41a5848d238a39bc44c88470b065f041a891d7069647142c6857b0db214ec8ef847113cd160e1a591c51c3227748f282a302a2461a248c4350a79123624682392f81123604989dd06960d3c248848d23fa39bc44c88471c320a7c0a891a4892327741a58351240639bc44c88471c320a7c0a891aa891b024c11c848d092229442998a5514b6111cbdf8a5689230a7c15289dd0b1a15ec29d86d902a246ca246c34b069e5ee424684e3144a2a9c061840f086a192c5748aed0a36279a246c9dd0696482c7378899108e386414f81512359024e01685890126421422d823901264214246835121be0d3c86d834b218e00c400f84911ffe023c6728817103a4b3c44c835b0ac6559c50b90e48923024c11a9084891b0d2c863803f1ffe08d4016858908b70bdc10c436d8cd610442214093869e436c11c858d0062024c42c932105fa0a3484a82ff216d024e1a790db0c1e024c1a890df0696431c0188897255a0f5c27190e5142e0d6c01f95051ffd08e64dc836d1ffe0d3c86d896b09220d2c1a8848d000a100c8728ee726b2116c46083cf115643a4a8c8239210912364dc836d1ffe25ac248834b06a2100c87293591dce0d3c86d8359111e4b3c45e845b2a320044842971f047243a222dc35121be0d3c86d8ee71e4e116c84a82b121d50db61a789b921b6023c248803f143a0d6444c881d016602d40df836d21ca1c2c85b436d807e0d3c86d8359112a24ac447808f069a43441a890df052227742c1850d12ba43ac2d186930d8a1b0c381836d212a0ab485290b72f321dfc1e2938321d10db634986c5117a4b3c43381cd0216563c13c94f706da1234a96940692bb22f41a690d106a2437c158895d15464254214958f29ee0db45594a1d869e26e486d808f092200fc1a690d106a2437c148834106964d6423a90e521d60ac484a81cd0216285c1ad888f10ce1fbc13b8057056e41d417b9272942f167c20090e89373124414896b892d71244148834d12d65ae4868496b805a00c4013801f142e124414889dd00da16342bd85890b060d3cb5c90db020610dc21a842912d628ac5148a1d03865c3c20a9370892312444dc51f3878a17da4b4c10313b912461a590c7038e0d44901834d23e63b0c4ee80270682007c12c826304c2021cbdf977905ea390c4268af713ee27044fd8a0b12d227ac50195e10cae1ba424888e929ca2752773c34f06a2436c27190de93bb3b9c2bd834b0b060d344ee84f31f850b6e13d82db05b21f04ba849dd9dce2772beec59f11cd5d5e2d39266ae9f4bdc1ae4ee7869a0d2c1e4868d2ef23b9ab34c5c12cd15aa6049860f2d5152a63e0879894fb29f4a618ae4a8a30ce419d8a309487154417b8027005a290c07385f982fa3f743f1838d05ee163401880270af600b42c4834b0b06007c1a68351010e17e47e1963909be390c3e094c3254e0a2c36b975702f5290e17b826528a2290452186552d0151464fd94510bc6280aa28c65d2b994f56ba78426a0730334756c1c301e5299e0e194a90ab1298e09d97dc9353147c0e087d509663ab4a28855685ef097417b498b86960d3c05f853b081d0bde275903912d20bdc4c5825f130e26a453193d5124609645318a530caa283c428853b14cd4f5628688f1274214e452f49a984b226e429d853912d227ec2868a0b06524f544fb498b84be390c4b4850d024a13ac4cc89b1135a0bd432a89a904b2262a4d4c851124623c49d0884d13515f8e1778a76afc3070c9db57d985de4d1a17bd03905ee0964bec57df869a0d442a085450a8e2aec55a84d12b415f761a6835109a212a2becc9b904be5f62bedc34f06a22a049f68aa6afb325a405781bf0a1a13ac1a783512fb22af457c80cf01e6208497197132ef6058c54b93ed15d55f664b484eb13c65f2c50553c585ea213217bd03912d2143429b825904be4d1c4dc81bf09d60d3c1a880af2fb22af4577944d10424a3497188ef278a156454b8af727da0bdc5758a63064e0ba2becc0af09d6278c4fb944d251e4e82bebca7729862b82beac6270ce95f4e31894e292df25bca61897aaf9f1f642a984c5097625d4bdf897aa07340e44b4522786960d341a8922723ee11c490e5039af9e40e257bd7d315e21f6c57b57d38fae1f6457757d18386)) (q (ReplayFast.packedGroup 6 0x24042098f27157610b457748318316280c35a834d06a2530c15b87d10ea606a456f816710620c8c3c3894105ee21f4a0089ea9063062c3a98a03144220c4b3681c304c225ea418c31f0fe7049452b41a9a70e062c501895303520c7c0928a5a8353254c37186b50fa21d4cb368787038625044be82f729ca10bc51e865d156d062e0c5823900ee3b1c4d8418b847201dc4d8818b2df22bca0c5c23915da150c03b89b10352280c53e8add066e1f6428787f311d223f417b818b14891fce3ec914883530d3c1a8874b0eba56c45764077847201dc505418b8cba195c55f842d15f101de0be833714060d341a783510ea61f4403b850d2f921464290843d08762b3429c897915ae5224281842b036206cc3e08ab32f625edc257854712022b1c21a88b927862a8a03bc077140612d40d48ab3031607040df8ad312f2298c2208265158e2a8c9068ad6831706a4bef8077156614e450187d103161d6e17b8a3886831d4c19b875a83170c943a98161066e12d41a5834f0cba24cc480890b106222144788917031650242ab97bd0152024c56986270aba103a0d4c0770a72280c3e8875302c20cdc275842f085a28e44bc8ad7037e033432b834103521d6e499883126e10d0625a889d08562b4a03bc58d0af608e436881610ea6280c3e883250d6a4a143c3894110fa39ac4a4882f128e232425a817d0062007c09495f3090a11fc0c68291037e042c25a807702a6024c11190ea80ef00fc04681cb06820d34a878f7721b20e4c02a807684733f7411c44f18fe601e211cc337140608e427885430eba1d6c21d8435127e14e4551889115ad24fe11c84f10eb6280c4af84350876145c53189610eba150c19b8aad154a1f5c32a86e32c2624fa4b0c23909e2257c21a85370876145c6b9858d0af63f1472186d692bf1d6c11c8a030a6e10ec21a8d7312be5be44ce89ad132e267c2f18369244d257e531823892a30d2c1a7864b12c922463eb86550bc64b4a3adc2390eb610acb7c89988eb713c411c8a03096a0d2c1a6834f06a21d6c55985170a6e10ec21a8abd1ae62a7c2f18fe302a6366a3adc42b047114e6501834d06a214e2278ca0309e22bac56682390a6e10d42158d73154e2adc2f1922706d2298c56f44f1887608e611c89ee889340248374239889227dc11c89e689df070425a8a42847319042778437096a0d341a894f3268e1f04b1c823889df143c50187d9085a1d742a18337096a13c481d899905ee263432e84ee89e30bdc28781c1096a280c44888eb25c658744a9842d145e280c3ec8337096a13c4537865d2902390c52344f1896a1f6419b86e5290219747218a52889311244fd444d866e12d4277444995ee1dcc19b8a03096a0d042248acd12c22ba45578541089a2adc275842f147a25f432b81c32e1e4f24a1a88e92cee17642ef88fd0eae1d6c400444d8a822abc19b84b50caa113497588fd0e9613c44d181c10a3a4da447592e32c3a390c52d44f18caa14ec17b8a3d2cca035c9e98a24889b195425a88e912324da4b8789a312fa5f544c5444995ee0cdc50185430eba1124acc8f2711fa2464278844d2fc64d1a226c54315ee3c9c50195991202233c47e891915a612d43708ae11e4e254421c844c92a35efc22146e1888e572a278cf2708521136b3f8aaa88932bdc224844d085e13c432a865705ee28da278c4f113cd14e637186e52f6513c657b875d0a860cdc50184b512a6143c2a988e911fa1b944e744ef91fa23a42a9444d8eba150c19b8a0312f2254c287896f0dca113447e88e92f9d113632a865712ee13ac4b6444982ce1d742a18337140612d40e1970f11d21134371844909dd113625a970f11d2150c501834d06a2113456394c314e21b94277c8fd0caa195c9568ab2889b12d4b8788e911ae070c2a187730a1e13c4277844d0a72257c37086e511fa195432b8ab509d628ea370c4b52e1e23bc48f88e90682416c47e86752bca1b8430185df10024f2417b89ea8a7312d4b8788f511d2070c1a683510a72416c47e86dd095e04ac41a80cd019e254282dc6550cae254653784eb13d514e625a970f11d21b9447e86550cae0bdc37281c30a72178c4a886bb145f390c5174a418caa19745204aaf869a0d4437186e5155d412e825905b08ea419aa08d2932b49452625a85529f8b12d41a583512292054c98b8fc5073e0e4c91353d5869a0d3c1a887c10f864f5251ac4b52bc223bc94681c306960d3c17b8a3528224f2405497d715594a7e2c680310b12588494f9346afcb195cae648918fb22242a6fc7d729bd5f5e320840e94fb0d341a886e314f94f260e193c894f30bbc9c7933e94db29b42f18a78af8f0d3c1a888fd29ca1d448ee4a47869a0d4437186e5148d5d463728a72acc71fac19f5599869a0d4437186e52fad4e1e2a2854315bd4dc6192938694df0d341a88a6f29862ad24b7c34d06a225ba53ec6e514f927ae1a683511462530c51d49cf869a0d444f594c3139d40ee1a683510dc61b9481d4ce586262bc63dc833e955f2b7ca618a749433598c47544b589623394bbc84b5143210d45578af109692b8e3b2879a955f12d425989e6896b12d42588aaf0bfe2b82557d77915c5286650c8aaf096e2a8a50cc4bd143109e634d827895c72b1c2608ae295e34dc4578527386760bdc51f524583f608f28eecae927da) (q (ReplayFast.packedGroup 6 0x4ec25787c10f7600c4a15834d06a204ec25787c70f760b6c1a7844309d64f5421381b30696125616d8077140612d45498a81152e25c446c8a3286970b6c22184eb006200b42c493390f3a192c10c42dbadf2062e0188e432f8100c603b8a03069a0d3c1a889e7092a0b6c0188a9b15e64fb4576818b15ca111c21d843515f235cc55885e306d248720c5c03105b6298c579403193ce01dc370818b0a4214bc01886e10316279c29096f91345062e01886e113ce280c35a858d0af61b441a58a63119d00c650184950a8e1f443a884b50b1a15ec36889e70d6a1b8428a889d00621e144a0834b0316104c47e86e50eb6494c465843510611d6e50184b50b1a15ec36889e70d6a1b8428a80310802497a370c03113ce280c35a87d105b612542a3858d0af61b4403b834d069e0d4454992732b324fb457485150f0a222c4a097c708261d6c200924080630b6c4f38077069e0d44018851523ba00c44f385150ef2148450186b50fa212542a3858d0af61b4403b84b5087610d46b997db0a5e2abc57586550bc63d1447f452f869e0d449f6852f132900c637080309063280c1a78351087615746b98a6d247d00c625a858d0af61b444f38a030d6a20c444e818b092a0d2c20987d10a8e298c46787510f0e00c44a088fd0dc65d42467c49500ee233c1b484352fb5233e1a783511c6100c641884b50b1a15ec36889e714061ad444e818b092a0d2c20987d10a8e1e1c4a088fd05de00c244ecf2d0aba3cea018ca6300ee280c018801f0dba1b8c9c58a8b04f65be4094434b896a0d2c1a683511dfe1574914483185b627da370c9e714061ad416d858d0af61b443bd889d119620c453b82db06a20d3c03b8a9327da2ba4501959924e61f4424a854713ce12d41a682f7147e1974be38901126a233cb0886e105c62b8419f97bf0f7658e2418c58d0af61b444f38a030d6a227453189e714061ad441848cb93ce280c35a834d06a2530c465883189b215744f3858d0af61b4403b834b069a0d4421d924b1ae6591441848cb869a0d44a6189e714061ad416d8495082216342bd86d100ee009c016834f15262b8426f93ed02722ba4b7684470a7a3c7ca5d843905ee039a16dc2f705b5222e9148401245d0b6e44588cb096a280c4f38a0b0a36154c476893705b6584452382eb128d0b6e44588cb00ee0b8c9c789d505b627224a3c34d06a2530c03b8a030dba1b8c5238a8b127f09ec9c548f98e9e1d3447c488b80ee275425a8a0313ce282c28d855311e21f6424a8547069e0d449f6888b06721b9417b893f12021d444f7493f8cba2702445c351069e4fb453a82f70b1a15ec368888b14061f6450589e7096a146c2a988eb122e1e143a88787113a23c42a884950a8e0d341a894511462197448086dd0dc658e4bdf8a72919712d450189e71416146c2a988e925d623b449b888b092a01dc2c68031069e0d4414882f711960a2c49f8a3114d64fb453a940b1322517c50b493f8dca0b94b0848cb85ee0bbc19f87bb14f1222e50189e70d6a282a24ac9e71406222c24a86b5157e24fc5794495911601dc501834f06a2278c24a8a9324e65664579842d08524fb43e88aef15562ba479385e30a861d44969449593c6222c4f3858d0af61b4403b8a03096a0d2c3ec893f0a36232c2a988ed11d624dc48b8785085a10a424a8d732fb625ac907493f89d6280c25a8a45085e10b4214897f15f22ac446cc5e32869232e50187d913c613ac4f38077096a0d3c1a8851b0aa623b44778937123e232c21684292fb623649f68aaf2ebe2baa46cc07714062a5cb728a32919712d450189e70a36154c475891711da24dc3ec89e3111616342bd86d10ea21e1c44e8429092a279a44ec4b5012608bc8754495940612d41a683512c721b743dd88d88343111c24a81a12755222e445838d13ce16342bd86d100ee280c25a834f06a210ec2158abd1ae62afc54285e30d6a4fb492b8ab70aba48fa445c43508562a7a418caa5088e5f6a3adc34b069e0d448ff923108ea48f22a9c7d90aa5062e25a834f031648f2226c58d00621134a594539843250e2226c125051508e68e3847523b106a63e0879a8317157491c407780ee5be40c5807780ee261a0c5c18b03525ee411c8ad315d2145444542398352279cbdc8a0303161f443a9858d0af608e436882fd096a00c401685890d6a146c41882f7051e08748be914b05fe522a0d4c50d1406062c3e88753066e12d40d4853915a615043ad41a98a1a14cc0d48a0303160d341a8888b089a1b74a23444d8a1a22742a087d10ea6113244ec2f70a1a1f4425a834d069e0d44327889d1196109c0db8553095e23b43dd893711b35844171833e919729047738a36913b14343a9889d11960c7c1918263141d232e35a87d1096a522a448c891129122763f593a29117062c501883114ee0a9c52f41a99062062c50184b5111606a4570959915d229dc3f9c6e1119623620d4c18b140620c444581a914e60a9c3f9488ba70e280c0c587d10ea60cdc25a888a9063280c0c587d10ea60cdc25a834d06a2530c9c38831111714e4569875b91162acc44889010cba1d6a448c8f10aa5222e25a84eb085e10b451c897915ae5c3c32b934290630d341a894c3270e280c0c587d10ea616342bd82390da20cdc1a786b510622b84acc8ae911b2111c4459233243e) (ReplayFast.packedGroup 6 0x297233dc67b0e7b074c0e8826526f6274a33dc9830cf61a5e3f989cc8cf7074419081d30cf516fe0e896cd2115123e10f8265004a08fc0e88321202a19041334307860a16fc183441b8c1e4ada18cc03f2a110c4e34d950b2639099620d8261136a20c42be858b08360994130864d0626281c318848f11390c4e34b88310afa162c20d826504c2193450381d303a20c4c3a58a170632009432b87d30c62123c012833b03a6073c757910b22c20b1c4f6898311fa14644a0949c8d2f1a5c39e89cc8d2f20c42be858b08360994130864d0fe629ec50886970c62227601281d1225e07f44e94831883609944fc473d83a6073c0e8831306221f04add45bd82c25f1220dc5bd04c6087c20d89f3004a07444b389f9140e070c32b873d13a622744c188d910f620c49db48d98a1a14444f688cf82de5dd244ec75303a20c9428f81611bb64f44418c6271a951cf64ad802503a607140e88a170dd2527c4c145bd936a16f439e47f383a6073cbd4473d883627cc0e981cf12ce281c0e187d50e7a274c3f997a913991cf64b381d30056074400e8319142e27b406289831fde02bc39e47f3804a074c0e881fd0cf7446413597790cf51a5e53d832314d116f62478a068837281c2de889d083516f63f982630b79106e3f9826313f21f4c4b386970fda07444188983083608f4313802513f2195c21a83fd085619d44ec89df12460d4445c93f0883706fc0128657019a02a4079881f116610d41ff842b13b2277c1a8841a906327e43e9883113a61d4c06188ce8b7f07fc2df48cf906200944fc86570a920cec11f858f0b160744a2d823d13da1dc431385430856595c2fe86dd0f991fce012823f0876099a247c1d303a226d41968323091d1a5ebbc86970cf719ec4e2469783a6074418f832b091f274c50b8982804b23644f989bd04ba5de40128951136a26f43f9825f091e277c4b389f90caa070cb8787db278223bc313928d128e257a012c9bd12a2233c33d8697004a1bb60aa93468cf7074c33d448f83a612c424780252ef219ee17a8e43202500964de87f311b2097c4a88443119e163c2be86970fc61bb429d833f0a6a5d6476780250dae1202012c9bd0b1e00bc012840507fa49c476581510f8e19ec23393268ddb1bb44b08a13064e264a4b0c31b063a2622376ca0d14920c844c746978d2e2834524832314c91a5e34b831f0652284a34bca2d06362a6222fc13b08bd123e4de825f091e5de457a84c115a916f6bbc8ece891f259c3ed89bd0fe6236412f8443038612c42c289df019e19544a889b512c21f8c2478627080a10041fe94c927fe248c4c1882511724d1c97a871324e201b41b38ecb07921f0c95c879a891f26d432a80cf12b61f6c0e1854103a600ac0e281d1003a257c05480c507da03cca248a1729e64f7440f928d104a18bc31589d30e9627b443e88b312460cdc3db8167121e1c4c33b85bd091e200c34b870705921bb24b0c9b5140e523c4f2495f83a240524a8c2591379251e054944c858b0c0c16282c7262124d626095c091ff24d457388ff134d24d649a89a10a1e266a49ac5130a3a2b2a47fc51715a1236621e96f912ce10d44de8259087627643f989b5130606fc05789f913be1954067948301e6281c40f88250a6e22cc49185ff278659fc4f484cf13fd233e0e981d106220c4c0d987c31d95232e3eb93fe913b009400e8435010d1fce07286671d951bae37587f2911747ac85c829d22b920c60e981d1142d1e16325823c8ef31a342fa472589ae1c923b6c7d32fa50c660bc83188cc7198c12b475b85f60bd436a47258de6524413282fb25ba1b8602296e28bf30bac19f45eb8f760cfa13acb21163212ec58e41e983d215a413a45d589324f6a2c6c3150622188478345898e4a1cbc3e64583a6f22b3a2bdcd1b173a146468a45398b76166c2f4452f8f8e1ef439f44ef8de21752275d281062912d600f87690eda17aa24ac47b08de481222dc47908ee11ac904444d8a2e148428e8d628633074c0e8876f06310d461a88fad073247221a8c39307223ee21a7c5a306b90d3617d93468697070ca0a42f78732464216dcf9d07223e9a0c5c393073e468a077c4270885024e28e961c803f5de400f4077aca23e1a018c7c30f3500b61cf913c804f1f542ab401f803e10e40188fdd05b601dc501818b13ce00b45498a8f12e2024c28781c310ae23b401386bb024a292a016c18b006214ec4a8802d0b12116ca1c409380623f7400f8077150e2a3c22397bf1515009e46484b508fd007e00f8027006203bc325809304ba390c94f40ef8062024c16d834d06a203bcb1c87bb1c8600c43b2858d0af61b5c3cc40ef896a25a2049c42f00620b6c03b8a87152626545408a850a3a13ba013c01f05b600c403b8a03096a0d3c9ee842f2676262c21f8a8715262a3c5408a97150a189c57b850f2b3a178c32a93ba803f0b6c25a834d06a2007c013809309be530c01880770a7625442268a14804f0b6c0188a03004e2aac4ba853b1469009e10f817d006214ec07782db006200b42c4844309d614e424a401f930e0b6c25a8027003e0bdc26f858285ef0b6c018857b069a0d3c1a8813b095e1eec3e387c106960bdc200844309d6109c24a81b30f3252c418a42f7806210b416d8077096a009c016826305ee039c72185f9253e2a021a5c34d06a2)))) (q (q (ReplayFast.packedGroup 6 0x2664483899d0f8a1524194832309d6138c28a89a119e6579ca5c44eb8f8a1efc2a481b50a96336c67c82818bf20cfc14084ea920f266428681b52bbe065c06185491d46267c1f68405120e1e0c655822f1c19267e3df85490a96328c6b183290f02336c4cf8f1e934315240da850d032e030c64c87bf1d421e041948f0b19a2267e159833e933b15242a6854b1ab6358c2238d5093372d1c28d8b52933314340da81970f8a1efc562499789c611c46a349959aee38424c9cea71c220a9479849919df6138c787498f8d261a547608d411cb124fe17986f5059a1d1c2e493e324e9249e23386a10ebe1e6a448c6bd0a421e1a224c44921f2402c111907085d70bac2f5893e8d0f1f5444893288cfb1a1c33e46c58d2a16743bf86050d8a249c96488672b112636a0894fe9317169c02084752731257eb548e6e827f257c09f84a8931305e43b795c7062a188c4c3c84927d9260e05794aa92ff3fcc819829d204125f611590f692f71f6c33b4979819a258245dc73528a5209e0e180cd0fb6195c45d88b32846219441388e912324c4c12480f501e65c3ca73867700a600dc3028595074218e4a97891292ef561c95d951892eb4b8cb8949738b561b624b8ccbf198612cc65e496f80ce33522f8c5f10bda12524b6c5192dbd25ae0bc876f0a0e119418a4623814a188c10c4969851a453a4b3c1df269e1724b6c496581c600ca4b1c1c32cd916f63a985bc92c3070c9be495f894e389437b828a92b716142e485c700d600ca4a8c7630f31251eb3585ef285d23fe3e387bd0e8123ee14f81d691b34eccb3f48b58b9247ca441c5cb2e09201e403955e803f007cb8046c7803e1b1a418c01f2f3503de00f80f6901f007cbb247f3803e5d2a3f8c01f2e8d1e2600f97528f0b007ca2246ef803e1bba3b6c01f27e51cf600f96968d2f007cb384283803e0a0a33dc01f2c61198600f866081b3007c06c465b803e500a321c01f253116fe00f94628b23007c47d458f803e203a2c5c01f25a9043e00f810e8a53007c9444135803e04d2274c01f251500ce00f8032892b007c2c8448f8ad60fba1f9c3b10bed0d6635e851b0f0d0d2e01f835881af070406b40938382024a182c3230ed90c0e23c8494860311c451442e18fd25aba136c12d04d90b2625c88b4858f0104bab42c58ec657f2138c03d2b7109962d197728487169c791407f826e01fa03ec17300f9009600f823f004a4e42120c3250f1107fe0e0937e81af1f54a3040bd8a3257d2017d4e12b5900763ea938480130744012873d005e07f4004801d0d1a1a2489690150152040421d8437085a0ffcb139125224e0e444b98aa927ea2a72017c947003b07fc074873d001200940e981cf03a227e434b801d03fa43e488c907b03c209acbbc8ecf13fe44b42cd85e30fe2040c7be401d83fe09844da4009817a090c13881d303a209949bd8a130012090429d94dd02de288c3ae843d144e1f6c2a080bf24ee009432b833b0b1e00bc2be802b0b16161421784391436589c1f2962b01ae007431386750bfa248c36e88b92786548450f401d8012099429d857d003a0804207427184e20c6c01281fd048203a400481cf03a202fc7f784490b7e10bc21c83eb07fa589cb6182c5045a169c80b81031ea20e4cb4d42c58012099429d94dd02de05f43b9858f03a600bc0e890772102421c2948467210509c601282430cae090400481d303a209949bd833b039e02fc21e853b29ba3fbc2248a9102de10bc21c85410fb62a345418a7f0cea035c491891911724baca1393c3128a2a24110822705c23fc48008a6909d20b1c2fe424393f210fc12040bd8012090405e826503a21e12120c26503fe1f7c131873d136a0c6c9d189c483ff0094004823f04ca1f8c9118266838b1f6c1a54009930607144b3843d00110716015801d01d21cf40e280c5091e26d20e2c2650c9600241328263109a0b8c01281d1047a599c29b84350962120421586af0e6e277c4fc89d913fe1974935419b8fc2505a004c1d303a209949bd800903362a4441889a6833707140cd800903a60744132937b152a26ac18e82c4838b220c13081d1004a071411e80a903fe21ec4b341ff9106099428688d92cc9071612088828337098c44140098fe627340e981d104ca4dec4e98883043e19ec1328773004a074c0e281cf03fe066c87d907104e209ac12186570cb627e4321910b0b4218e4400891500125b12162ce4314c1090e0e981cf033643ec135867b06060c0401281ff110627cc4a885410676090c12488ff10c621840d782c90f6d090e44182650c96073c012867b01ae41c4441821f04ca1dcc0e8823d2216168431c890d122a4b3c423952d1c32441c1f991048483192c132419b8cf6009444189f312a2090c12082c503a642440128951043e099419d81d10fc60984131898313f2259c0b08305057e192c11e8e432eb20ffc4e289ff22b2066cb3d42c5804a0904121854106760c0416288ff84c623fa4a8c1c3038209844b148ff8fb21f6cbbc8af491b31d8c47f488391b226d2182c7db0a82200c0d788e91232220c9d08675060a1434313874b0f39236633d802503fa1cf233dc67b11b2251e13189b491b319ec1328025136a260c4f989f904c2195c3ed89672626218c97588f112324e84bc786750a1a27b4313889d8ec6208a418c31d1c86) (q (ReplayFast.packedGroup 6 0x153465e82f92d4106d614083bf072e0fec15740ed9bf2362c0dd81b90a9215340da88331d1226ac26f838d09ce39e44d68e950782022c06a96d901da1ff2273c281077e4e7c20484e6935b577c742838d011611d47a449ababbe3a1401c808b0e0626ac39983b1273e3a5473e8e790d260e4cb5b49ab8072022c14083bf01aa00540c08dc7284210241cf8e78932b36cc6cf84751b2522ee0dc8158906706e425881588ef30a0420183be8e930f042fd44e5871a26b4272453f8b021b5a272c9c1055e3b8a1e6c08b1b264c146d942f38a9a153c9fd83a50aea3972157c38d042603544d68d97073a3ae2109c38d073626aa103c2312cf503b63a484588117084c0a8808b04260bcc1488281077e03b46c286a3022254146bd88bb002903b6076820704260bcc1488281077e00540aa8e672c06377a103c0ed0116084c4f380ed01aa0e8404596d90302084c179859b13aa181c10385e912062424950884729423a3c15b822f1dd5081e2a4854d0b0503b6045821305e61cd42d580ed055e37da076c207011616ac10987352bbe0bcc1488281077e03b4a5883cd2a06398c738822f09c9081e04585ab04261cd417982af02aa399a076c08b0b56084c39a82f301da0abc72c8e67009a081a076c08b13d2084a045c21305020efc4f5808b1c423ad40768f31089e05446d984e507f63b5a272c46d073a4b7a227c281077e08bc1168f4d081a37b2076c1550425022e109808b09ca084c0a8808b05020efc07683fb1d3103b6045844f1b1e0e7471b8899102a37f41798e5504260a443e281b508b203b47134459807255c2227c2f31caa04441488281077e0054a828dca811727ac3498213054a276470085a308ea022c06a877902a21c346bf86071c6e387444a877f2849022e15289d91c020bcc6fb82130ef2116444792cd089e37c42e482d126a6022a22cc2131c6e05446bf444f854a1de44f589d91c02153c04593f71c0a0e3c4d3408b854a35fc04589ea81db0b44968844f2929022e15289d91c0200ec23a82f31bee04446b686932bbe084c4e7829105020efc2a4854d0a7e54146db89951c6e0e744478899112a4b3445e881511aa277c0768df113a6015499782d11582338c22c83711a7e022c03a86e5020e09b406781c31065277e4d389de93d7577c7068f1f054a3a8a109c9cf04263a5473a82a51bf1278e014821a8427273c1798e5303721f2410996d903be0b7c7fe42138b56273c1798e530d46074c3e281b90f7e06d43e48ffd1e2e084c16f42f3939e278c14d82991c4237e44f3873505e6279c70889e98e6a26724f3c281077e576c06a80152db238340aa8db71c221024700846d07360544a6c8d7e93cb0f04b1c49e384d20f324efce05075a26b24ecc28107f60efa3bcc9cf13290f363bc83cd1bf91de64e78e750ef227560aa8ea705020efcaef8ea301aa0054b6c8dcb08123a641cd846d02a253646c74779939e39d414887350b56514c2c08778933b15242a6899d0b06259e62b8c62927f36cc76b83931de5084ea588967092a0c5c3998213127d274e706848901d9273e17187bf067d2736022812888a34e4c0fb42779cf206e43e482dd1cb24ebc228827693931a14b3749c5844a561a4e0c9c11b460e4c76243cd879a3ad414c8e7293830e5c1c78d92937b17242fb45e583021792189c2ff062526d6af683e493631a1498f49ad8a9a153cbb449ab9bea15342a78ec51d720e84ae78d92934f12243fc43b18a9a153c1d897689347169414e96aa9343181440049978d261a544cb8e0c933f15342a58e7126023c6a4cbcd411bed20ee2f18b7087e31a342a4854f078a20ea140c3f1050215242a58996933b15242a68583189d26665d78bab09762ec24cbcb671896144c624444d8b6653ba1f8c7c5089a1efc28683f10f39264e06a96d907f3178471f43f19326576c1f889991326576c1f887bf08ee5eec78743f187fa11c41f8844d0c960a042a58e991d7a138c70083f9080a373a1fcc22d03062df21f8c44d0c96264c14087c5036a579c1fc83f1062e391c74c8dcf1e2e089c0c18b771cb1264e3df87c50a1a11344cb8796889b0a0422689932bd511362a4854b089a26742878515178526762a58549089a2ef428d8bb8932f265c4cf95df1339267e239847107fa3b5a4cecf1f08fa26661fe8ec0932f0a0428687c50f7e264c3cd95ea93270a042a4854b132657245d749938a92152c6ab4991819e1954318930c920f168c9cb959a89d715242a696a1098a12f469f43cf8e660bce1e09376850314340da854b032e030c4cc84eb05020bcc64e8511192d0bce28d850f19490a060da850d032e26642758d45015253742a5854f0502146c28784b31a6a266c0e180cf05e6241c1e7855a920f1f64b888d6485e71efc2a58cdd067e05543ad8992850306d42868197018626642758d4505e6577c3e287bf0a9215341408511024a334c18d8cf5067e52e4af381552ef226442fcc5831aa50f3e477928d1d590a063e287bf036a152c6a683290646333c1408cf085e7577c2a5854f1d460ffc1f684051d323a84758847109c60f3c6918d4d192e563c3be86311caa3ad46a4811105623ff421b86d505e6341c6ba83691d3913ae0da850d032e030c2a4854b120e17e427583ff07da3a644cb8ea08bf315242a6854b193e328c2238c9889d7) (ReplayFast.packedGroup 6 0x6e60078904836b003c31d4181801e1e82087c00f021d00d6007803481db003c3e640d5801e06f2069c967189d022e3e895fe810b1bbc3a1401591c2148a007c00f02a603b2007c00f002a0e340c083530a9e153407695cf1dc637d41f880d4802b003c076808501160f1414083bf002a100c6ef408b810a0f0c0764085801e02142a4854d09be1de46ef8015037603b2042c0ed02a203b43df87c9010a054c3a14085801e03b43df87c9010a054c3a34085abb6022c2a6854b0e663c3c0dc8cbf1982111c65e400f801e0604042838f01da0f140c08353011615242a680d3135a5a840da897083771a34a5e40d38962022c2a4854d2d4206e465e400f8ef202140078489002a5762042c281077e021406984031ba5034e2b880ec810b0214076857101aa06041cd80a9037638140c0808b1e9102160c080ed05020efc2a793f701a61de46e984011dde021472840d383020d4c4d6846d055d0216076854f27ee022c44c884725d23812007c00f0962022c2a6854f199206e42a6854f0a9234b469784c11a41003e0428181071e15242a696a103020e3c1b384b106a603b414083bf08060f1406a859903760d5c4478895259a23543fc84cb001e182c06941bb83020d4c4d6846d2bb60a4a042c181071e12c4076808b0a9215340dc8cbf19ae021459881bb086e33620dcc281077e15243e4854b082e19620c0c9d91c0206e476287791b9e03b41e181811dae022c14083bf0a92153c2d2836908860fa4200866b1d7a3b4c974823110a64bea1b4c10301d90be6a868f3485e74ba401e950c84ef16042bc85f68427330c25d8cbe837703b40368281037506e60c089ad09623b5c4c780ed00da022c14087bf0a9215343e4854f0372035439f85970e1a084c3618d4f1a4e5a8449480850d9249fc2f281bb819e25820dcc181135a03b4045854d0a9e4fdc75c83c5037209dc0dd82f305f23332179c5490a9e12e41b48d24837715242a684eb037509de0c089ad09623b5c3df85490a9a1f2473c87430e2206ee6a784b91a8506e625887bf0a9215343e481bb0e865a820c0c9d903021de46e74181abb6276476080ed011606e42a4854d0f92153c0c08ec5002a4fdc2d58eb909120bcca58815104ee0b7472c8e7910d64ebc1b088c51c5613b44d382b9097e339a179c9d91d8a576c760854f01da4fdc75c8489011615242a681b519ae0bcc66684bf12e10bce1e280ec836b0a041df85490a961b3432c4181879e0052076c833036a03b46c982f309ce113a076c0ed036a0a041df85490a9a102426f8d7b077a0052076c2f3036a113c076870303021ccc06a96d90c0e363c2cd85391b5e2424117884711f506060c0870301da0b8c3df87c90e820ef4aef81b51b660bcc6cf89950d261f120c0c70305e606d422795df1b3e0604399939f1b66364c4ca86930799060638182f3036a113c07682e301161efc3e480d50e82060422694210082364a179c1b50a9215341c682f31066137c39980150ef235ea179c0ed05c606e40ac838d01da0b8c3df85490f920ec41798e2d2c724e7c3a043b1836a36cc1c6844f011615242a68d932bbe367c4ca84df0d261c0c48341b5836a0e3441984e501da113c01c82e301160a041df87bf0a9215343e484df0e061d041d895df273e24fc2d281db108624ac45d86c10d8624bc74c877f08023b4a497c39326ad22ee4c7869307263b7a0dac44f0116553c272803905020efc2a4854b13b23b5c2d281db108a206c201840107d2373c7698ebd046206d40478d6f01691396227808b1176276449784e52a9e3b12497c281077e100c4ec83cf132600546e748bb896220ca227c0ed05c606e42278158906703b417188ba889f24bc3818d7f0116113c41980d507621ccc9cf8e051c4238044cb847507265ab2497c5490f9220cc06a83b12bbe2792419cd7f01da06042eb8281077e00546db84091c0231cc4c9870f1c410abeaed8ede836b022c974884125de16844e293d91c8e180caf38ebc81db06d40aa80ec836b06d42728da31c2200e40458281077e0abc2d3840308020d6c6ef93f91e55139e045954e855f0a0415783be89cb368c14083bf09ca03541cf82af87f63b120dac0ed05020efc0da84e7055e0fec6c944e789ce36cc4978d7f01161c0c39a80d52db2060429c94211212010442388331b2524be159899e89cb276427244e79afe1694357808b2bbe367c349846f09ce1b0c49788471066364c15787c4906735fc0458281077e10242038d7b25d236ba3e2cd7f1b260f3602083cc89cf0a041df95df1b3e11bc34986af1afe022c3e287bf0a92152c38184eb10660e34092853d0ee61e644c584071b250abe1a9838f055d06d607684e7036a26724cfc08b181a20cc04585490a9a130425b8cd69067022c2a4854d19a212ec6664695849608f22f8c5790be9113eaef8e0c836b1c0c0da808b10661cd44d58039077226b422785a50be2263ca7a45f18e061cd4227803901160a041df944b260a1a4434a8693001217c44e091ab045e08844cf8619081a36fa4e0cea31a823952227c08b1dae512c2278eb4935b26b476b846d2bbe3c7a4d6c47b08de2b224d5c1b5011638844cb95df1c1a11bcb5689d91c0120ce38181b501161efc3e480d50e7e06044f380392841139e0da80ed011615242a696a105f225c20ddc08b0a92))) (q (ReplayFast.packedGroup 6 0x378a575c11b2e412ba619294068507074c14141ed96ca07b4b0642ed85da4cfa572c2a50536425a294c2dd2c3214a2570c6ad2ade4b9a3b6d6190ed92b7e1cb919095bb002406c4ad7983231946048c63054e309256ad1e1216e3ed4b6591ce95a71f4435b871895a33024632832b16d92b3e27484aa958b2b149934acd81420872565c4e9093201aa564c1170a9d28663ea8a190ab12b1e22f813b09ae4fdc0ac4a2f945e03b206bc32501ad2b163e08a2e957b132ca294ab7956e2af464384c319512af625f84c119152aee3b180ec8fe31f043f844b3957612cc65484b7193d12ce55e84b319412aee64d8abb19312b0604682f2917712c496e88ba85f300f417c4abf850207ca55ec4c1157712ec64a4ab79902326c2628c988e531f9433f872909692ad661d8c350a3e2d8a559c7890a092ac61118f7c955f40041139086955b08b4110901a955753345b34aa9a30e4294116902c954f40d4857822322492a960d880a70a512a8e0698a96861b0c3408c828e953f409c84d822322392a76895903f044642e254dc5af0da12a663b79344952f5b0454b901904423ffa54bc227045a4212548c5af15212a5628e851b16e52a4e25892dd10092a4626586d0951f1ad46174a8d8a3e1e2a29cc5392e3a1252545c0411fe52a2688f902904464272543d6e7045e5b9c112912c8af7012420b41758af605d4b258ba2950b447484d822523192a0e020935095032a047b182291ed12a06112822f1ef929fe80a901f044e08b4845493f9ffe24fc81e4a7d8aea16043684a7b80921cf253cc47b05463d2253bd695228d29d68918221231913ee27d853c94e700d40194a718c42085a497d1e3125e43a2537cf531ece08c47d44a6d845a40c2535c22f0462409a164cc0517f62f9460482c9180129a67f7914c94cb5b24532822b2d0929967f98225202128ae8d88a2b21490c3e1878bb494c701ac3c24a618d560ad252fcc0d2f5632f252eca112715296e02697028973480498d84b894af1f649b694ce94a7028410d4a438b52290a525cc250ea6319238fc7d70e3d29263ec87d11acd291e2d185a72c1243da522c4cb0dad12e62e484b88cf7049c33d47f18c4a1fc2521c5bf0c992906387908c947f16bcaa0864c8cb31fa432c4a3da0be1c3c8314a3b815e2e2a352c7e90d49160e007838881a7160c0694a398f7e07c251bca1101d928c65188f59073e415a51ac4010bfd28ce0e081bf163928c6823904d07323d5a09fc849027d185630a8769092928bea1486fb092928b63e8896c9453161c10d49638386258c3d58dd6944f4b5c03c499b9336143c2888b4c944b146c9f0498d8e1e2632511d05d0e2a4192510d1bb2925287e828870f2099286e816870d205d285e6a78d530a3e2ec250acbc90a362f02509c60b070d284637e86f90929283e3c485088c3f187c0764a0d9ede439c1cf90c6894b0efc940406780ce12924f9c9f3141647bc38891e094171c3c38a91e4940f1c3c8e64a03940647241ca91c094070e3c1cd91d093f748ac8fc8fc907223f4a016cf7f13f600b47c049fb87220e4c7c247418dde1d024fcc14b01a927961a889e5238127de82f962f209127ce8c7918b0e1a461a4f7c0990b1a0852062c097018927b623e91ee93ab275482049eb83ee1e1429480d493d31f043dc874093cf19acaad49e5a3a20e7c7d749df826a0ef24ecc791099505360a684e693ab1c3c82249d3a0061c3c80349cf8f0a03524e0c111006503e607c80d4935b26b48028595200526b62cd85a120d11fce3f985029107220c5ae49abaa4607524cfcbdd179e2f4c5ea8bd905922f2a4cbc03d28fa265a4cec4e90951265e01e95b2932b5cac263499391aa131a179c23105e5263e379960e8427084c606418f8c06063a4c5c0a3013e0fc24b8c309047925be1df828a920b24144b79059044644fa4b7c2250462405a4b3c67f2c5114062808bb492af0c3c10d417b8ec605ea25ac4b501d924a604782f2842724a4109493f845e24be11690609253131425e8cd692131e241f180a691072f946008c0f11063022483c3e30a0924167fc90d7045641fa47dd087200208ac87748bbac0a322c64184bb190d05d628f8511173505c60ba817100651296252945c915f3ed41c991ce9107525ca4f486b82720352429d5c72cc120ce09081270049202e34185a92d651f3623b84c88a5b1f84296855e8f930acc0ac44a1894213dc27c80ed001e34f229bc7e10a6e157a045c52101151f1601282568bab0eac2ea47bf80ca018406a47a18b2e4a6a3bcc3c50e7f1a34a9b46c3882e1b060c880d48d4f028406a46a58dea571234fc753064a5daa2c8c5a90b225b7233ec5af2b165ddc34e869f0c0e193232cc6f309a61d1a321c3af078612b231dc6d10c761a7434f83cc8c775bac36846138b42075a007c00f12dd182e00788828c0f003c33e4589801e16222f2c00f293516fe00786128ae3003cbd6454f801e5e1a00fc00f003d153600795dc8a97003cbb84549801e5a0a29cc00f2e3513ae0078bac89cf003cb2144e5801e1a92265c00f2e2912e600790c0889f003c9de4417801e38ca1f8c00f115d0f3e0078e08879b003c98c43bf801e1a9a1dec00f29750ec60078642822f003c08b4369801e16fa157c00f26790a4e00789568503003c9a741bd801e4c1a0ddc00f1015) (q (ReplayFast.packedGroup 6 0xc2c24b4df596f20c9463c44b58fca002425a84ea81c7050c0714a6194c22aa25bec60516f9373e58e8afb1646035c5884da3854a467a403c3932341038e071965c86e7201c1b942f7a3360bdc7cd4aa5836e2a92542cbcd150a303a67ec32119f92e5619683231729366e28c8d60950b0cb45ae4a75a332553c8534a6d94da29d45424d7ba136553c8c14d57836601aa2aac555251e3ab4a2680cd17d9350621b969e96fb1684ab081dc95d32ba415182971ec92ba67cb82951eed2b7e8f291c508ea475a107c20f09292b566048c0f16ba4bb45fe4aa9aa8e0ad2549cd5715be3e6a457c8af238928fe8cb967b2149282e8d3870d23511dc61fd85fe8d9f2c4c0578b62892f18843b84341986e18c461d4027909a009a147c13b145e14e43e397672d3908460268416816f306463182e51811009e9d4803524020d046e7931b2ef2598c19f93470f72295401381252b020a2c8a78315181a2f346078bfd064627ca013c3412cc64d1c52a833f0f725de40ac813702564ea401a92dd2402189c98d80b717ba2f845ac8bcf17b22f8c0e086e50976147c0138b7d11da0c5c10888cd04ce125c217843929b502de0ac81372402598c1a093472dd207dc52a9779275200d496e8dcf051e099c074843915260e2405b8a3f0516453c6078b5d065a2b5205bcdcf00120d0421c8a9301d2056409b86270522049c33d97032b0202dc5548ad51f8630e46d1822d1af50a3e0ac81372402598c1a093472dd207dc52a833f0f7a1ee4bbc8009275200d496e8dcf2636095c108848b1bf20a3c2d785b1296e0ad43678213197a366a1a0c00906824d1c09293a926364a9cbbc86d501a6282c5e681d99a820762505ca771bf224ba1a0d779068121b61d08fbe868321b4b318dcf26360cfc9a387b9062e0d045498ae917c22d645e98be317a21c8419291e0868310a443696632636480496e833f268e1f3c3dc831714160d02574ca9314ed282e0698a7686832f745f08bdf17aa2d645e78be317a2150432a81c10dca147c1a0486d801237e4b318dcf24024b749a381591b2e04ac5058a93125e2f745f08bdf16b22f3c5ec8bd317c61c840e086e50a3e3f7c87392552222573489c92a300aa5a642e0865710d9282e21481fb2cc64c6c90092dd067e4d1c3e787b91bea2f745f08bdf17aa2d645e78bd917c6150432a81c106721b9425d851f15d2527cb3b95cd17a223b4474831510e623f41348ffd0ef6282ca434df5a5ba00246fa8df9813229ea108c1d1042219ec14583149b9f5de46e74ac589ca2b126fbcbe1179e0b945e64dcf9b9e379e3de833e9b9f373c9008159026e5c5c34693a90bf6095c21c82669b9f1a342fd84390d1a056409b93a90762480496e8dcf0bae034c4978bdd17c22c245e78bd917be070cb858de705ca2f347218bd70d6a2f8a6fac0d3125d37c661c8c1305ca2ffa6f6c37d00d5378e6028c0d097630226efc5c70b05374e6448b79190e3204a2a8c7e9b9f3c4c2d48dcba68e19326e3c6670c1a0394b7b4dbfa7d22d1a6b9cbdd1ae62f7a6dbd0a52d72465a6d9c3cf092936be2d693669b473d6c82f90490bc240326cdd1e121ce08b482f45e18b3217844734d678cce366a53bcd6714ee08bc11291289acf359c8744d9f9ede0e648684d9b81ca095a6cbc24b266133e6076860b0e0125f6803897d21192a9eb618aa694eb08a4117907894db29d48554a6b94d633e453690aa9b273fcc6c7c22720f1362e1dc94f08d9f5ba43674993912a1c344c94a6b99f229ac79f496d8c621f4c4b64a1b943640ca6c2cac3229d35fe3c096789af75e64b3790e89aef1c4c06794129aeb093cb1d4d7397ae2d64a2a8bd49adb4ed4b874d67a10a08a485b4d6391464a1c25384a90ba254f26abc39d071e3e726a5c6572ced0ba605782e89a93171c2fb4d459ece3e641178fa89a87046418b4d41af3a42dc15090ea9a6b1a248d84d2f822a0a32693d2e1214933e6813909b0462463267ac50710925d72679c22d20d12ef6b4391ec94ab161c5de493fa42215b4876492f925e295449f4cf199e2432252ac23314a929fe7f78a7e8cc715fc9a9866299e3484c14e916699c7338c1528ce7853245a2671d0cf0536424a237c47b08de470a66cd165240647f413c913499af1e242854cd598265e9461c4ccd8fce1f8436a4ca5994a5962664c5af0b7e1e343264cc195c2530a564c501159132feb2981158232045406a4cbd981a5bf45ff4abb8fc62aea30fd6250995186e30d861e8cf34ae43f1878d079d14e633c8538994b32948cd838f234532961ca839b232132863ee879a993f0c24aa6828e8dfb1bf49f14c978afe15dc2fb4c9582da2b32639c03d10d917c62c085f098db11c49234c57a38a5ae485b4bbd8af219325d6d29329f52eae927920b072248825cdd20b2d7243925becb7d16b120ee41d8b6e96fb2f745f180d717a12dde5b78c6918c2035c61342418a4209025bacb7518ea0c9463644b9a7ca12e225ac7e50969229e1cb88a696a71484a3346c585361b122dec31f0b792246195889086b31f541ac49c58b422712524c7d714912d1e0e092f2920f05dc4834ae38fc62b8a57cc04129950c36355830c95ef0ed4a8d436587760d9203ec76700f92bd62e880ec95e71514a3f41e78392079a0e5c32b2f8902460e5809095df08acaaa4aed8462) (ReplayFast.packedGroup 6 0x266e6a6840106f60cfc3dc864b043e1364258838d0c4e0f0c1d583c107d62e1c121914f15ca140c5b596ff133648a402a8fe49a9b10041bd864b043e1364258838d0c4e00240cb812302a61e141e0804f1d42090c4cdd6ff1d7a3cfc14f8f77219e401c01b953890f3266c43c8ef7015e348c6a694ad1a8d3a26328865311ed3346151918298db31b46684d65a66e065c0b5845299472f8c5ac8d6517c1315e6558ca30a322dfa5cdce8918ae2e6c3c08c509a87119475588528a9735d42a54bc18f4e1d8ca428452977739f45564aaf9a862f045e4851117752ab654b8cd89513531c8a74a75845a412a503c51f1931274e4e9954f140e2a2249fca751d4624fa54ecaad155e2a72751c70f1dfe484a6c9cea316ee28cc97f8bf32f9a2fb26bdd2ff16b5287eb5e8f68940f281c1168a1e93a7274c6c98d7a935700f44d54ec586560c9c5f14eb5863a2f42493d35b14aa1f8c4934d9b981e2c346058c091db62d726c7c785032d359635b8eb49a87366c28f85131ac90a261458d4305112a7e08894c71d8a0a1a520ca9f045a363a503ca072391274e4e98a41044e3cb485f4a4194824222465cc3d16ce2c5c6268c4f019e1954465454b8a9603b27a6cb5d179a0c845fe4f49875618327a2c28b0512046499c425584aa57e2775cac3298e04e41de4aad955a2a72552caa51dd650340194f3fa15a59ec8cf4f3ba1720a8c8f54f31810602040194f2d8e1e42ea795d2692311185630a83169e4f39c474581d5108a204c03c8ccf999e4c5a438d05520ca40044388f5c9417282c8d24f23a37246b438691b49e3f04541434f1b87fa0dea775c16b014d3ae6943860d1dd5285e56d927100d5280eb538fe09337266c50b49b9940626e48e242439d72090c867859721952d2610f8b491bc62e6a787d0c722ca0a648e24b6b96d62aaa785c42b07093c1e18584ea930f261c1444effacf643c2355c2870d560c5a77dc09d00c6039a702ce0500652e263d693b6970f09647504a95952a2aaa5a4cb89170d285e50b8b489b37366c6b44ea396222c8c06b8b1c942f2d5428a8b50942b285c50a851d0a4235a256dc0091d451f663ec871a88df11bc56d4ebd85221b54b7f8e9c99d33af48e3461f8f22187c36b4cbb997633a4b2d8ba299d30cac18e8ce89de7347c1958ba09ddf42ec85b870d217d3bae97e81f12d9e01842134ee786562d8a6b5c6571201259652487d50fb635aa06fc0df12c93a560e197cc80631ef401841a98f7606a266ccc571d2a5ae466c437baef20dea771c2590c3d3b7e9ac90e486f70dec76f864b0da93b7e159837a9daf195c32a8bec9da7541c0ee407d80fa0a1a767c5a91a913b2e0c980d49d6b0cac74e437b88020dea673c5a52a2a07720fad28703ea28da5c6cb8d19ce222a5c6ceb517193b1e8579159053a4732762c6ab29713ae612185a50b36485a74ed0bf2cf64732738ce711d3a3ae21bdc37b02aa17fa760c4e5269909e67ec8f931f6e3e0c13c8fd69a2f345c6344e85a49a3a1275ed167226e481413c91fe8607116c1814eb9ae32433a742d20708e6485a4f6c9ed239139c687890e12191334e92e921108ea492211cc23923d5333e7ed8fc108e63f2a636ccd30a22333a5c3ccd1170e147c3258cd288b7116c636847d1ce131b622d8c6d241d3376287851b19b9339e742847708f2339c8674aab9556312a75aceb508ee11e48e64eb5a3ca11f48e24eb1827612ac73cc7bb1cf10c0e7e78303242611b49254b8da3be47ac23d91c697132e2428e851b0c962e325c4cb890a42192c66f4ea782de1412077c3eb01dd0dee17a837a95934bf40f98a392d9e17440d881b3159212ba751c19702d6196a572cae52cc12b1699b8ac286f7096413086272ef20dec29ccc0d2d623a820ccc3c103310deebbc82ef04b20cf40a881551d4e0dec2fd85f113624e24a638e7d11164d3422d437b8c7e19243258009043e5bfc75180d32d3e04ec29c837b2b222b144184ea78476192c17797790c4e313c6258c1518a257441538b67266e308a751cfe121d6483c92b839f2cf52b96ae392e691172b94445430d83e628e418682809d43302c6048b0d17ca195cbe84e9d88fa11c48714e999eee0a6c7b24e95a1be421486d827921293a2687596b9241d2b9657290f1053245f273ece7d1d0b3a1414d97ae9d0b45e414c90ea9cfb47948ad829d216d39e63e087c7145d39d608a828a9ce7359c943860c9ce311cc901485390a65442733c60b0929398e09c801e82f707cc140876502f539762ba857f0b022b0c52e417b83e607c451c82810042008c0bd4e5986420cb46744e55885a0e0a729d52b2d8e47ec1cc921693c72ebc0578b4892af02844ab454b8c420c2c4f1854a9c8f4e940354e33adfe486c6064e3182f25d7413f8a989c5b14845b64e2b96422c3c1728b0c9c4f1c4438a906a9307070c4c146cf8d9e2f4a531ca63032d38863ec93ef1c3b1f6438b4e118faa07fa706c58b0f31382600780d5013a00ca702c13500d52846508933e8d4f027435340c1803651b205cc0c1017204d2700c14b13ef139ca3a44eb822213aa17bc6f32ac90b6e4fb82db1ebe0e6c7ab42db873a0e84826418b85ee062c16d4a939f560e748cf4a63a4e2298a403ca931f46201c8cb4dfd979e2f8c5e88bd717b61bac5ec4df9aafe46fc3c091b6892f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbe44fd8bff17a6304c53282e500f50be61668d3d070e0e1412b858109ae39d417c853d2b8e1c8653f8d6885f3103c1e5914f1105036e0aa86ed01f627e40ad94f1009a10bc1fe83fb07ce105c10085750af215f406d8bd3187630d45b18ab5074e384206dc291059a052c21f80e91982036c67e878916ee0be4390892899830a4421f80e9070653e426b893f14fe2dac66c8928859b50bc16684de994f35746ab8bcc920b30bc61c8c3527022d8a29fc5750a7d142e3b7850a80eb29a403b8e49120a00ec03a4b8799822d92438c3fb07ce140c62b82f990e224a45c382f921a60e647b8407b94d201dc4828cfd19d201ecad2497d994e178c654450b8a0e0fa428548fba66a05e421795d480eb33a41cc80552d9601d447d897d101a2054966889929fe121c26f83b71c9211f41ae461f8daa10fc2d7842f0c3d28a60508309145234ba6c9c2ef0bd64cfa6c1c3091e3d35ee74c8299054a3e5a03dd34100f535a65a48bcc99e32f4c1938b628fe71fcc5ff42139f86280c10947f38fe63f346784b8f9ad239645d18323171d0b2654482c89ad337d46464ac18f4a28c4a9d802c93f71e940168a3113f6355c5604d5d8f4a00b41118a309aaf062c3d282a31ca519e633c8a849a9b01a42e98439085e0e1a6a1c43f087210bc2078c972f41344e7b583a1219533269ed82571ace5922051c11b014526d63e087b91991028e05184ff1369335e38a962c929f1c544a74a0399ae280a67eca6900ee0e644824cd38b2e334a674c59b0b2e165487b4cd799fa34b41cb8d129407280c66b8ce921cd335e66b829d1f220e648b54313a286477c8ba925121ca490c3028312925324a483240e39ac6038a3b5c507266a086c3b585029a5b3e547f44d13a1aa48b414e916c99fb0e541d08cd71f1e0a747ea4ce9853a45da494d0ed24b624a491d42c985922ffa362d14524ae1b148bb46ab8d564a02671c233200533665f0872117a5335e6cf83a1072a3db2669c70d0d7d045606a81151549328e0ba8d17194620ea62bcd5d18ad32c68ea91ed217624a482044bd82ea2abc68984bd1ab6360c6aa47758cda1dd259bc6e5166d328e28c851f18b531b62858d5719ad2eee18d832918552e6e7628b589137226c16a975c971b2e5467e8bc896ef2f6c5ee851117c515560e1855495772dfc655832518f504fe712813e955b16641ab4aa3a50239f2516cce31d8d27662df8e6680630bec018428f851e2c5a493c09501cd19e6762832916e50a3e5b38c4f18a228b4624403182aa043c1c680090d120cf41338927006216bc33c87950f1a17fc17782f502a23ff41e4860b1576161c4ec86a1080a0a3c1f5824f155a2a8c2598c6d17ad2ab66f18aac9577002431e84948063249c19e8155001210d417782f50802191c01881a915c61e6c55d85e50ebe162c9ad83032712034c73e8c02924f043c34495810d12043c21a840107d62954b37840502aa0e34177815125020f245bb94411aca047c56d892706fa034c5dd4b77821e1a240aa82ef05ea2954940843508020e345bb8d9b11162e345554b7799462f325a4cbd117c62f3c1538be095eb5ac460646798cf259ba572c32706362d82465c6bb1ad1029e98d93a9014d1fce7b88fe5053a3e4a3e7c5410a8a151c6964645952a38b463245f989ba1b522b9c1f32d9e4c5457a4539abde32c2087c10f0973191478d42799d0a334a087c435097209e4324864b021e0a4411b821f071a5de436895130ae61a7499383fd07d6034c66c44b9aef2043c15a82790c9218fc3258291046e087c1c6800907fa100421a82591a863ac418180d3173509e608786490c961374322823b119615cc0a981250da208dc9918a7d1362544c26c84b10522087c313838d00120edc20083eb08521fcc12c8ee30f9e2ddc5b5827919d25ae41fc90ec821f043c42682590c9218fc322864b0476189c00486d5119617e425c85f114222a2429c45f987fa043c322864b0daa08ec465884d04b208dc31380090bf22b948a785388bf3192c36a86490c7e0e3475884011a9a2d2418181d919ba26642fc8a15065627ca087c2590c9218fc322864b00121fa43778d7b021e1d0a6bdc3c1001218fc32487e90dde0964322864b021e1d026a6c12324ee363c040815899bb3cac79d82a1053e43c264fc00d00f131b676f967b1e1d14566368cdd19be145466d410f8b7e16bcb1b8429021d2e1e046808f22812bce14a918295970a7c6d149918fa62642189c22106252a960508c9e925308c449446c584521b124b2c55112c90666346819885ef1f9c17b42558c3a09524e0c1d313810c1e3d5830693d7073c4f54a99802e2b2a3f8c7c70fe11b0e02486c28c7716ac31d4a7586722bca189c2990625203e2d7880e94c31dcc93241ed83da50ba52bc179153128862628a5693a70b8c510499b880a232e1fe88ca927f1e9c53085029197055420080091336099c9a3966f13a60cfc3dc8a5509aa13641c6862708520f0c1d583eb2b52118449f88cb16d608e453a8e70927f328c49f49d3a68e1354258838d08020fac9389441266e35940928123023e2a94a5b8c0d13a637f24cdc4d5043e192c11b837b04b20cfc3dc899b0522049415a815308ca100426c838d07560f041f58503127f2dac49f8f271ce24c5c02a967b23e924fe49f8c4e96ef373c5bb8d931af5) (ReplayFast.packedGroup 6 0x99c2028401004e4cdc2be8a690042016402e84531bce095a534c147003d1a662bc85750d31298e0b193b88a97152c3ed95c28a9731843eb8c6286270b6cb27854b045a089c18983a12111291e0b480ec943f18141024073807e01cca0d4973843e009a322c6451555256e94780f0920b171c1d6978090e311c4aca483b807a499a3a4c0392a611d060e881350436086401283bc8dfb56bcad98411273518ee39983c10c75021e34687488047006c01180868ddb0dfc256461f873a187a362c3b70061187e1c78fd08b270ff4018454bac9e0b6c1168a0c892f3d44189ca1f045a2ac2164d21524aa0e747f342778d8a495212dc54b2f2905a6310821881f71ec4a9940d98efa343205fc2d31452035203fc3bf092e03b2033c73300e900b601680bf020610fc03384390bf609dc01680d92c16049403f802702b24b7412d9277085e5be429d8973059101fe21f8067087203ec016814901aa3b2c0b5816902de048c6c5807e81b303ec21f8067087200b4091811f1b16052c4fc874102d605bc03fc95b0bee16a46a140758be2514a033c103020210e401681250246047c03394ef14b6113421796f907f615d42c985770af215f406c8eeb00ea01fc0a4861f077a035441d816b02de56f424086fd26b61bcc10d8a7f156e0c4c73e851480ff01d4016806707f601fc56d461f805a048c0a48a4714c501d601681250872019ca7785790246047c2be80d91dd615dc1fd96f9089a296c0aa814b13f20ef40b5816f229e120437e851504362a745e64067805a049421c8075120a03ec438861f00fe056496e838900ce1bb429f461f805a048c08f812502921d0417d802d01aa05bc0b586d504ba0cf430f879d0ec24e92482c07510e22414016811f024604940a48741142e0bec29f8a4784ba28c617781f290e301d401681250a930554109d5e9268e1b5203ac075120a10e40168123023e084c07d8075024a10fc0a48741077a03540b78adb10e20bbc17d825d0bfe0cf4a4a854d0a920e044a3830317ae5a7c54b4947a6b658942a74549887215241818c032d3e39f2438c02d029203ec438421380ea03ec4829201005a0494091811f02921d0450b83bd292a0bec21c825d0bfe0cf4564821317fe5a8473e4871877a10fc12d837b047a54d42074075805a047c0918125087210fc0aa814b085e5be43a08a3109ae03ec4fc83bd02de251ca4a80751a9a4d1ca5b851510e101d60168123024a10e408f8155085e03ec0048a3102960ef44a384d70e825be421f80e914c64d1c130825d0a9a07cca5b96e900ea2f32518c02d2df2055421c95e909bd1d0656e8eca8dfb096c3a042d985b21bf49c549fbabf25e4c2a6415b8b425a4caba402d8206056c016890584c2009a376d6732c6d056e0ad804d05ea03ec20b415b820610e40ad843f2a6d056e21e810104ba0bec07d843904c200b40ad82db2c9e5a7c21f8a0d045a2f5c66c86ec82b70bec17a814901aa056c482893f99e22ffa494ce8115d6568247fc60b071123ee1ce839b1ee516d600485b51c19220e9b5871e90e317ec65e8bfb236a445415c917a805b0984016483b870a0e0c00b96f48fe7023cb8f47a590762d8a3a0cacd04791bb65ac8bdf17ba2f2c28e97e4805b040c01646258a7e4b0230ad5ef274e31d206dc0db0a3a146c5c0402d820200b22f7c7930f1e2ed217cd0bf23e20894898427b948e4c0a121c1cf00d200ca06dccab0a422dfa050cf4d15ca3ad45ac407780121852016c43d005a03ec03b89f901420974a5a4077aef200b407d815513f223ec12e89f90142052c2a6821902f24d1c2bb85870a7a1b4403b840e80f708cc7b44077829627e4026854d06120ad420b402d887a10fc016807707821ccc2fd4077805a055421f80772ef24d1cac04077887200b403d8e3d00ee1b2c07480da83ff0bf478b40db95822f4a03dce3d00ee10fc03d842f11062f4a03dc07b09ae1b344ac842f070901ee03b843f19b210bc6b940778d9603a43f980771f9a3922016c439087e0b3406d80fb13f2056c0aa843f01d201ec1fe86ed080229546a683eb0486135c4f495a904f600b40ff427b9aba05d454e424381b610fc03d8d4d085e0ff40aa80e904f633646e9802d848628c40168d570f4a02347458ed3016509ee06d807b0dda35341fe80fb13f2056c6ae81fe80f710bc06d85ef05f203ec4fc815b02aa03a403d89fb03fd01ee06d85ef05f203ec0aa80e9009a0fec1f3841704020a442bc827b0e06135c4f4807b269a56a44388c8d1902321c5bc8c831352321213dc0fb009a105c14882f902aa10fc07484df0c4a2d9413d8a7f19b224a46588a951575189602682010aea036c12e81f285f3036c07d8155085e27e42f782f9039e16d431284df127e390c5c346258fba23fc4f487410f2e0fa4312493f9c86256412e81f085f30fec24040db81b610fc166d7790bf5036e06d86ed01f627e4258843f085e29a431382cd17aa2f745ac8bdf03825f32166c0fb13f2056c0aa82cd0dda036c21782f914d207fc21f8a5507d610046ae94f9153a24fc5b54a6982b629a40ffcbd3187630d45b18ab50faa0cb40ff4a69887e220e3f98be317ae2f545ee8b5917be148432a95cd2ef233623f9c0771c920e7c53442f9885e0b3421f80e912b2090c17c84012dd229541c38e75194e2ad43f942f9859a)) (q (ReplayFast.packedGroup 6 0x56a5a2c8b1108e2d12658c0432e19329e02196e29943017496d4c8fae9222c25e5c3e90c19261e14a806480fb21244c393ed00f92ed61318bd28afb01ac0b844e98066003c2748d110af92e1e0ca84808b1f1eec3e087c70b1d2b3ebc88ace9703044ca824b7f846a4cdc12c821c93330cfcb3187bd13311d5e6fc918f23121df48c642738eae09cca3740b1807e02c25bcc5a92dd21c9c2f9413f827e11920b4c09d04aa05a40de4a4380120da439e473982da2a7c18847278e721c9c5214b278246037a3f2c7e52eb12b96127866895bb3eac14e8f88946328c4118822f20152a663c484669463442c116900e920b08b414c96b88ecf00f4118950d2ae91bf653e82b485ab1eec16a896e8d53598c13344a7a5d2211440d883d259e00f4301808f07ae4f6405a84e11add118e73c84a685af1684511410dacc617ea080c103076a5b8a032d099021a20f442292cf1036225c3549181020245a402095951cde0e34032917105ae3e5c71f839d072645fc8bc916f0d1a06d48b9847122fa100c2ae902504621bf20dac5c7022653e424c84630af21d9cbb4842103690b5e081810d108a225c84c810122d239bc1c6815322f21b845724065a13204048b4810d108a225caca83e922fa11dc8bc8add001204344228897020245a41f6902507d245f484c959508ee45e4593917f2e4645cc737838d00ca01b41c982d722de00840318a992b090b5e1cf839322fe24148b7410182021aa48c082d721321684086884125de20f496783e707f645c48be808f0f3e0a3c28c971e8d530ff4354840520491aa68b486a92236043442291632132010440d8d71080245f2354c10d108a225c354917f1462455c0a88e3f1f2d28c611b909905c628c48b182b5045a2f32593ce3f15bb054c7cb46a98c3208dc3449099244a0fac20095951cde45f45e08471071a45cc9ad86a919425e12518c2e3229d0436086917f213228c4812957523022b7416391690772296a56ed09914622b748124a31a1320ffc8b48b27058d04360868a31204a2c9e8b19099045e10148c04a3196f2043216bd09907fe409411883fd2301043684c859b058e20ec8b4810187fe4092074c05d05cd01960748259021a45fc51880650ef23e5a032c0e9021a45fc51882d704a20194812810101aa025c1494a3181d2092c518911a80cb0434032917e946342648b182b5229e08845e649e787565e22086c0e90496446c84c89e7213204347cb80e90496446c11f8e8f107a4b2446d91711462166c1f591810c0a080c005874894630e7c1f39168821b05448a78151056a03a4125911b021a42645e689e78442458a086c25901d303a410f9099021a45fc97e916f116e3e5c9f194e90ba2279a45bc59b0732229e02a874881d3073c0748f9727c653a42ba857f05de2972074c10d22fe426497e916f114e3a3cab6883f01d222da453c8a716f240924f3c151271522de364810d22fe42642cd92fd22de099c1cc89e6914f00b48b1810d22fe426402488a7018a51d49b0809b012a446c8b889f9044245e45ac88b707e23e5a45bd0990442166c747883d10824b24977927b2302507c2059168914f1644024917f039e064409287bf0b1a00cc04a84e713f221ac0a491790e8a52dc45b91568b2300b408f80c085c300b4700410da132229c81282e1230217240f9938d0d1a36bc2fd8f1322d20e34086911b044a5ae4177914e85c317240f9823b0d0a26c42c882e0914f4f947cb80658b92426401c8b7f23022c9c0f993df25fa28c4032916f1c9e55d44228813114e021c8bc4b27a1322dfc8c08b27259220f4aba4a318b9228c2593c23f04962c9a5bfc5c90d0a16a42fb8b79071a4264b3d83b922d12de656e909889e7171c2794b279d26446a572d16f072a0e3c8bf94ed22d12b7611691629033023494e881925de56ac05a83252b0d2b6e56d8fe91f960e6c7f04adb95b60e741cf925695b7485c1d0920e8b1f03b42c494570b1d2b3ea2b86d70b1e1a845674ac9a85e4bf4b354ac18d460ac47754abb9d961202558c7bb29512abe016810e8d9b1e4c3c786cd079e17d2534c7930f1e132c6d94a49856601d2511c0530e9126663e28266920f10acaea4797a9d64d6c3af87968ed75b4c1af45b181be27e2147c03d2a4a20ea0bbca9707d600b434485b102ee00c451a84430c1a0394323840114d216bc2bc85770aea0a3cb84876b2ade03523b5c0e505de39cc52980d4851f1834072803106060a3c483876b1ace358c664428f8c4e0bec1478bd690f34434838829d21f5190eab9920a8afb12b425487bb0f8214242a7417782ee09d60168689004e0fac426844304ce1b843064177909a191c54b85af0b521d14534857d08020fac13a802702ee30340408083067e33743dc8a0f155d05de2d785b10b52009c2be85790102020c4198a730e8a0fc40bb935b0606313a13ac2750af215f420083eb0276009c1d780810106190cad087c1141e4d6a13ac68908520fac2008a69005a10142d885af0b5215f42bc80270102020c9a6802700da29241818ab30e8a09d46478b27193212cc73042758e8a21e47918a232cea09d40578998955742a438a871121e92a5e3448a95805a099a534c02d0d1216c45348031080210142bc85771e8617fc22183eb0c1a2a549ed944126b6358a54ac5ff297e359c2214a698d12) (q (ReplayFast.packedGroup 6 0x22d670f8ef10b823d2c1b28ed50a8e151420283eb1bd63c24b93881711520e443048f470b521a0c45a95771c81291e93c973e91cb387c1c685c11e9610141fe83eb1bd63b5478488178b4e54722e0c5c11c3d1f9e01f8e708b870f1496d45c18b82239476a85c31de20e4cbc68a368b87170c6f588e51daa081c2e18deb0a8e1f9c40b8f088fcf17044728ed5073e3d1c2e3839d1e5e0e342e18deb046210741f483831e7a126424684711e39170e2e1883d259e5ca43f34a378a8e151402a839306e1170e2e080390b42170c93348e591ca0ffc6f54a258a8e205e64795ae8b8336c42e08deb007a08c42d087af0a8e06940cf87a9102e3d1ca768ed5144a0fa478495af257a22c4967881d108e223ca8b8e1903963562512d4ed1daa17046f586270a8a150479e840f1c2a3bc40a98f2f08ee4c2c1c78cb891cb0fec1f38f3d031e3c2240bc5c11bd600f41188547102e3cf41f48b451e11205e2e08deb1d66150c2a087830306149cba488e48b8317041ff8ed48b8317043f3c3ed1e11170602180ff0a8e150c2a2860307a222a49678609111e39bc1c6970d05ce3bc4027805d06ee170472045c3845e3aca0f4c2b9052a07a2250d5f72af60024baa85ab28a6170c534430789a24c9ca4887e70942136a048c657019a18a4316854110f625849d0803711d24bac43e931304922bbca84805329ca205c0488306926b020432d489b8b561ccc2fa486d9fca43c445b922884170024012820b10d9187e30f8fc290db04d406a461f90da0e6c30f486d90da0e5c1ca8fc690db21b48fb473b808629ea394c98b01ed1c1631893b68e0328c47f6407580ea19fc334c0750fbe2af22d8d633096513ae2d093d724cd12d651b896e879b1c0407643418fa6072a0e7ca59039d0c7e1ed860c86170eec1db8026860b0ac495742f1986a30ec61b8c39005a2c4c0e182f118420c2c98788ef079a247c1a088510f5a2a3c50c42f1896a30d40168b13038630e461d896505e202a41828935185d0c1661c8c37186a23ac48b831f19b216c4182431f91d6245c47492eb11e21d4c58981c3186e150427585b12652286418f866d17fe539437186e51862304cab181df04b224c45f545b18a1a1444a208c3289d71d4c61b87051ad609645f544b5805a2c4c61c8c37187630d44b285410f4a2ad476d949f11d223ac48b83cd18420cdc3a9832529c61e1c3828774879b2f4c4ed89d704b21ba45f5430b8a3630ba178cc3518760bc43d28c3706162fac96c8bd3119e30cc288887b04c22c4a185c25d1626096461a81c318761d4c66c83410646289461742f18a3e0704a4f92e52ef50b4e353821c84135bc429b41bd9e8a4dea0b4c0192561045602292ae817f047c09181930b6101fe05f807f022a02fc1278168822b02fc03f8111055a0b54178861d0e76082421282d30292045203fc73b055a06f4275876500fd0b4e16982d12b261f2a03fc2ad02220b5425284eb113601fa05fc2ad02220b5410b82d3017e0cf410483cd0be23c4c561830b061203b406a84250cd10f3633f8f070799085e19e8216817f0b4c05f86a7272a0934523868b1e250bc633f84b482d30ab40e8816905e200b478f872904cd0826104824f09d5085e94084a50cfe17c206ec21b042e294c06e818081f75a042f180fa9a9b1a9c5394ac5899e5352443c0471a990cce1199296840b0bfc14c85a10f061814199888711124b24421820500060772541c237091522be56292ae90ab22bc42a8397071e3eb242ad1c1073a3eba1bac59f258a236a137c5c100ae01040e4859f068639bc5418e0d2cf6553c447862b044a4b3495088f710aa0dd4aaf9669128a0b94137813310ea370a738c59f06b539763e993c69cb301b40134e53844a55f2727ce4f1ca642fc11891f09ca708b411990f69c9f401cada906c9c9302b4055932a9ad70cec6b54e3195565e648524a4784aa291a716c08f0c0651e2708c6e50fb138262d3803f24ce211444b8e5110824bbc40d883d259254ec7048318939329f44e44e0d8b3251a2704c1bf25563a4cad583192b0e14843e99371105a4aca700c6a129f137f624c95529bf31f8c125817a9beb12ec83e4de7a3ce49743bf925a9ba7103c21495d49b9f25942ac4db3a3a21c348e94daf887200c26d1c2ff0835353602f83a925b5246e76b96768557214431887d3123501ee7a7807b1ee9092632b824885530aac15482e328e12b962c0956b03ed24262dc83950bd11e7624a858b0b7e1e72015c02b1211063e2d0818e8c3b18745724cfd8b3e4bea531c51714c524a626889289783049477547e18c962f023e3c7e11a990b563e382d493930ebc4e44aa580c25db2376c6fb0dd9046608c8aa483eb186467e41cf839e07d26cfc1d11c1129162d98a44921300844844bc18a622f022c2c5851cb9366ea2c8e309b1f00247064d73805a2c22467c533119d35be18d93e69a9b1d8cb2f47d186721f4437287b684331a9c10c4d438012363a697c04d2521335666a8bfe844f400c84482272dad3446323858b145d173e25584a90b9e0e1a503cb5901b6281c64e4bb389822eca492c0f5124a25ea67ec23727292d165a295ae99e3014c2cf839f2a953326967853d09c25c7a660c2310919272620e936e8e4f1c9c4e444e389c625da28cc103021d063e0479575031e180c118828f0a32) (ReplayFast.packedGroup 6 0x4ba49ec883d1082159c2b592cd25de339c1b783770c6e002c02a88d905e515be2a2856f29fe0e0a2b7c03d114a211c2b7438b87ce0e2a27ac23125790e2e2a3854529e253bc2bb857926b61e9c1c58e071c2e56bc95e85b91152087c11586091be60ddc49c80571bdd0e2e2a38231257a3c040a98d99071610ca1a7c3b3016206742a385430a8a0d3c76884f51e52160c1fd8f3708e63c64a7783e729e215e47828f4129f2023c1e985ad1dd9160e05884f51e520d3c76883b30b063bb41f38f05011e02c40ce85470a860f4c456804d11860804b9885792e79160e05885831e8213d4794834f1da21b141f38f048d8b02c42a385430a8a023c1e985ad91521824a7f88e48b0702c427a8f29069e4e7c76844f581620d3c768819d0b0613d477688871e8216b436248878a8a15041ca870d132a547a2c1c0b1033a11e42c144f581620d3c76883e71e0a13d44438dac8d8b02c41a78ed1076653ba27ac0b1069e3b441d984f5074253c47a0458387f63cda27ac5450a82132446892cf2e4d0d3e1d980b1033a168c01f84f51e5211ec3628a591e823c141a785831dd90d3e0ce847b0a8a15041c78cb9069d160e2a38e15083a36b41ce8cfe89eb06742d183b3016213d477689091e3212640518f0514b211f49a68f372bae160427c85828147126420e83850146003a484c0b1033a168c23a8a592e623c1446183e9112a099479b44f5816213d41c988e489eb02c401f819d0b460ecca8e93ad1e0a3c6427a8f3704ca223c9668a3711cb054c6d644f58a8615042ae84f51a2922d61f38efc898f15142a084c887670e3405883b3098e0edc1e083ab07863b4475b8ecd1b22547c4528847086637fa263c3b3071a02c40ce84c71e523b441d183b91dda3d04a8f85970e1a4b344818908898f0ecc1c6819d0a8e15142638817116a0ee41dd8ee91b5201541b8889f115656bc1f38f00916b205c1c685470a8a3adc76683c51b2201541b888a5108e00dc6ff856f8ade3a5a40bc3a3075a3b32263c3b3071a06742a385450a8222d438684c70746205c23c8ec907d23aecad788e51159131e0ce83b3116a1c341c685470a8a15044c68eb7148e131c46892cf2b5e0f9c76c4a47833a11e41fd8ee4931b22d4386838d0a8a1504a8f88a111cb235426648b5871a3b0c1d183bb1dc23684a8f88a5108e383c219c2311d1d0ece1d98432911b22d473843b387660e340ce85a32a3a00fc058888d1e0a3bb4472847d07d23cda446c5a32a3a00fc738888f112a4b34470951f1db20fa4b998ee488670ecc01f838d016210cc1e083c31dd23d046d48e7125ee28da219c38d033a168ca8e8433102f151c2a08435085234921d9c38d033a168ca8e803f01620eb41d58817069e0ecc44a8f411e022384b9783e91e65205e0ce843388f62d0c1f48ef8876706742d1951d007e02c41a7888d112a3ca477c88e12e5e0fa479040b1833a02c41fe84330b460e3431385470a820fac21b8401087210d421483b32a3a3bf423e8d248d8b11ec446443381620e3420285470a8a373421983c5075a364475b805506e213de44f88ab07d65c9c75d44419c8a5cfc75d443388663b0c058819d1d9a1c3421a80b10a8e150422080310e8a10a469c4441887202c2219c0b1033a151c2a2854107820eac1e18ecd1d6e36442cb898d1cee1b142208433187d13962728ec126b6126c27b80ec81630ff4058819d148e10146e697271162211c5348dfe8a4b3b341cc8d908707054c6c840b18a4a291c0ce85a301622964a8e847508fa100478888171dca53e424c8581070610ac547d77909bd205e1c9868382a63692058c525148e02c4202819d0d0611f440b46838d06205e2008de08d07151c2a185450a821a0c4478895259a4b3c45e88e107a60f44b9885230016159c6ec877306ee2bbc6e846838b46151c2a1835f00060f4c6e488ad0f02238440b4525948e0ff40588405033a05dc20085250b462d0c52c8ddd1bc22ab46f28683151e2d16aca8db4955b15142a0870d0736131c5a78aac968711ecba145258a8615046e68ec31d9211e4b9388ad11c214940c18e9694f72dec1b84a4787fa0fac0588405033a375475d8a4708023bf2523c26508fa223c9668a7b1db228dc6cc815102a6291a53dca7b08fa099444788bd2e623bd43b9803f15de05dc77c888d1e021a0c6a44aefa9f212642c08e5514a922362a2854111192a3e4478895259e2384b9f88171b7a1dcc2454a7b8a861504132847d2da929a61388e9694b35c9c9658d58948f15142a085a3007e0d7c4478895259e2354b938e7f1df23b64388838f098d264e1c88bad2a3d23961c8834f116b4bdca8f488d8736264c1a740b1880a067411b821f08020fac1fe84b9016222346e68dc91b8a378414f96be911b00f447288b51dfa39344468ea891cb391475d8e97111b291c44648b584ca11f4447856d259e0a94b938e9e816336d46ff8df31bf6384c2d1808d08fa060c05848178a86150429145c18722547a1d9c7b50a8e067c0d687a90a822d0c9868d36833b387c2e08f4b033a36c41fe8ed507d63c242028deb2e4e4b3c4478e3f1e8e1a0c4548609146e3bc42008f3d11ca205c438839d1e3a06d4797419d8b823d2c1b28ed5116a387c52c8f090802101479e8deb2e4e4b3c447819d10e211dc78e83b31e5d29662e083eb1e95)))) (q (q (ReplayFast.packedGroup 6 0x28c1a985430a820bcc24785ab2d1a37946da842f1bb211c46f0855d0a62055466d8dc9053e3712179c0a30a86151434886a10d4637646e084710216378422e83e911820bcc6ea448f8146123c6f2849b87821ccc0aa810c891f1dcc1408de90b3e028c2a385430a8210bc6ec84711bc20fa42ae85310f1e37545738d330c6610a43308d150b12178c6b0442f850237a42cf94f91ba20e44a8f92cd111e239c17bc1531af10a0605185af05ee10bc3ca878d0f22378400484711bb250fc35094f9093637443ce83cf050237946dc859907221394b9a83eb1ba910be17b80a30b5e18ec6f284011bc211c46ec86a12a2653e438189931ba10bde05185af091e10bc051943f093237442a0863b2a26379439b82f709a60e44684442f891e028ca1f84991ba2150c2a087730f2a37840a985231af210bc46e448f814616bc2a385430a8a37645a2888f259a4b3c45e84552b1e115c2b585690d22370400683d103a60ac4a588f1706ee375430b86d90e5e1d943058dd085e722acb94419d99720d7205fce151baa0d3c4058de881630fa46ea8401069e37a2051c2f3014602fc058848f1bd206741fd83e71bc25c946ea42f3814602fc247819d1b6a13ac6bc83fb1bc211e417944eb817e123c05180b11bd2067401c83e707f637546f086030efa13ac1178dc8891f0ffc05141658a8e15140b240a3817e02c40ce8567014637347688dff091e20f4b9d448fa59e0fb40dad7291d75028e2478567036a02c40ce847d08ea2d0c79b8f111c2613d441e92cd259e28dcb948ee501463bf227ac6db1d51123e0da86370ace00ec27a80b107da123c79b834f1df9123e0ce85a306be225447080b10a86150424785230f023aba31bc1b5017e02c40ce8dcd1da21b047644567836a02fc058819d0ace37347688ec90c6e1b06b92868387da3aea31bc5671b2206d4764819d08f2054c7614567836a06742b3847d0d062d0a2dcc05b00b21b022b3c5b9036a02c431b8f371c2601041a785668c6f18dc3628e0f02a635f2362c0b1033a01042478dad02a63ca231bc0b1033a18dc6d68e1b02a23a4415195728c6f06742d1972f091e2ab446e88e100824b3c44a972906ae0e3c70b8d7d1c0e385470145b9833a06d405f8de108fa13d42b7c0411b69159e1f68efc891f168c24740a38756028a27ac19d0b4602fc0588de91bc2123e3b5972e8883026c04c8440885f4b3451b43b38a8e15142a0838f0992234446a92cd112a29ea1a7cb052e510bce0a98ddc836b02fc058840307d237a46ea86032e524b3c48680bf1b6a02fc0588de9033a5ce46e441adae8222a205fc19d069e167405f81ad007e5cb41af8a59112a2384b9781b51dea0fa478841b5817e06b401f819d069e16741af888f259a29641d985450a8206d41f4838b05e63be42ae8d3f0932054c76c8a371b310bce2ce8a5905e50e2e2a385411a1210ac67f42f3873a0e3c6cc8ed9008a040cb7141b5807e16741af889511c25cbc44c88471c2609c475441ad833a0d3c05f81b505e60fec1f38efd2e5e238c49688e112221df41c58d8b035a3c047038ef90462123c669438b85e606d405f834f033a0e2c77a97311182237cb9783fb1df90e2e1f382f3836a3aec05f834f016206742a382f31d921df4b9788e1122255a4722838b120e1f1c1ed8d2887175d341ed974485e713d40dac0bf033a0d3c2a395af115a2384b9781b51d92151c2a182f30a5610ac69142f38a8615046a385311aa21dfc74b41b587f6151cad788ad11c25cbc46197311e22384c2a395af1162211c40e803d04624ba4a8b829102fa34ba05fc34f033a151c17980bf036a2d0c76483e71c260e2c77e41b5817e0d3c0ce81b507f610bc27ac3e91d7510be2a386032b5e4b3c48683331d2d0e2ead788b1108e16741189736836b16742a3847b036a0fa477c92bd0efe3a920dac2331d4902fe0ce834f0b3a151c27a8567036a02fc1f48ebb257a08cc74b40bf8766159c0da855d033a0d3c2ce803f2e5a16b41c580bf0aba15bc76e85b90a76151c2a1854107d210bc2988ef516a22ee405792bc8b7315742a08d1b0726054c6ce438b8a8e0fa424c838a8b5b150c2a285411ab614c46aa44e58a8e1514abb40bf8766159c0da84f502260fa42ae856f001202fc272812701be27e427c85839c8614f2272c1530aba15bc0ce85ad09ca108421285828b5b15742a285410b5a135c3ee8d5a8b5b15042d685311196337a2d6c5430a82336c35d8d608b0705542a18541084e27e432f84f91a2a575c66d935b09ae5e146ab456f8a8e150c2a08d3b0a6234ca0dac4f505e606741a7859d07663b2401f972d1e221a0c0da803f2a3a0d6c77e888f01464b3451b8ee48acf0bcc0ce834f0efe159c75441b587260e7c7728f330d1a06d22b3c19d0ace157435a854109ae318a2b3c55d0a8a150462944f585e60d3c0ce84f50d7a0fec2a38e1325d220f496795af116913d61a7819d0b3a0bcc2a383fb07ce384c27a8efc85e706741a7859d0a8e1df423e847305e606b475f83e70717382c27a8ef485e711e423e877d0b3a151c76183e71c1e13d477c41ad869e06743be850d0b3a0ecc05481ad05e6151c1f394ef0af253e470184f51db10bce0588eb70146103a0d6c77d0a1a16741c58dff0efa08c401e87b50a8e067c0d685450ade3b340cc8e770546) (q (ReplayFast.packedGroup 6 0x3a9c6ad8379813e2eda197c19b0a8615046a385471a6615146aa80a329d61abc3da87b30f525e446b0832f0962135468a842d2d1e357a197c19b0a82150c2a28d55014653acbc88d610a8e34cc01780152b42228c1bc8ffd1a2a130c77c8f0d1cca5c9c183c32f0161066e05185470a861514215819b29d634acbc884d10276568499386fb086a14dc9b787c90da9066e21a819a83a70ac4bae419b814610ac0e986a1269a134409d819b0a5a29f436a87c926de14ac74041d3805e10ac29593ed2df256dc28183e50f821344993419b8de60c1a017c1d30856074c1f583e9005e028c1c382b307c2066ca2d975d07ca10c426d89c927f910c61f581d307c2066ca2d802f2eba0f941f48e8087cb028c35787af0a8e06940cf87a90a8a34845d38d31013e33aa1f0c5470a86241c53f823d19210e1e0e983e90146136c10486d485ef5be44ac41d387c20e1c051802d0886074c159966283a70f841c3802d08860bdc2a185410a8e34cc1f483eb03a6028c1f186d52c6e135c4c7963d09fe4a9a1f1c7df2b450f8617b8541070e151c2a18d3307d20fac1f18ab91a4a074c3d781a5033e1ea41be867b0cb6332c5d481cb113a34ea17bc541070e151c2a18d3307c20f8c55c81d305020d4c05182f709aa568408984ff292239e42d5836907910bde2a083870a8e150c69983eb07c234940e98d0305ee0554016966308850bde2a385411572028c22f94911a7239e426185ab1e523b8417b8f24870f028c1c383db29d50e1e20e81d32b420f6c20e83e903a60a042a18541085210b41ee8d5f288e150c2a08d151a8e2b9c1a980a30de639e46b081530b56178cbb08fe283a7150c2a285410f9e0f6c6aa409f864a57ca017c3e901463ff478b809f0562150c2a2813f0032074c0178507070e13d4687402f81463ff415886a30222151c2a0934d29d61bfc1ed8d03199a00bc2b841d3886a027c0518ffd1e2e04fc00c82b107ca1a8c9a694eb086213541f5814526c6074c3d78547034a067c3d485412e8a332c1f085270d8e34ec0e581230765149e05196bb0da910c60518ffd0d463c5c158813f00320f949a686ff28e50f962a185450a82141c1c3841d08620f92291c0a30b5e16ac7a0839f1b5904fe15886a3115d027e05183e91e2e0ac47fe85430a8a150409f8507013e148c00c8387085610741f2d4c31aa90e1e05185470a8615142a083e51a6634aca2b84cf1145027e05185470a8615142a0841f013e0f946998d2b158a515a09fc0a307d20ac408881d329d62b8427e83db07c6149c1b4927101463ff4351934d028a0e3415885470a82256409f84d1187d04fe09f8159070e284c398853e8a4f028c7fe86a3269a05141588ae101a9148e560830489eb1074a6142f7802a0a0401f839111190a060518281071a113417b44ebac361624ac0448f91fe127407642f7891e3b2400a8dff007a0bdc76884eb07d613d475d42f79bfe55d442288e305ee3a5a247c527002a0fa475d8a251bfd10ceb93884b2a2d0ece2a38541076610d42148ba88767151c2a08b9708562e72140c0150502028c21784330766148c2478dfe8a47151c2a185411a0214ac681448f891e087c0518281085e107475d85230a4f10047684523807a1ebc2a381a5033e1ea42d09729257a0e2c458881d108e545c0e581dc89e716ac27943b3802a028c140842f08660ecc207854709ef107461643b381460a042178dff007a123c0518281085e3b241d9821f09eb5c9c458881d0e163a5a247c0a3050210bc2a385411bfe13ac643842b18fd10ce0518015050210bc219848f1bfe13ae1168e96891f028c21783af1b22205c7478dfe8867028c217883d259e5c9c75d841d0a8e150421a8c3e885f0e8c226428181460a0475b83fd089a3bb41f383b907763b647748d952e4e22c442384331c050bde2a1854103061e0c293428185020bdc22e88a5108e10bc27b8ed088bb151c2a2816506e2364402780450b8510be14095751bfd0ece1f58eba85ef0a04766951f113e22acb938ebb05ee0fac76842f79d9a547c45288470b2a48dc6ff428181460ff422683e707720eec0d688a5113e211c45597271e02366478284331c0d06b6a8f81651b51005605180151b9a0ff42268de907ce0e341d183b91baa37446f281ad2e5102fe3b986d4802b00542a385450a820a046f08477017e37441c783b30f9a1584bb188d0817f00541408de108ee15142a080bf0f9a235444a8af91b6902fe00a847707360e746f28d790ade02fa140c02d002a0a046e882f7071a0e743708d7885ef00542a1854505ee37942cc842f11a2235496788bd112a11746ec846d06ba001422b445d81461a84acb8dd52e5210046f4442f85ee379405180150a8a150426484cd08da1c0c38a8dd91b8a53ac15985310da90bde1408dd105e7171c1d6952701450a0600a85470a8a0e3c1408d79008a0bcc46892cd2a3e0dc46f2804f0b850bce1408d7902a237140228015071e0d9c0518009096215142a084c9099a11b438187151bb23794a1f86a102262bac2d59491254e565caa18a43013a1fc2140c015071e00ec51b95e3114902c634d810b12b900566ee82f71bba028c00a863b1bca0a046f48e3f19e2223c6dc92cd259e28dcb948dd113ce375200ac77305e636d42a18541008256540588895002a3782179c2811bd2) (ReplayFast.packedGroup 6 0x24089803305ee0acc96e8a4300be24a2008c01501461a849a68095012e4a9a006c0110019018e20180148023005400481130092000404a80df00665d14031847708063b92006c01501461a849a6802d001253ac02484b1000200340d880970f1213e4361829305220acc10f92dd00be380c77284770ad9003605186a1254e4d32005d7dd25965ca2002c19f001a12c4002839d001606740088041002a0fb42028d99069e36b2008c009002a01240dc8001002a151c2a1854507da565444792cf117a115c008810507a600cc02f8ed8833b0054024800101463b746ce8f1500be2bdc0dc85ab001219ec5674005833e010400a81ad000a15142a0819c835b15142a0846d0359067e00685450a82385c705846d033e35f401d839d035b13242a1854511a2235445e889508aa15941ae419f8002380c00a804900be4fdc0dc8009084629ca006c001073600340cf8e031c160ebc236838a833f0104006839b0b3215142a0815106b6225446a84c9099a11b438a8e82801b0e6c2a28541001a36742368d7d033b32e457c400d873616642a2854100760674005c01508da001623b84031e2100060cf8001001a00141b380a30a8e15140d6838f03963c54350934d1c4a002c272837106de38ec02785b703ed002e005819e8397067c2e0800b835a0e3c0cf800d002a074c20183ed001506b60cf8001001a3c941c885c1259a383c4478e6e834b1014794419f800200341408ecd1d860e54120951e8003003414080011d8606d44548609033d000600a83ed0806074c0068001113e22ac005838f1e525ca477c400ba59a223c0d2800b1df1069644f88ab0a8e150cb9a856307a1002e7828efd0b3e11dc1ab4001802a0fb42eb800d0a8e150c2a28a3709ca072c1c7837106de002c000856106b6223c96783d31b320694717400d801a054c0d6400d801a0d541c980a3058a18ec3b980e9071a167c1af837709ca227c455972902a636621bbc1531b010d7e05187330b56388c2e48d990be619ac319435581460b14399800d071a16ac14081b51152182427293751c510b160068153058a0e441c98da8858b0a0429241ad850206b40e98ed0835b00341c981d31b59059600a84051e310036140800d035a36440b28241913e22ac0dac015080a0fb40da8ed0835b00341408015014610141f68ed11d765ca4454860909ca547c7148e231d990036006889f259a22ac4478e6f03a6386cb948e6f1c0e03a61f68014801b00542a3854506e2013c00683c305cd00362a3854506de16dc05181ad0782369a002c01507fe00340028ec3088a0d9c00a840301d202c445f86090706028c2a3854500aa0594a7f8377071a3b342db8da681d3005402480a30a8615142a08e571ffa3c5c18294c30a0e5be46aa400d800a0054051800d08d6090405883ff1d920cbc72b400d800a15142a0800d117e182446984e5050238a407484c885030ffc00a4241917e1824002801507fe067e2728e2901d2547c22e8ecc81d300541c6839701d23642006c005002a028c2a385430a8a115c22a8011001a15ac2b483771142227c46a88ab07b2131c1c6844d0d0500162a385430a8a0904236838f0502115c22a8005033d0a062a38545117e230c304889506de0dc42b08b7a84830054140847104820aae2018f2084830a0423882ab016222fc304824085570aac51b92cd111e38fc162432f8562580a162c0150806028c7998e690b561ccca5842ab82a600542018da485030aac44792cd05010aae2a185450556115c22a80050aca0d7a155c8bf0c120a0651b84e50b82072c120c15309ca28dc6c082411b520e440d64241814616ac1e0873326e9074e2028014839700546d08e351e4a06961e280e8833f00342b2974f06e1066e1e08733021900be2d787910c7a399a00ac02f05020d4c0e5840f0146066c19780150d424d340cf8009034a0b142a081d304825d741c38b6c84833ff41588e2509ae1b520e9c32f002a00bc14083530396103c27c80a30d424d340cf8423094603520e5c0a3065e0054350934d033e002416285af1536198437981cb0fd214020e5c0a3002a0b14bcf82b3065e00bc2008af10a11069608982aa833f0b140518015065e066c017828106a6151c2a08d251a7606943d3840f19da189cbcf819f024a2ea20cfc19f0f5209020d2c5410336151c692832f01461ebc0d2819f0f5214cc5d483870396074c665409f8a82151c69280a30d421abc3d781a5033e1ea40b7956f1752027c67642c581460054350934d065e066c017828106a6151c2a08763058a14c40d8840f0b5e1e44325863d0fc2002473c8495145e27641e7971d0cc2054c64984d51aba340a155c16f164e4a9a00ac02f03360cbc1bc828106a6028c00a95b70a06103c3dc87c32f222a4200ac32f005e4fb40cd8015050200fc3da87af0a8e150428684010a6214cc1c38baf076626945d48bc3172610b45df835508660c8c155435585020d54051832f005e4fb478b83431dea3c1472f846d01621a6c3148ef9118a20e431d85db1e010e1e19785310a1a066c05186af0f5e06940cf87a90a820e1c0c4882f12921e1c632438783361504612819b065e1504298832518c90de69f680a30d5e1ebc0d2819f0f5215142a08d3f19ee0e1c2d6853306f10e1e9f685410a8a33dc05186af0f5e06940cf87a92b6e))) (q (ReplayFast.packedGroup 6 0x132c1c9d197073e0e4c8d787e50219132e1c680711c950e4e0388393073e46846a491ae863f0c7c22144c995ba3d9a263c6c3047912ce1f383c889570f64392400d8846003208dc11b2c0108961128b7c805f26d43c884cb005d128e151898689430a444b440c181821fd43e2449f947205bc2b94495838624921e3c3c72af911762d08231051d115e3c880ec88ab00b412586a887e7171c1f944418e46186c0024433807e00ec0208f4e8863174c03489ea850350cc14081a887cb12ecb8743d982760bec97c8ac70cb109c6232942f109107d63448619046e07d413883d9268e19342d782b513f20c2452943d9a68e08dc016884d04e21a24133824b080a18640fa8a550c9a5ba42d7840107d635946c997791512266c221860d093e1a9c06a821b02f22d745e68b0d1816303c4b68c0684e308dc344861902ee372a025c7b9062900a602e8029008a4b6c025843107b1012e02e804525b605440a3802d0012007c49a819507c900a602e804525b6051c0048029009624d43c28095032d00a60a8814700ba09c401482d903e100a602e8045001200a41288a7280530114014812902a209c47219779067e1eec9c586fd26a509c602e804525b6054c0a88147005a00241828111138204544c586a709ce390c5729779067e598c3dd87b9141e119c5b584ab153a0f8413384b3047e494c872923523be41748a194a704e110c602e804525b605440a3802d154a09442e881f100c602541f2c6a70d520f86087823c87b30114004841707e2390c3c48490863300fc2cf88451082206c44b92ef06322484290958687a701343518305056214ecbbf43d19796110a1e7cc6b183e0b9460743b387ce109a1d2c02d00124b74993805f252a03da1cbc5ef09f50e56b1a897a8717256caf0438780b20a4a1c1c09500150de626b838486ef23ec68943719ec23d3c1178f5486df0164213435f8eae31d21aec21f14d629b41aac09929490d3e6e38266869b00b45864307a5e22712180d0a5235a46c4816818f23490856126821485e75f647fe42c5a51e5c3a155c4050f1a1e4414080ed0c0e192c54a866704a61e542df94bf07fa047c091802d2df218d401889988503049434e85af069a1b5a121c149028e052c01342418292007a000c0011ad5074e00087d0839700043ba41b580024c420d7c0010bf906b600092d2834b0004b0a419f800253920cec00128790596000883682af00040d7413d8002200a07fc001106903a600087b68163000449940a38002242a04fc0011201026e00088fc812f1a9c3a04063938214a2025c123139d00562d88ab6802329dc4cf400d8b9e0e12005c1490d8500162d584cb0929000600082f3001500060008e030002002c05180051dc21ccc1e0800d09423b92006c001002a002c1ff8eb70082001477081d31dda028c39985ab001a3b7435080e92eaa1b5c76c8773052254a41178e9a801b00040028ee1001600541ff8eb701461ccc2d58871111e22f405894b11cb5002e000801500160034000800b000a3b840aa8001001639ec7748097073e380caa780010016380c14f8e9a8017025c00280150022012c0058f25055600541f6809e8017012c008854700c6026c0058f331e2a11c407f813d1e02107461e413d812e11c401d806d01460c041a78e6d0a465de4a5840ff8016012c78a801100c63ccc23883ab0715002e03183ab0096004404b80150a8e0e7c27b809f1dfa002c2028f36813f0e7c01d85430a8a027c238893d111e226445e8815193e115a04fcef50016059204dc0630756012c0088097002a151c2a185451c2e382c709839f08e2012467f8aa11a0a341c1c0841d1565012e0088097000a15140258e0f013e385a025c0110136025c002854500963a1c746809f875612641cf8c308097004404b80050146044c6fe8f25073e03fcaa740118136028c2a28011009639dc04f8ebf093237f42ea84651c5204f472b82b9182d027e008804b013639dc6ff809f053e3a5a04fc0a30022012c00a80491d9a025c6ff85410ffa20f445e80b11cae0ac418296f91811026e04d81550021012e00a80a300960e94a02409b812e001400a81551e4a383c04d8f0d013e11c4155409f802a0014024839f25be087c0a4859129b2139c1218e34813700540518049056650fc0898b8124c604ec0c8800909ce0fb42744097800a025c04d81551b41026e04d80050002055c7704097800a025c74381531b11025e04b80050002028c04f8da11b2a35f40318da5033a211444b88711c0236720ceca1d053e363204fc097000a054c707809f1162211c50e80ff853e3a9204fc005002a0fb477c97290349026e04d8014812f00440a98001002a028c6ca80971b21004600280a31d8616cc0028001002a3b840088ec2813703fc65840978b6600461d18e4a800b001400880150012025c04d8191001e196a04dc005005a002400a80490962025c09a8011014627dc10f8063033e37fc04d83ed036a1014350934d29d6044c0ce8ebb259e3b442748033121a16843cf8381013d026e00a804901463afc0da88ad118602c41828e56812f005405180950136025c43592a71ffa50fc0d6840908823afc1838e56835b151c2a185450a821414695842b1aa9067e21780a28023000400a800d87fe3ada002c4b1000a0034008819d802a012405186a1269a) (q (ReplayFast.packedGroup 6 0x2e623c83fb207d02265de802919e643ca014c22f19c5008eb31884d005a110c19f87bd01120564022802306d24b6a011c33f0f7602240ac804504465de4b3185fb005208cc426802d08864d1c004841f07ce0f7c1f5841d07ba0fa41ed8a73292226e402e8023024a201499b8bab0daa575c1a7949508b62dfcb7082768047598c426802d08865de420e833f0f7652440114089909a598c0168443001204ec05c813507be022205cc84d2ef2048c011c8050045022609b813b036e598c426802d08860cfc3de8427071216042ba81b11bbe051c09c802904665de40048135011202e4011802702fa04946a1821f0dae0fec54482db1356283205cc13b100900a64269663005a110c19f87bd0f725de49a3800908060ffc20283ed063e0dbc0d881b7026e04ec0a381350172142410c83b1017600a401184bd1bbe22ec1d3964e86df0564173836980be0dba18fc0190e7508ce1c98028843300b410c8a7280475de4b3183690bf6008c014833f0f7a21349a3802d04ce4a54a52844301ca0ea41e8831f084e03bc1f389b920a62eac62b8ca3046649521d4c02d0dc20da601180268433110c1ef84268047000c0149663109a5de49a3802d04b217ec011920106d20134093964f141a38ac05b829f181632f410c8c0286d3008c0ac813724024ea419f87bb07525de4b3187bd109a4d1c01680090e7a49bc22183df01761a5c21381fb0712160453e94b715522b52011c33f2ef2598c2fd80290f7a21349a3802d00124a54011804506d25b8c0d9802d0886109c1f483db07ce2dac5d5417581be0eca014d663109a5de49a3802902ea17ec17891e0855f347c68c8ba11db634720bac33f0f762134bbc83e080530cfc3dd9663109a5de49a383a902ea00a40134175867e1eec1d497792cc621349a38175055e00a640282590bf600b4178840924aa08ec82f8c35186e10bc5a08b011656147c0e08657005110be95a943503062e0a204c02d08122cfc68c8d1d286a32d2204c02d186a30dc58994352e161dfc65b42af805a32345ac8c8b164a321c6448cd9156e147c95a877f2e1505d601692952ef2102419f87bb109a4d1c004821f171e05d4157867a82eb00b494a94a502f2049c0ba853d2dc6524440286cf20b91026bbc934708120cfc3dd9663109a5de49a3802d087200b41d4842e887332ec5978a4d149e331c5c28cc3198a0cb4a4f8c6f0dd20964657442f98761adc1958b9d16022e643d28b9f09765c2a204cef318190f8640283a982760e942564393867e1eec0918223023e04940168393050e2a7c0b68a43089e08340134393aef20cfc3dd8123044604949a3926d19a90c661d087a0861f00dc2ca8e2c86031a649b3416582ca21841234031805a08241fe844300624d1a17fc78d08ad0a3e21c83e084474804650933e84333034b8594350a710776040808302e107462df93950d4e114c127830f01a901c60a4821880531f6c9dd8556801b00b44cd4003800601c47d1884d0051000e0388fa322024294081800d2362168427291af03a20774111919700060b1c335868f108220fc97786c919fa179c8d28ca507d2107402f83ed235a284c816848d24fa0c6427e95d52241088e0388fa30206003418041dd80e23e8c081800d1a4d07460388fa3020600341dd8d270725000e85280711f46040c27291af001a46c48808003071a0eec1d7919704de4682001c0711f46040c0018267047e440427291af0b76429400691b10b42008c94a8045028e4b6c012804f052640b45158c72801b01c47d18365214a000c1f581f50d12101420091a52242099c816884d0446359caab828e8007000c1d491ac800701c47d181d129da46bc0069187046a448411d91b1214a087c3c189c5121a2454964884703ba000c50f82fd05fe455478b81d922750776852800d046a448411d91b1138a245442380711f4616848c3821f03ba0a4414c9155018604521d4c1d1081200320e8c00d046a448411d91b10c0a461c852821f232e132c0e88955085e36da0e8c0711f46003407e838d194e0b34652400d89d2133411b821f00e23e8c006838d09ea0ea451f400d89d2133411b81d100e23e8c27a805f09ee051c3538d4d01ee003227bc071008a3e8a27ac21f0602329451f44e980e213947d144cd80e23e8c26691af09cb0f14166c68d059913362eb823d043e01c47d18365080a10041f5902d234a0a3e8d791970b3246b4852828f0306461a265c041214910be14882990f064554b0191ac87270e3451f407180e246bc21784cb00da0e4c51f407180da0e4c2eb806d1cb2087c2668071236113361fe806d004e465c1cf821f147d132e036897280e328fc8d78027043e3e8c8528071074622dc8d0430187f60f9c1ff830080e3189c0388e4b07f60f9c180442f80e21a341dc85fb0bee171422687e90e850e4e266842f09ca34d421784e50cd646bc8d9859707263e8c1f391a5099640b401b8027043e4bec489881b2a2e461c1fd8183235910be1c98fa3235e0e6421791a089cb0e4c27283fd236113968d791b30b2e1d141c9802d099640b41f391a5071a009c10f83fb235a1df495e84110886082468b44cd872600b4265902d071a009c10f807107f60f9c1fe91ad234a46c434685fb0bee1bc422691b329ae16743be844308224af21c9c38d07263e8a265c38d1f46) (ReplayFast.packedGroup 6 0x90c08f81232df252548a78c0d0a2a01ac53f8a6b0042393c04b870f1e2600a492d406b9bee0d7a010c16f0322064c008800b003e090c092811f02465be453f80970b0e5ddc2508515026d00469a3800b803e0bbc010800b02da0d3a005c33d004214d417782fb02a2055400f8243024a047c09196f9001200440c0800b139e3b2c55d816b2d161e5c14096550a7e19a45229327012e29fc723806908a2187c6418c8518f2321c6458953190100461778125005a0cf4010853505f605440aa801f0486047c09196f9001206cc01280df042a01ac0ca8b87124e5a2c3cb8281001e19a452284af07920e4c008406b836614ec0cb4021867a0bbc17d8155003e090c092811f02465be4035802501c654140ac8a7f004105660d9825512de0a5a071c025036649c41c180e30e72163416a825a81c754046b48a7715ea540436a815880d70bec09286d5067a0bbc0aa801f0486047cb7c818100160ef4765816f292a01ac6cb849f14fe094c5bb82190a9e222c9298d631bc501ae12183bd024a002c17d82ef003e1c840a88243024600b400489cf00d60bbc1de818102de05ac19e82fb02aa047cb7c80970a9a35d42c3862104be153c67c80e302370ec4221401f803e090c08f81230c32025a00fc243023e048c004801f067a046c1558689152a00941208ecb0f3607bc323858a8237007c08d9779024a0bbc010c7391ad1007e00f802082370f7c08d801f8486049401680092ef24d1c09f96630cfa007c4cd8081004d0f7e08d8313805a164a08dc1232e06008454b815102aa5de41218125023e048cb7c825f004a17ec0c0800b1d960c4c0b78a9d04025b84619850f18690086bbc8243023e048cb7c802d0012008c9a3813f2cc60cfc26f8025003e29543dd8999254e008408d84312c710da61b482de87bb21b492e43d3883a103a1e8d1bb13a6000a1dfc0292d0d0ece2d08e528763050c6f6402b803200aa10ac09d0429040e081970c86f319fc30e43778366360a1b7c1b314510c6e93b8a1685d30efca6342d98c7a3442157c22910310a5e4fd80d484c305e428541cb8cde072a12ecaa303b1086e004867a83fb04e416c41dd86ee283209ec2af167d03861bc84ee817b25fc2518297200d02460488c6301c2024463180bd0876319a05ec09118c6082463580bd17c210f42158b212f96310a05ec13d18d6024463187ed005a5be41318b2116e2319c0df87d3278a30341958c4f2dfe16f405e8c2918be0964bae8179109a513c9578181094a1094b1f413d8122082463140e1adf22dc2048c10717c202442a880e1142a31ac5b8813d18ce10fc59081c59306527c0d1897511d504f60708c6b01222dc408383a917c1041e048855101c228546358b71020e30a41318c67027a0984590413d8ea6058419293d11bb602a4313924525d9041e12c8bf7043e02442a880e1142a28044fe826116420dbc1318c6681c300b459080e1020e2f843b2813d18ce28044fe825917ee1ba49d0850d2cc9041e0488b71076604f4633809116e200b4590810727d503860488b710382313c28e8c29027a319c0168b21274223ac971961d01c1059e0ee931a827b098c21f8b2101222dc45f080af085a310ca26882125c60ec462f82e9020f0c9c070ce43181902460488c6703fa598a048c02d020e31ac29d8281268e1f8c335809117c2099c29a8c5f01c205ac0b6819101da0c6c54e40ed849e086c3b080ec81c327fc0c080e10481041e0488be1020e2fdc12e8b21189e146cb1183d0820f02445f0863125b230a4083802d1641041e32b81c52fc202a42869336812305f450089fd043e0f4c63587d504c6319c130825916422fdc0e1833b019a195c4678c5f0a22534443d89612af25f8447486e9006e165404892eb11ae30a4989824902ce581c046881900a604f408387f687a709643f1922287a30494606431b8a1e313a0fec1fd04c6097c21f8b2105ea0bbc627898918be143c1e841fd84c6097c5fb8be1185207f43f582f505de303460e831b04d60f4c34085e522b644640a7854c87a715446a043d184c62f8412f855107a231ac0e18c4f05ea0bbc60695ef13120ca462f87511a8252321e8c7df0a761904a16826304be208c5f08a71135d0ece28e8c4e8763190429883e287530cb40e0851f0c621c143d697a2874f0f1401343718132590203dc37100f608c41168fba87275be4402438980860d542dc803286df1ba49d04369a6e61be45614297852e3fc21a7d7971ffa4d2a002c67f0009036623c80d8863f10cc7458f6b006e3fda17cc98b0cf505d6004817508850b6e342872684ef1bd43b64233aba6045a113c09b11d1088652090111fe6088481342238aba000a10cc61518e10806b6b8227044208b480e415997765bfc17c413f805a1aa209bd1e9217208c481f403380124d8404c8191138200cc4f7824d006902e61e9813e808f0eec02340598d4e08f2023d4fd008e5c0ca76805907fe00b40a9815113e61d1409b8129056a0fec2408269089e2dc45908c4f18d606fc05c85210cca2f844b88c28817302bc05c892e826f0484088976e80b353f402382010af253b496d805902a2054c0928bc113e61d14bb740b9826e3fd4a7e9041204e1c5425890450e8a02e43084137878a04d60a9802281730a448208ff5261240d405c90270d5e12c43a289d5189d))))) (q (q (q (ReplayFast.packedGroup 6 0x4a0418a81b3082d07ce21b873e8037054400d406b8cfe2af200dc04904be10dc13187eb05ea0bec026868900d6006c5e6406b94fe01c42bf95f728ae16d47198e4e80370bec21b825f05de002c17a8155009a1a2400d82630fd65e0c340896f00d610ec55b406b9cfa2f4c3ad806b2c9d05ee12f87eb05de002c0bd41eda5fa4a1c9ed81ed114507be33080ee813b1fa404e40858fd202120f5c0fd06a9071606786550929065e00589cc82df2a1433c8b9a8127002ca3b40218042002c5b74021989a00b458f81bf032e3154bbc8091096e0084613816f18c2147442b88eb25c6024c6df81eb181500860b79779012231340f78c0b0d76065c62a84b7005a2c7c0df8c610a96147442b802111da23ac17288c9122e306c23f97d9088a111c6348c5d038a22420f7c19718aa31347218c6902de31844d48c5d012e25aa0e2d3ed0f5a0f2c1ed94991881065e0b7802d163e06fc6268c610a3a065c63481ef1816071406380910a96215c35d88ed126e1f8cbec833f18360b8ca6940c789ae1bcc06341ef832e07ae7218c68832f065c60582f518c200b458f8197038a2d1c6df8c2711d222cc605813b001207ac222833f0f761ee4257836703262f7c12c935517ea4fc462083810cf507ae5a388ed1192313428e977901221ad423f41c598c2313425f84c1186e0f64048419798c21f54626851d027600b458f81bf0656065c048979108be11141b381c5097e30dc97c8c41019e36eca4f87ad11d6245c1ac41c5968e231c5a94197989a1af4195851d005a2c7c0df896310ae59b426082e511da23ac3a7878b183621bc97186ff05522bb40c641938a3e07120b7d77902de4f14605416fa89e05bc6138291012200b458f81bf189a1aec1048c690daa0cac4a5852118ba47acbae81790ede0fa4a07416f8122513c60d82a7041231a202cc5190102051c33d84e700b1047e32a87db2931019e2d580670d9a047a0b5c587050a08720a6c14d2949057e310895682bb11bc56f415983fa53a2051c753267e4dcc36e826910fe028a09fc1610ea606d208bc7e92265040606a81171531016e0a9805b29da054409b405ba4320564021805b24b20e6c1c79261020248ba02dc15901fa43dc90c967b043e04fc173929500b60e1a0acd21921ee49640ac92610736393cb3d4159859a04fe09f8151237d04fe1718153078a04de1e88745012104a62d096b482470a446c2411f8e6629f444d411b8b8e4e0a087c4d508c903b6088800b0251038e3a28c0c818f117c1ec82fb07490276377874680d308cc4a3401d80d214c40168b0900d213845ac8bdd038226cc4db850d17c61f54a4f88ed11d223ac47788c911664b8c48b928d013a2f34195882b02ba2f445eb88910d7a06243d6801d2a7e068c0af80ad01ea031c5ea8261085211145e98b53073a120a063c4191b765c7c02a946a813b2f5c5ac8bdd17c601a417a9779027e024435a84c10d3e2f440bc95c7049a4a9c04bc3e92eb501a66b9850d17ba14f45eb806917be4e8447689372ef202442608e43268e2f3417182ef0d762f3c37292a880d32d6429e8bd70c822f6c5ee850d00d22d645eb81630382097c03594af270220a404888d70956298c5ec406b9c860284bbc87652f2e5f64a2b943b197e5882034c1c10f461eac3ae855917a223b4bcb89370d5e5f6472197791bee024426087d8809700b40a489f6805336cc777870d114e3ef2010c4bb29824dac6fa401f81da095a008d6f92d3d002eb7c802d024a048c00580112ef2098c00f810f2e060dec9a38259067e008c36a823b0f7a137c5649495080251046a19271005201a4077401f803e030c005401f803e49c429981250022007c005823d2506161c561802d0012047c0d9809d2ef2515c310857f024600940db87cb01be3bec010935b00964d1c19f93731486453c3dd84b117f6301c6078bfd180612bc3758c04809700240aa82ef067a26741e6401f80160964092800b003e06c4263802d0012048c00f878502de05ac0c98011024a00846c994950016098cbbc96f9046a593456694190b0e515c411802902a20cf418d8cf90702046a014d14f0a2a38cc5fd91b900ca0ae488b401f802204940108d93292a002cbbc821f2df20fc40c092a713f24d1c01186d5071a453c6f1801e8043002c008811f02460494061823d04b200a464a8021043900a62bf81f305de17ac95f402184161a9c09c8a38803f38cc0144011805a002408f812302da007c0c080df029205440aa800b28ca0494b7c82ef04c61ce41068d9f16fe00441fd97b48023002c092801f05de1ce4091811f02da5194008826300425be411b97790eca1b540a48d9f02aa1f042568a3902a2087c2fd838d1c66034c014d0eb1fc2496416b911280430bbc004818101be0c5494085792c4a0cf425a401f801605b4a329779043e047c09181252df200249a3833f0daa1eec3dc926f00960c5c32d8a4313be2dfc11b804f001e1efc25880c70a1a1db41389639071a38cc1fd802d012209ec79f80b71c56154c0e188ef251a03d4aa58749219d0046005816d023e048c09280252be24e7443587691ce9002e08f81230486002c00883bd004a04fa008c243023e048c00880d5004a002c09f40118016048c0048785027e0cfc3dd801103d64cfa008c011024a5de436a800b2cc605bc0c88193003e) (ReplayFast.packedGroup 6 0x47540c790ba80670d4c85d91e7091a017c4f697c300de593a007c0f705c6013c8f6803307fe472485d800f150e018420191e7091a017c4f697c300df38044f2406187fe47247dc941f23c1013e07b90bb009e0e341fe91c9080a0184b3d404f880a42ec52d91c90b4e0d0c7dc8039038e4104030883b108a225c02780f913ca0fac8ea808f132e356403787ff080204148f397c31bfa27b207cca5b2cf64722027d0bb14b647242d38061208220ec4228897009d03de07b90bb01f2087c0a98047008a040c4dc800b23925ae41488295022a457a07cc0a5006503de0a991e1008e472420091e7080a11dc030848d217503ae1fe91ec80bf42ecb3d805f2a9d013e85d85a723c2410402791e708ee3562027c0612176169c820883b107a4b3c8f0801f23161a24027915f052a038c3ca85af01d62a0c89640e3856a27cc07140eb87ea47546ac951908da1384a7591da80c3007c03040a581fa06e204cd0bb043e123423b815323c101860fa820080bf0184543404f822209a485d804f0092065419791ef0b4a498c016829107ee4d7c20691d5225a47b43078a87264a075c41e884125924b3c97788db26425464a9686390cba243c72e8880809f4104019801f080e462c8e4804f217600f402f91ef0b4a007c8c582a303b620f49678407239211d48ed978b2cc24754270951903ea44b202fc0eb065e00ca027d0bb091a55cc15191ef01d60cbc0444033a08242ec8f680890066013c89680a507ce472466082070132017c0a989b880bf00241f4805f01ee5f0a04cc9e52c9e0fa48f397c31c0227b2027ce0907ce4722019d57510824bbc422881b107a4b3c2d0803d23aa063c04786032b66545cad792fb0c725c7c0df81630caa062441692a4801f42ec11a81f31f7200e401683ff03ea4d8401991c923da064402787bf001e44244f2967b217616848c5806103b6026441e915f2542219c15c81e503d208fc17e9500813342ec10f85a1077e07cc7dc803903b620f4950802d043e026402489c126c2064400787bf23a24424aaf823f0d5101861df80992176087c1488049005e462c14a82a322be47bc4e0836f1ffa050407c829305e64e5403082772a8100ce024803284c7002c9b0425f860e248212dc19f11d106e600581b92949095e022830484ab0bec426408b8ea6022a0b2c33b02c906d606680b1036a219415f893084872ccc51d8bde839f007c0e74241803e07d2094c5a50251027e372809e846700b4ad7836d25f5087611884a684334aec404420f97122862106c1ff1869082e5ee863118c907fe2f180908173013405c41f381fa0e220e8c95904a207c20e7caaf004d06ee02680ec82d705ac107828c83570b4419e830c835326d42d784ea8337063c505417baef21b52097d43f08ca0ad203ac15710c60922002d779000a390c03a410d8e6a1a345244005801216ac53e9583000a17d2039c7930da9019e32b87d70ced015e0bd821f03523e6c0978f53007e019c20083e91f523e7c2cf808f0c06015c1c684350fce01cc4aa888f02fa1dcc664405780ce10047d4819b035204bc7a9810d00ad019e0cd800303523e6c0978f53007e05ec10f8fa508ee019c7d48aaf07d604347cf834b11323e6440e870a80cf066c00181a91f363e9423b812f1ea600fc2d586271242103c447868d00ce4b24966838d075a10a47ce800903564d9c7bc89a70ff23e84243943e835705ec10f85ed0e5a11041bc92c31ef608fc71c41a987721132097cf9b080a100c1f68fa91f4a3e7c2cf812f02f7126c013412f846a3e647bd87831b46106c0ff8f88821b13cc40340678b560f9c03388070b8e598c2fb40678d1a019c1f58fa880cf3e6c3f3888f259a16ac4de8f79021a259c2fb87330376171c0018f9d134e1fe47d0848709fa5a8a02bc3e91f3e1a342d589bd1ef207247cd87e7111e4b3c047971f2b5e180c44992ef11322074966859f007e0d0c6c3810d12ce019c2fb81bb004e16dc2e3874b043e23dc7ce80732b6633f478184150826015c3fc8163037e1f4c3f7812f0dce06d20a7d6bb01bb007c9a340718f461eb433b406b847a099a025c00b1a5d00be005804a803f007c0aa8a34803f0c4c00f8689005a110c1f582ef1d71007e25c802d0d120cf4133800908020ff41f58daf088618340728d670cce1864017814f01aa1a9c0e8815f003e12743958a5505de33e2017c02d0d12100413383fd1b5e110c6b386190cce0fac306800902ee122c0178ae301b900a657d8b1d0a3e2c8a00fc647005e073c0d48ae3003d0016345800480371a240058263005a05244fb815502a20bd421b87eb05de0bec038801b00d63ff42268a7f0daa4dec5da80a12c9d006e005826305ea00b40a489f700e229fc5ac815502a210dc12f87eb05de0bec0f9820b19d2006c943830d02f62f345018e7d19163234195802880370bd4131801b001600b40a489f700e229fc0f9820b05f60bbc3f5843702a206ac0aa8009179a0834940949502221294424876928761aac32f967d0af9083673e809117a61c341d08d7b1f79082e17a8263001600b40a489f700e229fc0aa8151086e0bbc17d8bcd04165e5c240949507f639f46968a2d073a2f4a105cbcd012205bcadf8be2835715fc2bb85871b1e4a045e681ab169101c6005826302920bd400d825f05de01c42a685870c42)) (q (ReplayFast.packedGroup 6 0x30041a68e95181100c603b8aaf0062007c1d3407780621a242fd80310b521a2403b801f192e0212018c351003e07d42028aaf00ee007c3a28031229e339406e80e3181a002c5ba8e31045a0d2a03bc01f00462abc06e867c806300c4088828b2ca60a1c3448077155e29540b3c40115c501de2bc8581003e0d54013931b046e01da018c35f155e1a2400f92010272020c0888a950852009406a816700622954146436d803e21321afc355240109d600f827486bb1a2414243598cc62a521aac15306a3007c011434f8bc659e216ac3db05a90d2e50d8e2714790d067918cd724ba1c4492741a98d1206a2155c94d0346299a02fc05f187509f61f58eb881cb007c31f8649055209f415540558cce039402a4013802642ba07fc00b16e502fe19d80cd01fd026626081b8805b00b405f400980120262197c0091e6101560168054848700b4121416b801205aa09ec02d027901660048058813b002404e4085801202120b3c00902cd01ae016806a805300b4014414d805a0532034c02d00d1040600481008637002470242f980120be218ac02d06e105d60168174818300b4060431380121ca2186c02d06b903be01680ee860f00b44f143058012398a16cc00905b105c6004817085ff00242c742f38012118a173c00918d90b5e0168b3685ab002455940df8012037a168c0091cf10b1e01686ce857f00b471542b9805a27da159c02d14650aae0048a5c818b00b406242a9801220c2153c009101d0a5e0048788852700b4b6d40e7805a039a142c02d08850a060168b3484ef00b45974271805a2cb2133c02d166109960168b1884c700b4585425f805a2c3a119c02d15f508060168b2883e700b459d41ef805a2cf20f4c02d162107960168b1483b700b458941d7805a2c0a0eac02d162d06e60168b4c832b00b45a54191805a2ce20c7c02d163906260168afc828300b4591411d805a2d5a083c02d15fd04160168b06820700b45aa40f9805a2c6a075c689136a0fac28140bf8012047435680df03dd02662d794a30cc20bfa049c113032d01860308fad01260ff47dd409380c23eb41f38fb101323d540498fb7031e3da2049c06107f63eb203fc603111e224c96792ef07ae3c0c270849280c33da404c806100f6090424b406186a602647aa807f001e03ac4228847112e59ec4f2964f01263edc20083e90aba3eec0308fb0812702647aa82652e46024a04ccf69080a3eec04c82351efa100c7db83ff1f5a040c7de83ed1f6201fc05f847708e23ed47d994eb022637f427080f912bd02fe7b484051f76026411a8f7d08063edc1ff8fad02063ef4020821f2ef215b405f825e820701043be847d04bd02fe14880be8133002c17083ff1f5a01fc0078f690b360104081835b1132211c0178098820701fc1ff964f01b3002c17040939f7a38047d9407f81b20b341dc8fad07823ed40868fbd08f6007c7dd807f071a3da401692df043e024c54040d9859a0f041dc83ad01b23da203fc2cd07720f041d68f6900fe03667cc810301b101febbc8f55059a0ee47d6838d1ed2007c086868d1f7601ec7de87e72d72223c14e85f1259201fc7c541039f5a3ed442a8a7880ff0ab456182fd2b5601fc7be40fd86864d943f340f99f5e0ffc1a840eb8b363a3c41d8f5481b300147de40999f32002c4b98f69058e3eb40268099058e3eb430981d51f7600f42058f5481330a4414a92af1f1501be4ac85852581017e0168b1316c630d40c98bd28037006cb3140558d1210ac077404f805a013c324864b0c7e100412c8aaf0d12008400f8627109a01545f58b13186a30ec32b97e1156a146c28894411891015600f884d155e1a24010862700120154037805f17e6319406687d32dde539cbbc80231422247448f809103fe12c460c8937001e19c40e982c10eee1c5a02fc1c300bd01be00f884d0d12008431387b10cae2fcc5fc95e9012207fc2628a211afe003a02ac68900422c2c32b805480bf1a2401096812ef2041a02ac6890042189c58e8b230fb619d449188f1293e049457d404f803e00b40fa801f0d12213401384b104ce00843138d67009e125c100844907fa0fe4553404f96122f5474a8bdc809708bc116904e8027004c1fe90bc8027012c00990b7008e3da4026844d2e0e003c1d083fb217e189c85c848101b1012e1fd80471ed20ffc7fa80370772003c00990b70b2a0e8c858894f2136015485c8627096642cc02590bf1dde120423c877d2ef2354a025cff5011e011c7b48037002642dc05c82b32122012c04c90b48027004c1ff8ff480274e7c00780a9008e3da401683fd07ce0edc1fd90bd216642e42ca86031b5638f42bc90bf09021df40098d0d009e11cc85a81132882119a009c399216253e485a956708e61a4c45680131256177435f404f8efa180c0478ba31682343405785172efa0fba019c4371529003e0758fb900de02a4007918b003e47b41df90bb0066479c02791c92aba017c423964f0aba0fa403091d481ef00fc2cf808f2e3e545cad992fb1e061d440df8163068100ce286804f239201bc054800f2316007c8f683bf006603ae00781512315026623587fa80df410403783ff239101be0168263001e462c00f91ed08062a1c8f3800f2316007c8f6802f013200ca030c59f113222c448a87e7071a08ca027c0eb07fe0fec8f3904107ce) (q (ReplayFast.packedGroup 6 0xc1fd83ff07ce0244555834b03360d02024c00902a600241b283bb089a53b409b400980123e6c02483fd1f5101267b3862700123e6c6a280571ea600f4024806101720fec1f38f891f4a3e7c14c9550809300247cd804d1f56362c02480611f4e015c7a986271a8a3cd442092ef00123e6c2d0877f07ce1e7c7cf405780120ffc7cd4049852203b403a400980923ea420080091f5601247d48fa508fa015c14884051ece038c2b6405780ae01241438fa880af012406e8fa8801301247d4840500123d9c14880571f4e01247d4800d031603dc7d2954f0736088a07bc00901ee01247d485af001a11dc23880031f4204bc267951283173d4c7b380491f520034b7c84011f4a01840c1822d0c962d62004c0f700923ea42d7803105fe1004bbc8fa5001211c43508fa081ef03dc7d2804908023ea207bc0f7009210147d440f780923ea412080571f4e16647a98d591132207401f80611ae23dea024c04901ee3e943138f6714de073c23e81bc80933d9c030822f091a3d9c030822f009203dc7d2835308fa11dc23881ed1f56000c7d080571c02044c0c580c3258e5ae207bc40303ea0fa47cf81f11f5611ec0018f531ece03dcaba41f5880607c47d58f531ca2224c1f492ef1f3e180c199806083e31abc20181ce81ef21049778845103620f4967862714de3d4c7b380f70aba08720e7c3531ea63d9cb318fab00ae55d41038fa7004220f41c681ff03160e6c96781cf00060a142ae84da837b06f42b641ed81b2009a0e7c411083a56bc7cf41bd854a01820dbcd7b00c106a6028805329890656029803682ef04b427840378c0a023401b807909e2203440892c911ee0abc1398a1e82e750c4acf87b1110505c6bbc8c0c82cf02fc47a414592b207c434a82510af5050e3748558813b1f0c04e4085872209ba004c0090109022e192808a827b1c3418c411b82ce5e5a039c72f00e5015e086805681cb0394ad3411781de208a02dc05b1fd50406148803081df0db400640e5adf20032070c4dd01c1037e0e4830e814f08ac1e3409f82aa453a04ec7c1072d01d657484c880ab08a4102404f886a0032016d323037900ae19c809e804b0cec16082c300e900363448025001a16a41f98025013a135c04e800d0b521a2406e802500562de431f82d1003e26f4a178a83000a0a2cb1c402b801a009406e81f4801b00b4344800d050a0d5406e8241080a0ff4200802b004a06540b9809d156a2dac6ae84990702049c16a402d804a00ac10f80dd0352007c04e8117001a1a24142802b043e0274016838100aa2a5a016c025001a1a2414281730242049c06f89f9005a027409d802b043e03740d48a55020205c402796e1080a10040158025096206543139679060e4192027c00d06aa101400f802b01ba090411083fd0802087c0ca8ccf04f2013c2f1870f171e47aa027c19501ba1a2409e8b8d073e471a016c6890041003601580dd0d12087c012800d013900ae01280dd013a1a240158aaf001b134c0d4800c80570d540b98689005608ec0278285013a18fc32482d102e61a2400f827d01ca05145b285d3095e049c016402b804a027426b819516b200ac0e081bf040100ae06e8195140e1a245ef8627005632046438c8b191a1ad4107402b804a03740d48195140e12c43448627005632644be8ca919561ad4200925c80572f7c0ff9678804b02743448025028a00ac05382370c7e1924077800505163b3c17940ef814e08ec0158355013a00940a28143036e05cc344804f03ee174c2e680ee814f09d4015c0dd0d122abc04e8025028a06dc00f802b150619341ac802680572abc0bb402582362abc0ca82b901ba046c04e802506fa00ac0b9821b003e0fac1d780a680572abc34481771505009606e868902362abc52a809d032a05cc25481cf155e1a240908127065e4d6c15c8a95004a1a9c01541cf839e046e04e811b2e3a12b437b82a904e9046e1aa801f0236009c00f863f0c9207b208dc28d02360d540b9828904e90a36344801f051a3b3c3a2428b81ba214c145428d813a1bcc00f80050fd21d1a144c23b009d06560928173813a021414387e302e6192c344828900aa2a520b9c37f08420b6204ec0dd013a0a1a075c2c51d59027606e8689003e027452a8aaf0519027606e809d155e03ac0d4868909ba0032075c09d01d603743448aaf2dd25de44d840eb82e602740758461003e2abc06e80eb0d1210041fe83030042002c3a28b6b06822ec46a9819519363b6c6a7417381ba16bcbbc86d0813b03ac23080dd003e0d540b980050b5e1b44547809d0c7e009a0b9ca8f07fa5de440280dd052203ac005853d16d60c0c1ae40eb803e4d1c1a8801f01d60d54547802681d70d44200868907d603ac52a817706bd03ae3448a55003e0b6c075800d13d256a2075c6892dd2295415381732aa603aa1afd6dd2b510d7632190e486a32abc00f828d951e008a145c01f056a0a1e143828988520212143c4012ef21b54005868906da17ec00f8e330c8a337465e925c80bf002c02f41f5955e0b6a042c01f109a021414380dd05161a2452a8031003e0a140fa800d078227a4352828885171a244da85af0062586c2c486d2850f2abc344836d0509038e0fa8220810b0db41ae8031010a2abc06e81a8810b00c425886890c4e008404284d900ed021600f914e80ef) (ReplayFast.packedGroup 6 0x1c7c708807717ca17642ef86b113424c4a0dac201181e09640da420180ae2f320ffc6010ea21d5440041b58dca0adc3818c090382008428e930f11d6245c02b8dd701160afc5fe8be51386271c37441579812130437287030382008428e930f11da24dc0ab86b5020238820abcc0900421f6c0ab941d05c64d1c60741578e06040202bc0212ef23034604834d0016015c258820107160d346048057096206d4005820101d6032c0ab862f2a96002c1a681ff040302bc5ae41ff98120d3402b84b12e1e23bc9468157036a03aca2680c9000e01e4406836b259e20fc1ea969103fe3fdc1f38ffa83ff0ffc1f690c280af002c1a681572ef230340da862b0c5e302400682012e1e23bc9468189071603aca2680070192032c49780572a9601e40ff95591019015e10f805683ff0fb48fe4189815224ba0abc1572ef230346048203001606240e081ff01f5080e60481572ef2303426285e3038607fc0b941b5836a0806bbc8af4836b06d40fbc42900ed06d60fb850d181200340da977909021abc100810104ee1abc6068c092e16130452f4201aef230342f184c50ce6247449b871d03ff0b8c9a341b5836a30241408c3b2ef230342f184c51ad907debbc81f718120d3408092b483ef30241a697e10caa07d62148c00839f13141a7415782ae0d320dac1b50ee6055a0dacc090752002c0c4415780162d746048edb181d04fe3a98161066e04fc16182bd02ae587a09fc753066e02c409f8885057639aa0cbc03d001104fe0df813e81db08fc03740bd9ffa14bc252406b803e359c035406982a2055412c96f9278a25643f6855f05f6052410f87ed041214ac21a842b0ee20b3403485cf070a073c61d8d0b1d3a3b9c5ff4093a6b653ac3af8798807f2b640298a26804b195c066833b004a06d201ec04f007e0e34036803d009242ac0cb92de807f0f0c027819700160124001806d007a0e342cf80bd06ae03b444788bd075e427c12b908f09da428c01f8092832f002c18640ed832e01b401e838d0b3e01241ab889325de2254495888f117a02f48568081008a0f0c0018f030c7242842b582f906261afc07690a31556423ca7b8489076a427a0cbc0bd215a1dfc84d40bd871a013c036803d009202040a381f504260e34027806d007a0124040814703ea065c02280ed004202f42c8821f229e5ae205ec38d009201b401e81f7040e02f20fbcaf9112a24ac44c884728964ba43189021134640ca0fac2910436512c27386a714c901260fa803f852201b401e804f071a020400582f9028e086c02c830d09ce1a9c01f96b900de41e48558049214107d603683c3008a00f4001846d071a03b404990a322a6065c0fa902b0b22087cb5c8299230907d68a98905230907c63eb81c50e2a39820d2c6b5034907b60108d291aa227740dc41e7987618c401041cf87f6187a0d4c1a900b906560ca8248817f1b94af088ed10e6070c1728173059e09b42ec81e680a31f6cbc788ef123e4a34474887d25d623d40b185130386195c06680bf04924c4c81c897929ce579402885bb0b2a00da0e3c429187d06f60ff80208337180c781821912a9006e00d824280d7006c035402180360082034c01b00d1062e00d8bde82eb006c0ba418380360bc20bfc01b1b9d056e00d854a82b3006c3d2413780365b82091c01b19b1044e00d89648203006c65e40f7803617c2071c01b0509037600d8b8a8177006c67040b980362f1a05ac01b1789029e3bf800e811f2d6418e832b18fa5e5c656408daf2e1f8c17785e480fb006c18040658532019203ac013219e1dfc866405d819603d202bc31514ed012e0258ff680ab0fa403e4049847e0dd201fc03f151500f600484e50092002402a803d014a40a201ec0550092002405c919d00ea427479c80a9007a015c22a911f00ba1154046405780ae002402480b9233a464c301805500ea427479c90ff107611746b98aed107a06fc33592a1259e2a54ad7823f2abe4ec2046c0b9233a447c302909d205200f403a8f39152a19ac05383b3044a2434964932d063a460a037c01b1529017611f88f30c0a023411f82032592243442c881b016a561c195918280af01241f6902923060fa48cc818301c5015600480450092427479c80750172467402a817d017640a406e815307d2000c8c1823d02fe015c02e824b194253a40ac8059050601ba02bc0492052464c047800901724674301834700ea427479c919b038e43fc2dd883b02b61d9c576883d0fa64b3496788f72b5e1fcc34880cf25ea4ec4270935b2886015a06ed09d1e7201d405c919d017640a48cc8183230502ee11a911f23060fb4201919323321e0c2718da3083625dc8ca915105fa138408995110d5a02eca17846880ab012400480dd2052100c8c18235223e02e48ce8075213a3ce48cd919900aa454405d90ff0b760fb48c1919d23321e0c84e9193068e1e7c20d9349122a0bf43488f17108e048c89d40bb8086017405d89c081bb012400480dd2332460c071c049001202e48ce8783213a01d479c883b1086222419a833115960a6417e8f1722a1037605c919d213a0fa422e9192817301d484e919b080a090488f80b902a6040205cd0291e6a211440d803d080246646b8918280eb01d420280e280eb42748ce822f2305015e4d39194809300240a98009009253b41dd844d0e8a)))) (q (q (ReplayFast.packedGroup 6 0x3fe07f9779020f03240288bd28203062c5ee8d73023e2f5207fc4d900220554005801b01fe4d1c2fc8a0719b903fe26c80110016007207dc3ab03e9019e03083a1001d01460488021019607fc104838d2f0603249e28051020a314471986d50986537c92b84d118b101469e2801b00ce07fc028406783fe5be4104838d01922d641198b73278a096400d8b5b00ce1adc066891d29be216c49b8b6903be5e9c5af86e505ca2b4a065c38d2f060244005815b03fe003c07f82ef05ea041c00d833d001a055406586af05362ac44a8961701261294993880522ed032e1c680910016056c07f82ef020203ecb4f80ca81f700840ff84c501f65c2c1598232820f2b44262810681ff0e34bc1809103fe003c0ad80210202002c0119347096203fc36a801b15a246f407d86b705662dca083c38d004207fc0648107005250d4b8594cf020a1df49da4107804207fc1c680c90aa60e540e788ed0f62195c49b8e1d014e04165f1825917f104060ad838d00420b8c005809103fe5e0c0078023268e12c407f801b15a205bc150970b04b200a408040ff804207fc1c680c90c8a035c12c80ff02822fe4a1a8c6481ff07fc07f810116da032c19282eb1849040601083952e16195c13140ff80421dfc35a81cf1895035e0108d7317ba2f8c5eb86b52e15032e01081ff071a03245ee8c1904b21b945f98717277e5bca05fc293022d025e003801181de087c05f815700220554535401185c6035c04b81b50016032c2a880bf268e13544b58b6b043e055c0778a7f19ba0c2400d89f91066188c0084097817e0b8c9a380cb0aa2135400580970a79035e171833f0f7202fc10f84dd268e560ca1d86d503420f0c158814b024e048467286a707560c6a05fc155268e008406584dd01ae044c07f80bf023a07bc0dc83212a8902fe25893c9015e03ac0d180cf020a02fc5f78101196504162a881ed19de040619093ce81af002c25880210c62035c0808b9103ae4b640e18bef2f9a02fc5d241018c62146c08081c3291e083c35a8b948203146c08381050ea60c8c35a868681af18c419681c11db6035c54681910d6a07ca065c1eb01961364080802105660362080c0210e06032c26c84d501de12c40c78c5318ca0acc05786e31c86312c00d83270d760404954893b105e06340c2850d02c25aec61241019c865f6405b40d9831e02bc4c881c6819713640058b6c8193087c003806e817f001c0d0821f1ace4cd47a4405f86e64162008c3b7081d001e0f587032f06017c0f5800703fe04040a887032f06003c0778011059208bc0ee4011800e07ac381978303fe0ffc10040078022079c721801103ce4d1c00d81db0022079c1048c3513b600840f5823f01de0b8c0fb80d9031203ac1c581a70192032c00380bf05de304a06cc20903d61c0cb4f401181b2080c077821f002224fc163816d208500460f587030021080e17a810082370bd400d40d98406081400d81eb00421f5c07781a103b6036410487e301c630d46b3970f038607ec47688e92cee24dc43e87b10e361abc4a8811b186635bc610420583d61c0c0d08d931be1040608080228407390c06ccc3b01b204060f587032f06017a06cc0ef043e478c49783230202308202ecad900ba311a02fc1f705c6036410f884d268e017a06cc1eb043e03640ff820181de02220ffc703037907de0aa80ef043e036453541f587a6038a0f5d779012106d615a914f003506c602380ef002640d411891ca834306840d880ef14fd012e02590348363087c125806e8343087c0b6c02f00160b84052802682af0364080c10102da06c415c4101801600bc01381eb15e20c5a06ec24d00dd02ee37184b7034101dea4f88eb25c6147c9b8406985ca3842028c32b001d01260aa81bf04aa0824036801b0bfe10d429587710e7e1b5412a8209012257ec56d8c3b129630ca00dcc03009210d45ff81570092095460684c30036178caf7805104121b545ae97830a4201da00dc0492df2012412a8209017657bc36a87ed01ba148400d855f26ba012412a80870202497200dc049109a01242ae820901760954af786d50036012412a84352cce5e0c080906a8037012412a82090daa01a400d41718dc612dcb084157809208246074077a4ba15745304051adf20126601804900162d72024c171069a3024010851d00ae130402880490bbe1ae4b8540578bb2194cae6405198120704010851d261e08044e389c311d6245c02b808b17fa09643748be4809330240e080210a3a4c3c02489c71386130438188ef123e4a3447488d71166015c028970b020201dc0ab8639121a4b3496781f50382047c38992f5289a1fcca7f81ff14c5055e0fb802080ef302401087db0ca201dc33a40518a3a1ac438792b52b9a1944400404984020d340108c09098207040b985df0bb201243b980fb0e06147498788ef123e23b449b87db00ae270c4e3810100a21abc95487b10dbe19d440080778c06047c0fa4051938e270c3f18c090042015c0068951180e014412c8be48093303c0108c090382012403b851d261e23a49758dd70dba1ec45fd813905de0b7c0ef825912622f92024cc090042070407d8077050209c413b86b505de0124084968904cd01de10080211812070428e930f11da24dc26086e511d24bac02b834d1386271c0da8773268e055c17182590852) (q (ReplayFast.packedGroup 6 0x2d843228142806f1b940e18657019a1f6c19d8753033e074c0d681af0162207c43085df0bb2221481c807301e900a621a802d00aa009402b9779038200843ed865700160cec0488037028200a412f86e5011623a4975819f013607a43a880f92b8e07ec4a2842903c900de005805d0382008432b821f071a033401b851f293e01dcbf0887b12f223a431480ad00a601e4975880d2b1a091a01bc021019a07240e087db0cae0e3419d8a09183e1b940f181e100fe23a447792eb10fa026c946891f048e01c481c80f529ce177c01b407f804219149d0405d8382008432b838d00ba0334498885f10c64bac43988f1104a2464b87949f207203d44bd87150e0e28245028c1f015602b416781a902ed017601087db0cae0cec0a0802904be1b9404588e925d6067c04d824503d21d440fd95c701f1015601080250fb6015c32b800b06760bbc02e977905d60cfc04887bb05da077c97e963300aa070403f8141005207a41328df50ea61b8c113407f8042195c498886311e2527c1f28c5880ab008432b805480bb0bbc02e405584662da449893cd07c9009602b8c65004a0bbc02e813905de00843e9818f019a002c5b6865706760bac19f8c250f76028c16e81df04d2092442e8e6a804b063c0108c6500162db43e981bf019a195c60c805505ea0cfc0128c5b013a3094525832502c204fc03f409d831e008493794592eba571c13f81fb065e4c4cb44886314ae22e41e583db01cd009601087d3031e06fc06686570ea2058c012807f94ea00f4b448c5280ab30640c7802118ca002c5b680cd0cae006c568807f2ef2024404e875118b65d7402a8cf4813b1b940108c650fa6063c32b833b03a6026c430894126264ccc0fd95c716d501fe00d8c19004231943e9818f037e30945258ad7027e21dc0638c52805b002c21a800d00ae4d1c72182e305de01fc5b6802d18b61d8c2988822805b5de4048815b1896058c270818f037e033460c86e513ea27c400d80210cae003419d86bb2da251ec6129797005a07ec989816510be218c430812d026224dc41780e90e32061c3aa87590bbe1764724407fa68e0bbc17184352ef2056c04887e300ae008432b800b001a0cec03f823304be0704372809d011623b4474893701361d2c3cc81d50d5e1304954409d8a1a144c05f408ba61e008203fd34705de0b8cbbc80910ee6008402b80cd104e022c03f834527e210a44f0408b804207240e689cb049221d4165407f8042070c721934705de10d4bbc815b01221f8c02b8657001a00ac054807f1a965f84069850d02765aecb2a82d3051d00ae01081c3019a5de4048865701e603ac43d88250982143460a81170e9600aa03fd779043e0e34054807f0a1a045c240875f0ec60a3ca1b8dd280ff033432b93a12bca25e447485950bb24bac43e8073832a4c4a034c01b002e076202cc0590045017600b920103fa002c08a405780ae2fcc21a805717e609540288bea80af2fbc0058b5b04c6070c01087db00de087c4dd89bf0a3a156447788f1251a01a414897791c8602445fc84c100ae01dc35a820f17d25c2c31686290cda0bac5f3802b0ef61d443a688f917e223dc4348179107a017451c913b20e101a6131802103861f6c0058b5b0a3a1564476893711921544037821f00360aacbbc80ad0156024426086bb2e1601a4242847f037a177c5f3835306b611145f597d908522fe436a8bed12360cac11c807f023d00d6201800187f6054c00c80350296005c093815509b200340058011003a08f41f484d500e65d6c29886a703f604bc26e809102b600841c6850d09621b2c1d584290002096419f8ed728321eec173852903be09a4045959d16da319461282b30cc9022e47488eb25d6245c1228bef17f22fa40458b5a80e7160c00b400180420074286853d2eb6096476b807300022db46258c252c8e0692000c0211dae154c1ca844b11e2027413181e905ae1d4c000409d8aa623c447480211dae15540e1809d16be01dc608409d804218a42ec83390dca00ac0cf81cb0e9a274461180fd2df501ce62c8c6516e6307c6288141185604149b481c1026605840b34035878200662ae801900a2031c5474019859a157428680170962390cbbc8c3503b6024461d802103064ad4053970a802f00642ae8035002e002c4ac80b70242172c2e985c700e6108c070407389be0dfc0714035875602da00bc0b70756002c4ac80b71a7a006405b89f900162564006801700e602742474017801615ec4fc8417006a052c0aa80ff003608f404f830906ee06145618585049615e400b4019831202dc07f8019001a0eac07d80e30846030c2bd4019816e0eac05b82f709a23c2a00bc017003205ac0fc40e7a79630fa024c00f00c2056402481da816f043c0c4800b022625640b484dd09b203fc1c6815302aa087c00d84290782024412c934701ce17e43228e3313f2364c1ee8f3f0a7a0b9405b83cf02f230444158b5e821f043c089800b12b205a40a586c304a210a4073410f81fe055408981890016256426c8aaf003608f434a818d229e043c96081450b0a4d1c130853d1ba50636089800b12b203fc557869509ba18920c4c3b70227055400d8113009a50140dd914e8227044c0aa800b01fe006c5b18549043e4d1c61d832b2ef2024435b8e9c830b0da4a4a4121884658f2089d77900a1) (ReplayFast.packedGroup 6 0x10444028eb9003a3dbc86385e120e900a6001811b041230ec12a82911dce0122001c1510005007600090f32196066c86e40038016000c08d80198522005a007c0011ed6432c86690731fee431484990c306921a6c08580de80070bec014802b00321d6c08d82910412003c1c6823f04b2000c04880a1003a012c1938b6d09822d9a00cc0190052046c148825900625e5c050403182360a440b7402b801e0e3408d8029052208fc12c800302de053c05040038002004c030803b000500660008eef0121003e08d8291002e046c148800f07924804943400f85de07441084009800242f483d83752165001e00090f3014e43d2001c001001e018401f9070800303bc0198003000e009c0b680010062103c1e58033004e2134258806f2ef2041c04b84290201001e001816d000e0bec17a805100360024015810d003228b481180472cf500ae019800305f60bd40048e8b020e10d400d805105de01bc11f86cb001605541e4842906ce4a1c015807b011200fc518402b80422f746b9967b16b22f540e0804d14464ec2004c003020e10d404883630016105c00381b301ba0c4453f8bd101422f745eb954516b1000e02a80090056087c00381b5089a000c061977900a2076c5b181bf109a390c02140038006006a015c2f500125de4010805101221f5c12c82ef00ae005c015400980820024bbc812500a2076c5b181bf109a4d1c02140098082087c00d8059000700240278017283e000a02cc041000e11340da404185ea0bec0208045047a5e0c365825900663a2c19e821f003607ec177802100ae195c19d80070066076cb3d809124ce304c98987d7108a1b94432881301621d2c55f804d08b2018414c8f8c80835de4226801b00b2362c022823d043e001c0198019001e005c3b88e7d0082002c90081831bf221e202cc007006611340db405384b6156a027c04f05322bca027c00722b20a7c8a840098066018414f80088007001c001829f052a456a026c00721fa0a6488240478032001c7278231008d010601980670252288a00cc007054a0192003c0190376001a00cc01907fe001a00cc00700320bd4018c84d2ef20c2c029401985ea03bc11e8259067e1ef442680070066044401892fd00320edc98d9201147100c60888007009a0cfc3de87bb109a0bb40148119004600640a58d9e804b033406880b2803301340ba4007803200cc0128031043e001c00880272ef20bbc10b40318082006c01280052ef20144018807d2cf6013a018c041004a5de407b800500620bbca634041855a0064019804104b2009a020c0252ef2021a012c0190066009410f80ef000e0044013833d05ea0bbc174824f005e29fa012c059004a0cf402d801b003e1b2c00c82ef2ef22124028805d002e002ca4a84a516b25e5c1298ec502ba010202dc2ad00b300cc0128027002e0094158884d001a00cc013803509022f8c005977917ae036c083809107561ad41ee402584b2006600c805d00b6006419e80250036007c019801700b2002c90082e900522d8cb0b832b187501660128059002e00cc0ae92011091016e022801880b30094019801700b25de407b9201298d01660128019002e06ac19e806f043e006c00f86cb00b20144020805b00bb1a8cb52405b854a00cc96f8fcb1446443a02cd54901790106019806125be0162012c2f50033002c00c80170052008a00cc06f0032009416640198562213403780ef2ef24d1c06580250c8a060c61d80230032379a018c01b009e010400b803104f601a40199267108a016c14f82a50012440c5498a2280b7225c40980611c6e0e74ab8910c80b3288c882404f959633448e64047853a4582019c15100b200cc00d806d032e0a7c151805d014a4d1c0bd8047009e0e34036904500b6081c8e6405d80b2015612c8028808b0bec028402b83b602a40618b63037e599c021802b186900ce01983bb00b100ce0a3800b00aa0ae40228059010200cc02782f91066390c1f882970922103a02cc151026901560a9815100b1014e06480cb17a5010e0648021186a076c61d8b6313ae276ca4f807700863082025c00d003a055c008892e808709643748056805b087c0b68055008600b40648011071a02bc0d0821f001a06fc0378027047e0b8c497870100f6014c02589ad0112008402e85bb188e064c42792a1188a0d844818d77027a17a408487f880970684006870100a6362c002827b00960e34aa540438086015621480c8808701b4064838d015e068400681bf0042010c1d78055128618c44c8805f201d015602a802d18c9010e010805500da00b4057821f037e05f40ab804314a2031404a807119f634ec19b8161019e067409580d480e302bc07888251246068410f81bf02fa250c42880570c9e030202ec0d918c90156036802d015e06fc078928d11de5de40bf817d0c8900b6016821f001a1f8cbcb80550f3205b453f821502be0fc202ac02d001a0324008821f004e00e40b68a7e80731f8c3cc9797043e08540af8180805b032410f817d005a00e40a693468073087c008802f004d00b600280c9015e00340168327006f390c00d402d83421c04044838d043e410c7fa8033047e00b403d8039007d00b61d781b1010a40da014c06f004b002c10f8435071a015c010802d004a1f6c02a802904662dcc4c2898116be070cbbc8091006e))) (q (ReplayFast.packedGroup 5 0x2dca007c03d004d0036010800101de008c00d40018002003400f843500110036426800180be003400080352ef2003c171833d0006175c00280f70026006400b801d15620eb400a401d801a0004bbc800f05c60cf400185d7000a03dc0098019002e01542608058802f01940e1801b002e39f40b9806b0066039402a4019801a003c00180050036000402b96172f2e012417780430016012c030826b063a00a2009c00d0056003e000934700b90026166800280030034032801b2ef200d41c680190012000c2eb8d8b000a03dc000827b06860bbc0079281036e002c030832b0026009401488e70d661adc3be81cd111e3a24af28046801f00343bc80028013001c1c6801b004e00f401d8081010604e419f803f00de1eec03082df00c60cac034898b001e00740568008806b5de403840198032006e08d801a80632ecc5e1402b8332000a00dc84d003603240088027078a03240088027006e00f4036977901920034010809100561c5401880670c6210a40a081c5188900ae0ad802101920044006802b00ce18c421481411cc2311200dc01b009a5de4013806d00ca017c0388091007a07c4214804e803700dc02f804d2ef212c403281c32e1e23b447488cd126e235c03287db0962001c038810501221354022807500b61ad428d80bb02e21c2410780350cda10a4029807300a20f2c00d4007800e03b203ac00701ad01ce003810080e3001c083406f800e05b2035c007011d01a6003845480cf001c105402f800e00ba032c00703150056003801480c3001c5ac403b800e00ea013c007004d017e0038d7280bb001c5f1405b800e2f6202cc0071939015e0038caa80ab001c6564051800e2f42027c00717a901360038bdc8097001c63b4049800e31ea023c007195101160038bd6806b001c5ed40238c620ca40094007aef2002c022805500a25e0c0119347109a00d455a8183000d011600f800300aa0b32000c00100e9010e148808c80830a441e7403f860a015a00dcd9b003500ee1488df680670a445614031800243ca015c00121d100a60009090804b000485f401d80023fd200bc001216d004e00090bc801f00040094007800243b2001c151008a002c08d8291002e00a400380310a1a1dcc0a4800301920bec1778021067a100c07183fb00560fa418f853108221bb43658eb9003a024c2da806b041a05640918c331ffa07ec0e087db0ab209640b1800f129a23a402b835b25d6195c44c8247103a0092018c2fb0006208c24094330ec61134a759327000220148738edf026d001e014800318760bec08d82910daa060c003402b80021dcc00180c905f60bbc07183fb07d2) (q (ReplayFast.packedGroup 3 0x2400880032ef203dc002801b05de0974005811d0132040a005c0ef000e002421a8013002e005400080ef000e000c002802d0016003c05c4017800203bc0038003000a006c19486b7004900560778007001210d400080ef000e000c002800f000203bc00380090022000cbbc80f7000a006c177825d001600b40118031002703bc0038009086a004c0009779005a002c05a401381de001c00484350036000400380ef0006008c0029779005a002c5e4800f807200bc53f4007800200d400881eb001e000400381a100360b946c9825e800f2134000802d001a00d4008801b03d61c0c0038027007a02049a38041007e) (ReplayFast.packedGroup 0 0xef000e00240068435000203bc0038003000a003c00080ef000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38274 : (runProg 6 (evenMask 217) (s38274,get4 s38274 0) p38274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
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
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h74 h76 h82 h84 h88 h94 h96 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s38274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,(R Z6913 u82 82),(R u1 Z3 1)⟩,⟨Z1044,(R (R Z4247 u20 20) u84 84),Z7747,Z1044⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5227 u20 20) u84 84),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2705 49),(R Z6196 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3594,(R Z7194 u82 82),(R u76 Z176 76)⟩,⟨Z1268,Z4476,Z1268,Z1268⟩,⟨(R Z2160 u10 10),(R Z5375 u106 106),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6464,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3774,Z7338,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1464,Z4758,Z1464,Z1464⟩,⟨Z2340,Z5763,Z2340,Z2340⟩,⟨Z3068,Z6619,Z3068,Z3068⟩⟩,⟨⟨Z686,(R (R Z4121 u20 20) u84 84),Z7632,Z686⟩,⟨Z1809,Z5087,Z1809,Z1809⟩,⟨(R u113 Z2531 113),Z5967,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3196,Z6784,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3393,Z6959,(R u65 Z24 65)⟩,⟨Z1081,Z4292,Z7787,Z1081⟩,⟨(R u104 Z2009 104),(R (R Z5248 u20 20) u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2744 113),(R Z6232 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3647,(R Z7230 u82 82),(R u65 Z237 65)⟩,⟨Z1301,(R Z4562 u106 106),Z1301,Z1301⟩,⟨Z2229,Z5406,Z2229,Z2229⟩,⟨(R u113 Z2946 113),(R Z6504 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z3830,Z7429,(R u76 (R u74 Z488 74) 76)⟩,⟨Z1508,(R (R Z4782 u20 20) u84 84),Z1508,Z1508⟩,⟨Z2367,(R Z5817 u106 106),Z2367,Z2367⟩,⟨Z3097,Z6675,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z731 15),Z4170,Z7655,(R u15 Z731 15)⟩,⟨Z1838,Z5155,Z1838,Z1838⟩,⟨(R u49 Z2548 49),Z6011,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R Z3229 u94 94),Z6823,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R Z6989 u94 94),(R u1 Z45 1)⟩,⟨Z1141,Z4360,Z7817,Z1141⟩,⟨(R u104 Z2074 104),(R (R Z5289 u20 20) u84 84),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u102 Z2793 102),Z6291,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3701,(R Z7248 u82 82),(R u102 Z291 102)⟩,⟨Z1350,(R Z4649 u106 106),Z1350,Z1350⟩,⟨Z2254,Z5546,Z2254,Z2254⟩,⟨Z2987,Z6548,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z555 79),Z3873,Z7464,(R u79 Z555 79)⟩,⟨Z1659,Z4867,Z1659,Z1659⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5840 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3119,Z6703,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4196 u20 20) u84 84),(R Z7688 u94 94),(R u15 Z762 15)⟩,⟨(R u104 Z1861 104),Z5188,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2610 49),Z6051,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3253 127),Z6842,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,Z7029,(R u65 Z126 65)⟩,⟨(R u96 (R u88 Z1222 88) 96),Z4410,Z7852,(R u96 (R u88 Z1222 88) 96)⟩,⟨(R Z2130 u106 106),(R (R Z5307 u20 20) u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2846 127),Z6420,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3746,(R Z7279 u82 82),(R u79 Z343 79)⟩,⟨(R Z1393 u95 95),Z4680,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2295,Z5585,Z2295,Z2295⟩,⟨(R u63 Z3023 63),Z6583,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z621 15),Z3954,(R Z7586 u94 94),(R u15 Z621 15)⟩,⟨(R u102 Z1750 102),(R (R Z5061 u20 20) u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2509 49),Z5864,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3152 127),Z6729,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z934,(R (R Z4223 u20 20) u84 84),(R Z7724 u94 94),Z934⟩,⟨(R u102 Z1905 102),(R (R Z5206 u20 20) u84 84),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2661,Z6087,Z2661,Z2661⟩,⟨(R u127 Z3293 127),Z6877,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3335,Z6917,(R u1 Z7 1)⟩,⟨Z1051,(R (R Z4251 u20 20) u84 84),Z7758,Z1051⟩,⟨(R u102 Z1968 102),(R (R Z5231 u20 20) u84 84),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2713 49),(R Z6204 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z194,Z3602,(R Z7199 u82 82),Z194⟩,⟨Z1283,Z4490,Z1283,Z1283⟩,⟨Z2191,Z5379,Z2191,Z2191⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6476,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z424 1),Z3800,(R Z7350 u94 94),(R u1 Z424 1)⟩,⟨Z1490,(R (R Z4768 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2345,(R Z5770 u106 106),Z2345,Z2345⟩,⟨Z3080,Z6627,Z3080,Z3080⟩⟩,⟨⟨(R Z694 u10 10),Z4126,(R Z7639 u94 94),(R Z694 u10 10)⟩,⟨Z1815,Z5111,Z1815,Z1815⟩,⟨(R u113 Z2535 113),Z5983,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3201,Z6806,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3451,Z6972,(R u65 Z28 65)⟩,⟨Z1085,Z4300,Z7793,Z1085⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z5256 u20 20) u84 84),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2755,Z6255,Z2755,Z2755⟩⟩,⟨⟨Z247,Z3663,(R Z7235 u82 82),Z247⟩,⟨(R Z1313 u10 10),Z4574,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2237,Z5413,Z2237,Z2237⟩,⟨(R u113 Z2955 113),(R Z6519 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z3843,(R Z7439 u94 94),(R (R u74 Z510 74) u106 106)⟩,⟨Z1518,Z4795,Z1518,Z1518⟩,⟨(R Z2373 u38 38),(R Z5822 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3106,Z6683,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z737 15),Z4176,Z7666,(R u15 Z737 15)⟩,⟨Z1848,Z5168,Z1848,Z1848⟩,⟨(R u113 Z2568 113),Z6019,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3235 63),Z6827,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3498,Z6996,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1154 u24 24),Z4374,Z7837,(R Z1154 u24 24)⟩,⟨Z2086,(R (R (R Z5293 u20 20) u84 84) u106 106),Z2086,Z2086⟩,⟨(R u102 Z2798 102),Z6316,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3710,(R Z7253 u82 82),(R u15 Z302 15)⟩,⟨Z1357,(R Z4653 u106 106),Z1357,Z1357⟩,⟨(R Z2264 u12 12),Z5560,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2995,Z6555,Z2995,Z2995⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z3878,Z7484,(R u76 (R u74 Z594 74) 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4885 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5844 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3123,Z6708,Z3123,Z3123⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4200 u20 20) u84 84),(R Z7694 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1868,Z5192,Z1868,Z1868⟩,⟨(R u113 Z2624 113),(R Z6059 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3258 127),Z6846,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3557,Z7034,(R u65 Z130 65)⟩,⟨Z1235,Z4422,Z1235,Z1235⟩,⟨Z2135,(R (R Z5311 u20 20) u84 84),Z2135,Z2135⟩,⟨Z2855,Z6435,Z2855,Z2855⟩⟩,⟨⟨Z353,Z3758,(R Z7285 u82 82),Z353⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),Z4696,(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨Z2303,Z5671,Z2303,Z2303⟩,⟨(R u63 Z3031 63),Z6591,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z3984 u20 20) u84 84),Z7596,(R u79 Z645 79)⟩,⟨Z1770,(R (R Z5067 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2515 49),Z5871,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3163 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4230 u20 20) u84 84),(R Z7728 u94 94),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5210 u20 20) u84 84),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2671 u20 20),Z6095,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6882,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z6934,(R u1 Z12 1)⟩,⟨Z1063,Z4262,Z7763,Z1063⟩,⟨Z1977,(R (R Z5235 u20 20) u84 84),Z1977,Z1977⟩,⟨Z2724,(R Z6216 u82 82),Z2724,Z2724⟩⟩,⟨⟨(R u1 Z211 1),Z3633,(R (R Z7216 u82 82) u94 94),(R u1 Z211 1)⟩,⟨Z1288,Z4498,Z1288,Z1288⟩,⟨Z2203,Z5392,Z2203,Z2203⟩,⟨Z2912,Z6487,Z2912,Z2912⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3814,Z7389,(R u74 (R u65 Z440 65) 74)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z4772 u20 20) u84 84),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2351,Z5775,Z2351,Z2351⟩,⟨Z3087,Z6659,Z3087,Z3087⟩⟩,⟨⟨(R u74 Z702 74),Z4140,Z7643,(R u74 Z702 74)⟩,⟨Z1821,(R Z5131 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2540 113),Z5991,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3214,Z6813,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,Z6980,(R u65 Z32 65)⟩,⟨Z1095,Z4320,Z7804,Z1095⟩,⟨(R u104 Z2061 104),(R (R Z5271 u20 20) u84 84),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2768,Z6264,Z2768,Z2768⟩⟩,⟨⟨(R Z269 u38 38),Z3670,(R (R Z7239 u82 82) u94 94),(R Z269 u38 38)⟩,⟨(R u74 Z1324 74),Z4588,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2242,Z5430,Z2242,Z2242⟩,⟨Z2968,(R Z6528 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z529 15),Z3854,(R Z7443 u94 94),(R u15 Z529 15)⟩,⟨(R Z1524 u32 32),Z4820,(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u102 Z2382 102),Z5827,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3110,Z6688,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z747 79),Z4188,Z7680,(R u79 Z747 79)⟩,⟨Z1852,(R Z5176 u106 106),Z1852,Z1852⟩,⟨(R u113 Z2573 113),Z6027,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3241 63),(R Z6831 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3506,Z7000,(R u1 Z90 1)⟩,⟨(R u88 Z1161 88),Z4384,Z7844,(R u88 Z1161 88)⟩,⟨Z2096,(R (R (R Z5297 u20 20) u84 84) u106 106),Z2096,Z2096⟩,⟨(R u63 Z2808 63),Z6344,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3725,(R Z7260 u82 82),(R u15 Z314 15)⟩,⟨Z1369,(R Z4658 u106 106),Z1369,Z1369⟩,⟨(R u76 Z2275 76),(R Z5568 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3012 u106 106),Z6563,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z3882,Z7568,(R u76 (R u74 Z605 74) 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4894,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2454,(R Z5849 u106 106),Z2454,Z2454⟩,⟨(R u63 Z3127 63),Z6716,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4205 u20 20) u84 84),(R Z7702 u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),(R (R Z5196 u20 20) u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2635 113),Z6067,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3265 63),Z6853,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z154,Z3572,(R (R Z7177 u82 82) u94 94),Z154⟩,⟨Z1248,(R Z4444 u106 106),Z1248,Z1248⟩,⟨Z2141,(R Z5333 u106 106),Z2141,Z2141⟩,⟨(R Z2880 u40 40),Z6444,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3762,(R Z7289 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨(R u96 Z1427 96),Z4716,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2319,(R Z5688 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3049 127),Z6599,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4004,Z7611,(R u79 Z656 79)⟩,⟨Z1787,(R (R Z5071 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u49 Z2522 49),Z5922,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3175,(R Z6760 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4237 u20 20) u84 84),(R Z7732 u94 94),(R Z964 u84 84)⟩,⟨(R u102 Z1956 102),(R (R Z5217 u20 20) u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2687,(R Z6172 u82 82),Z2687,Z2687⟩,⟨Z3318,(R Z6904 u82 82),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z6941,(R u65 Z20 65)⟩,⟨Z1072,Z4276,Z7768,Z1072⟩,⟨(R Z2001 u40 40),(R (R Z5243 u20 20) u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2733 113),(R Z6224 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3641,(R Z7226 u82 82),(R u65 Z226 65)⟩,⟨Z1293,Z4510,Z1293,Z1293⟩,⟨Z2217,(R Z5399 u106 106),Z2217,Z2217⟩,⟨(R u49 Z2929 49),(R Z6496 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3826,(R Z7412 u94 94),(R u65 Z449 65)⟩,⟨(R Z1499 u95 95),(R (R Z4778 u20 20) u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2358,Z5784,Z2358,Z2358⟩,⟨Z3093,Z6667,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z726 15),Z4160,Z7648,(R u15 Z726 15)⟩,⟨Z1828,Z5151,Z1828,Z1828⟩,⟨(R u49 Z2544 49),Z5999,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3225 u94 94),(R Z6818 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R Z6984 u94 94),(R u1 Z38 1)⟩,⟨Z1112,(R Z4344 u106 106),Z7811,Z1112⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R Z5275 u20 20) u84 84),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z2778 u38 38),Z6280,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3686,(R (R Z7244 u82 82) u94 94),(R u102 Z282 102)⟩,⟨Z1343,Z4634,Z1343,Z1343⟩,⟨Z2247,Z5482,Z2247,Z2247⟩,⟨Z2979,Z6536,Z2979,Z2979⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3861,Z7450,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4842 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 Z2389 102),Z5833,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3114,Z6696,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4192 u20 20) u84 84),Z7684,(R u79 Z753 79)⟩,⟨(R u104 Z1856 104),Z5183,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2597 49),Z6039,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3248 127),(R Z6836 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,Z7007,(R u65 Z115 65)⟩,⟨(R u96 (R u88 Z1210 88) 96),Z4401,Z7848,(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2107,(R (R Z5302 u20 20) u84 84),Z2107,Z2107⟩,⟨(R u63 Z2820 63),Z6412,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3735,(R Z7264 u82 82),(R u79 Z328 79)⟩,⟨(R Z1388 u95 95),(R Z4665 u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u76 Z2286 76),Z5574,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3016 u106 106),Z6571,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z3886,(R Z7578 u94 94),(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1734 u38 38),(R (R Z5057 u20 20) u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2478 u40 40),Z5856,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3138 63),Z6722,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4214 u20 20) u84 84),(R Z7719 u94 94),(R Z887 u20 20)⟩,⟨Z1897,(R (R Z5202 u20 20) u84 84),Z1897,Z1897⟩,⟨Z2652,Z6079,Z2652,Z2652⟩,⟨(R u63 Z3270 63),Z6870,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3585,(R Z7190 u82 82),(R (R Z165 u12 12) u20 20)⟩,⟨Z1260,Z4460,Z1260,Z1260⟩,⟨Z2148,Z5353,Z2148,Z2148⟩,⟨(R (R Z2885 u24 24) u40 40),Z6456,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3767,(R Z7296 u94 94),(R u88 Z382 88)⟩,⟨(R u76 Z1436 76),Z4728,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2328,Z5698,Z2328,Z2328⟩,⟨(R u127 Z3057 127),Z6611,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4024 u106 106),Z7626,(R u79 Z660 79)⟩,⟨Z1796,Z5078,Z1796,Z1796⟩,⟨(R u113 Z2527 113),Z5955,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3185,Z6767,Z3185,Z3185⟩⟩,⟨⟨Z969,(R (R Z4242 u20 20) u84 84),Z7739,Z969⟩,⟨(R u102 Z1960 102),(R (R Z5221 u20 20) u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2697 u84 84),(R Z6188 u82 82),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3322,(R Z6908 u82 82),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,(R Z6914 u82 82),(R u1 Z4 1)⟩,⟨Z1046,(R (R Z4248 u20 20) u84 84),Z7754,Z1046⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2706 49),(R Z6199 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3595,(R Z7196 u82 82),(R u76 Z182 76)⟩,⟨Z1273,Z4482,Z1273,Z1273⟩,⟨(R Z2161 u10 10),Z5376,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u104 Z2897 104),Z6471,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3793,Z7342,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1465,(R Z4761 u106 106),Z1465,Z1465⟩,⟨Z2342,Z5764,Z2342,Z2342⟩,⟨Z3071,Z6620,Z3071,Z3071⟩⟩,⟨⟨Z691,(R (R Z4122 u20 20) u84 84),(R Z7633 u94 94),Z691⟩,⟨Z1812,Z5092,Z1812,Z1812⟩,⟨(R u113 Z2532 113),Z5968,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3197,Z6789,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3395,(R Z6960 u94 94),(R u65 Z25 65)⟩,⟨Z1082,Z4294,Z7788,Z1082⟩,⟨(R u104 Z2010 104),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2745 113),Z6244,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3649,(R Z7232 u82 82),(R u65 Z238 65)⟩,⟨Z1303,(R Z4564 u106 106),Z1303,Z1303⟩,⟨Z2230,Z5408,Z2230,Z2230⟩,⟨(R u113 Z2947 113),(R Z6512 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z3831,Z7432,(R u76 (R u74 Z496 74) 76)⟩,⟨Z1509,(R (R Z4783 u20 20) u84 84),Z1509,Z1509⟩,⟨(R Z2369 u38 38),(R Z5818 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3099,Z6676,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z732 15),Z4172,Z7657,(R u15 Z732 15)⟩,⟨(R u104 Z1845 104),Z5156,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2549 49),Z6012,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3232 63),Z6824,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R Z6990 u94 94),(R u65 Z62 65)⟩,⟨Z1142,Z4364,Z7833,Z1142⟩,⟨(R u104 Z2081 104),(R (R Z5290 u20 20) u84 84),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2794,Z6292,Z2794,Z2794⟩⟩,⟨⟨(R u102 Z293 102),Z3703,(R Z7249 u82 82),(R u102 Z293 102)⟩,⟨Z1351,(R Z4650 u106 106),Z1351,Z1351⟩,⟨Z2256,Z5547,Z2256,Z2256⟩,⟨Z2989,Z6551,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z556 79),Z3874,Z7479,(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4879,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5841 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3120,Z6704,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4197 u20 20) u84 84),(R Z7691 u94 94),(R u15 Z767 15)⟩,⟨(R u104 Z1862 104),Z5189,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2621 113),Z6052,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3254 127),Z6843,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,Z7030,(R u65 Z127 65)⟩,⟨(R u96 (R u88 Z1223 88) 96),Z4412,(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R Z2131 u106 106),(R (R Z5308 u20 20) u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2847 127),Z6428,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3747,(R Z7282 u82 82),(R u79 Z344 79)⟩,⟨Z1394,Z4688,Z1394,Z1394⟩,⟨Z2300,(R Z5632 u106 106),Z2300,Z2300⟩,⟨(R u63 Z3024 63),Z6584,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),Z3978,(R Z7587 u94 94),(R u15 Z622 15)⟩,⟨(R u102 Z1751 102),(R (R Z5063 u20 20) u84 84),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2510 49),Z5865,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3153 127),(R Z6749 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z935,(R (R Z4224 u20 20) u84 84),(R Z7725 u94 94),Z935⟩,⟨(R u102 Z1906 102),(R (R Z5207 u20 20) u84 84),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2664,Z6088,Z2664,Z2664⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6878,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3341,(R Z6921 u94 94),(R u1 Z8 1)⟩,⟨Z1052,(R (R Z4252 u20 20) u84 84),Z7759,Z1052⟩,⟨(R u102 Z1969 102),(R (R Z5232 u20 20) u84 84),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2717 49),(R Z6211 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3613,(R Z7200 u82 82),(R u1 Z199 1)⟩,⟨Z1285,Z4492,Z1285,Z1285⟩,⟨Z2192,Z5380,Z2192,Z2192⟩,⟨(R u88 Z2903 88),Z6480,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3808,(R Z7351 u94 94),(R u1 Z426 1)⟩,⟨Z1491,(R (R Z4769 u20 20) u84 84),Z1491,Z1491⟩,⟨Z2347,(R Z5772 u106 106),Z2347,Z2347⟩,⟨Z3082,Z6628,Z3082,Z3082⟩⟩,⟨⟨Z695,Z4128,(R Z7640 u94 94),Z695⟩,⟨Z1817,Z5112,Z1817,Z1817⟩,⟨(R u113 Z2536 113),Z5984,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3203,(R Z6807 u94 94),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,Z6976,(R u65 Z29 65)⟩,⟨Z1086,Z4304,Z7794,Z1086⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5257 u20 20) u84 84),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2757,Z6256,Z2757,Z2757⟩⟩,⟨⟨Z249,Z3665,(R Z7236 u82 82),Z249⟩,⟨(R Z1314 u10 10),Z4576,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2238,Z5414,Z2238,Z2238⟩,⟨(R u113 Z2956 113),(R Z6520 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,Z3847,(R Z7440 u94 94),Z512⟩,⟨Z1519,Z4803,Z1519,Z1519⟩,⟨(R u102 Z2376 102),Z5823,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3107,Z6684,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z738 15),Z4178,Z7673,(R u15 Z738 15)⟩,⟨(R u104 Z1849 104),(R Z5172 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2569 113),Z6020,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3237 63),Z6828,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,Z6997,(R u65 Z68 65)⟩,⟨(R u88 Z1156 88),Z4376,Z7839,(R u88 Z1156 88)⟩,⟨Z2087,(R (R (R Z5294 u20 20) u84 84) u106 106),Z2087,Z2087⟩,⟨(R u102 Z2799 102),Z6328,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3718,(R Z7254 u82 82),(R u15 Z305 15)⟩,⟨Z1363,(R Z4654 u106 106),Z1363,Z1363⟩,⟨(R Z2266 u12 12),Z5562,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3002,Z6556,Z3002,Z3002⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z3879,Z7485,(R u76 (R u74 Z595 74) 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4887 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5845 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3124,Z6711,Z3124,Z3124⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4201 u20 20) u84 84),(R Z7695 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R (R Z5193 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u113 Z2632 113),(R Z6060 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3260 127),Z6847,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z139,Z3560,Z7035,Z139⟩,⟨Z1236,Z4424,Z1236,Z1236⟩,⟨Z2137,(R (R Z5312 u20 20) u84 84),Z2137,Z2137⟩,⟨Z2859,Z6436,Z2859,Z2859⟩⟩,⟨⟨Z354,Z3759,(R Z7286 u82 82),Z354⟩,⟨(R u96 Z1421 96),Z4700,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2312,Z5681,Z2312,Z2312⟩,⟨(R u63 Z3037 63),Z6592,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),Z3988,Z7600,(R u79 Z646 79)⟩,⟨Z1771,(R (R Z5068 u20 20) u84 84),Z1771,Z1771⟩,⟨(R u49 Z2518 49),Z5872,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3164 127),(R Z6754 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z960,(R (R Z4232 u20 20) u84 84),(R Z7729 u94 94),Z960⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5212 u20 20) u84 84),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2678,Z6099,Z2678,Z2678⟩,⟨(R u127 (R u96 Z3299 96) 127),Z6883,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,(R Z6935 u94 94),(R u1 Z15 1)⟩,⟨Z1064,Z4266,Z7765,Z1064⟩,⟨Z1989,(R (R Z5237 u20 20) u84 84),Z1989,Z1989⟩,⟨(R u113 Z2727 113),(R Z6219 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3635,(R Z7217 u82 82),(R u1 Z213 1)⟩,⟨Z1289,Z4500,Z1289,Z1289⟩,⟨Z2204,Z5393,Z2204,Z2204⟩,⟨(R u49 Z2920 49),Z6488,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3816,Z7391,(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z4774 u20 20) u84 84),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2352,Z5778,Z2352,Z2352⟩,⟨Z3088,Z6660,Z3088,Z3088⟩⟩,⟨⟨(R u74 Z704 74),Z4142,Z7644,(R u74 Z704 74)⟩,⟨Z1822,Z5134,Z1822,Z1822⟩,⟨Z2541,Z5992,Z2541,Z2541⟩,⟨Z3215,Z6814,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,Z6981,(R u65 Z34 65)⟩,⟨Z1096,Z4324,Z7807,Z1096⟩,⟨(R u104 Z2063 104),(R (R Z5272 u20 20) u84 84),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2774 u38 38),Z6272,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z270 u38 38),Z3680,(R (R Z7240 u82 82) u94 94),(R Z270 u38 38)⟩,⟨(R u74 Z1330 74),(R Z4624 u106 106),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2243,Z5453,Z2243,Z2243⟩,⟨Z2972,(R Z6531 u94 94),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z531 15),Z3855,Z7444,(R u15 Z531 15)⟩,⟨Z1525,Z4823,Z1525,Z1525⟩,⟨(R u102 Z2383 102),Z5828,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3111,Z6691,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4189 u20 20) u84 84),Z7681,(R u79 Z748 79)⟩,⟨Z1853,(R Z5177 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2575 113),Z6028,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3242 63),(R Z6833 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,Z7004,(R u1 Z91 1)⟩,⟨(R u88 Z1162 88),Z4392,Z7845,(R u88 Z1162 88)⟩,⟨Z2102,(R (R Z5299 u20 20) u84 84),Z2102,Z2102⟩,⟨(R u63 Z2811 63),Z6404,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3726,(R Z7261 u82 82),(R u15 Z315 15)⟩,⟨Z1370,(R Z4660 u106 106),Z1370,Z1370⟩,⟨Z2276,(R Z5571 u106 106),Z2276,Z2276⟩,⟨Z3013,Z6564,Z3013,Z3013⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z3883,Z7572,(R u76 (R u74 Z606 74) 76)⟩,⟨Z1712,Z4897,Z1712,Z1712⟩,⟨(R Z2475 u40 40),(R Z5852 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3128 63),Z6719,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4206 u20 20) u84 84),(R Z7704 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),(R (R Z5198 u20 20) u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2636 113),Z6068,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3266 63),Z6854,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3575,(R Z7178 u82 82),(R (R Z162 u12 12) u20 20)⟩,⟨Z1254,Z4448,Z1254,Z1254⟩,⟨Z2142,Z5334,Z2142,Z2142⟩,⟨(R (R Z2882 u24 24) u40 40),Z6448,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3763,(R Z7290 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨(R u76 Z1430 76),Z4720,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2321,(R Z5689 u106 106),Z2321,Z2321⟩,⟨(R u127 Z3050 127),Z6600,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4010,Z7622,(R u79 Z657 79)⟩,⟨Z1788,(R (R Z5072 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u49 Z2524 49),Z5934,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3177,(R Z6761 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4238 u20 20) u84 84),Z7736,(R Z965 u84 84)⟩,⟨(R u102 Z1957 102),(R (R Z5218 u20 20) u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2694,(R Z6175 u82 82),Z2694,Z2694⟩,⟨Z3319,(R Z6905 u82 82),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z6942,(R u65 Z21 65)⟩,⟨Z1074,Z4282,Z7782,Z1074⟩,⟨(R Z2002 u40 40),(R (R Z5244 u20 20) u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2738 113),(R Z6227 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3642,(R (R Z7227 u82 82) u94 94),(R u65 Z227 65)⟩,⟨Z1295,Z4512,Z1295,Z1295⟩,⟨Z2218,(R Z5401 u106 106),Z2218,Z2218⟩,⟨(R u49 Z2932 49),(R Z6499 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3827,Z7422,(R u65 Z450 65)⟩,⟨Z1505,(R (R Z4779 u20 20) u84 84),Z1505,Z1505⟩,⟨Z2360,Z5785,Z2360,Z2360⟩,⟨Z3094,Z6668,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z727 15),(R Z4162 u106 106),Z7649,(R u15 Z727 15)⟩,⟨Z1832,Z5152,Z1832,Z1832⟩,⟨(R u49 Z2545 49),Z6000,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R Z3226 u94 94),Z6819,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R Z6986 u94 94),(R u1 Z39 1)⟩,⟨(R u88 Z1118 88),Z4348,Z7812,(R u88 Z1118 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5276 u20 20) u84 84),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2779 u38 38),Z6283,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3688,(R (R Z7245 u82 82) u94 94),(R u102 Z283 102)⟩,⟨Z1344,Z4636,Z1344,Z1344⟩,⟨Z2248,Z5522,Z2248,Z2248⟩,⟨Z2981,Z6539,Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3863,Z7451,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4847,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 Z2394 102),Z5834,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3115,Z6697,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4193 u20 20) u84 84),Z7685,(R u79 Z755 79)⟩,⟨(R u104 Z1857 104),Z5185,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2598 49),Z6040,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3249 127),(R Z6837 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,Z7023,(R u65 Z116 65)⟩,⟨(R u88 Z1211 88),Z4404,Z7849,(R u88 Z1211 88)⟩,⟨Z2108,(R (R Z5303 u20 20) u84 84),Z2108,Z2108⟩,⟨(R u63 Z2824 63),Z6415,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3739,(R Z7267 u82 82),(R u79 Z331 79)⟩,⟨(R Z1389 u95 95),(R Z4668 u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u76 Z2287 76),Z5577,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3017 u106 106),Z6572,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z618,(R (R Z3907 u20 20) u84 84),(R Z7583 u94 94),Z618⟩,⟨(R Z1735 u38 38),(R (R Z5058 u20 20) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2479 u40 40),Z5859,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3139 63),Z6726,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z4215 u20 20) u84 84),(R Z7720 u94 94),(R Z888 u20 20)⟩,⟨(R u102 Z1899 102),(R (R Z5203 u20 20) u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2653,Z6080,Z2653,Z2653⟩,⟨(R u63 Z3272 63),Z6873,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3587,(R (R Z7191 u82 82) u94 94),(R (R Z166 u12 12) u20 20)⟩,⟨Z1262,Z4466,Z1262,Z1262⟩,⟨Z2150,Z5359,Z2150,Z2150⟩,⟨Z2886,Z6459,Z2886,Z2886⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3769,(R Z7321 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z4751 u20 20) u84 84),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2331,Z5704,Z2331,Z2331⟩,⟨(R u127 Z3061 127),Z6612,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z669,Z4028,Z7627,Z669⟩,⟨Z1799,(R Z5081 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2528 113),Z5956,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3186,Z6781,Z3186,Z3186⟩⟩,⟨⟨Z1023,(R (R Z4244 u20 20) u84 84),Z7740,Z1023⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5222 u20 20) u84 84),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2698 u84 84),(R (R Z6191 u82 82) u94 94),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3323,(R Z6909 u82 82),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R Z6915 u82 82),(R u1 Z5 1)⟩,⟨Z1048,(R (R Z4249 u20 20) u84 84),Z7755,Z1048⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5229 u20 20) u84 84),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2707 49),(R Z6200 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3596,(R Z7197 u82 82),(R u76 Z185 76)⟩,⟨Z1274,Z4484,Z1274,Z1274⟩,⟨(R Z2162 u10 10),Z5377,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u88 Z2898 88),Z6472,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z406,Z3794,(R Z7343 u94 94),Z406⟩,⟨Z1470,Z4762,Z1470,Z1470⟩,⟨Z2343,(R Z5768 u106 106),Z2343,Z2343⟩,⟨Z3073,Z6623,Z3073,Z3073⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4123 u20 20) u84 84),(R Z7637 u94 94),(R Z692 u10 10)⟩,⟨Z1813,Z5105,Z1813,Z1813⟩,⟨(R u113 Z2533 113),Z5980,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3198,Z6790,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3397,Z6970,(R u65 Z26 65)⟩,⟨Z1083,Z4296,Z7790,Z1083⟩,⟨(R u104 Z2013 104),(R (R Z5254 u20 20) u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2750,Z6248,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3651,(R Z7233 u82 82),(R u65 Z239 65)⟩,⟨Z1306,Z4568,Z1306,Z1306⟩,⟨Z2235,Z5411,Z2235,Z2235⟩,⟨(R u113 Z2952 113),(R Z6515 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z3832,(R Z7434 u94 94),(R u76 (R u74 Z497 74) 76)⟩,⟨Z1510,Z4789,Z1510,Z1510⟩,⟨(R Z2370 u38 38),(R Z5819 u106 106),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3100,Z6679,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z734 15),Z4173,Z7662,(R u15 Z734 15)⟩,⟨Z1846,(R Z5165 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2550 49),Z6015,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3233 63),Z6825,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3495,(R Z6991 u94 94),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1151 u24 24),Z4368,Z7834,(R Z1151 u24 24)⟩,⟨Z2083,(R (R Z5291 u20 20) u84 84),Z2083,Z2083⟩,⟨(R u102 Z2795 102),Z6311,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z294,Z3704,(R Z7251 u82 82),Z294⟩,⟨Z1355,(R Z4651 u106 106),Z1355,Z1355⟩,⟨Z2259,Z5548,Z2259,Z2259⟩,⟨Z2990,Z6552,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z557 79),Z3875,Z7480,(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4883 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5842 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3121,Z6705,Z3121,Z3121⟩⟩,⟨⟨Z811,(R (R Z4198 u20 20) u84 84),(R Z7692 u94 94),Z811⟩,⟨(R u104 Z1863 104),Z5190,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2622 113),Z6055,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3255 127),Z6844,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3543,Z7031,(R u65 Z128 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4418,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2133 u106 106),(R (R Z5309 u20 20) u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z2849 127),Z6431,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3749,(R Z7283 u82 82),(R u79 Z346 79)⟩,⟨Z1398,Z4692,Z1398,Z1398⟩,⟨Z2301,(R Z5633 u106 106),Z2301,Z2301⟩,⟨(R u63 Z3025 63),Z6587,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z630 15),Z3980,Z7592,(R u15 Z630 15)⟩,⟨(R Z1762 u106 106),(R (R Z5065 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2511 49),Z5868,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3154 127),(R Z6751 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z4226 u20 20) u84 84) u106 106),(R Z7726 u94 94),(R Z938 u20 20)⟩,⟨Z1923,(R (R Z5208 u20 20) u84 84),Z1923,Z1923⟩,⟨Z2668,Z6091,Z2668,Z2668⟩,⟨(R u127 Z3295 127),Z6880,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,Z6927,(R u1 Z9 1)⟩,⟨Z1057,Z4258,Z7760,Z1057⟩,⟨(R u102 Z1970 102),(R (R Z5233 u20 20) u84 84),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2718 49),(R Z6212 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R Z7201 u82 82),(R u1 Z200 1)⟩,⟨Z1286,Z4494,Z1286,Z1286⟩,⟨Z2193,Z5381,Z2193,Z2193⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6483,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3810,(R Z7352 u94 94),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1492,(R (R Z4770 u20 20) u84 84),Z1492,Z1492⟩,⟨Z2348,(R Z5773 u106 106),Z2348,Z2348⟩,⟨Z3085,Z6655,Z3085,Z3085⟩⟩,⟨⟨(R Z696 u10 10),Z4132,(R Z7641 u94 94),(R Z696 u10 10)⟩,⟨Z1818,Z5114,Z1818,Z1818⟩,⟨(R u113 Z2537 113),(R Z5987 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3208,Z6808,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,Z6977,(R u65 Z30 65)⟩,⟨Z1093,Z4310,Z7795,Z1093⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5269 u20 20) u84 84),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2764,Z6260,Z2764,Z2764⟩⟩,⟨⟨Z258,Z3666,(R Z7237 u82 82),Z258⟩,⟨(R u74 Z1317 74),Z4580,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2240,Z5417,Z2240,Z2240⟩,⟨(R u113 Z2958 113),(R Z6524 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3848,(R Z7441 u94 94),(R u15 Z524 15)⟩,⟨Z1520,Z4813,Z1520,Z1520⟩,⟨Z2377,Z5824,Z2377,Z2377⟩,⟨Z3108,Z6685,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z739 15),Z4180,Z7678,(R u15 Z739 15)⟩,⟨(R u104 Z1850 104),(R Z5173 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2570 113),Z6023,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3238 63),(R Z6829 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3501,Z6998,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u88 Z1158 88),Z4381,Z7841,(R u88 Z1158 88)⟩,⟨Z2089,(R (R (R Z5295 u20 20) u84 84) u106 106),Z2089,Z2089⟩,⟨Z2801,Z6335,Z2801,Z2801⟩⟩,⟨⟨(R u15 Z308 15),Z3719,(R Z7255 u82 82),(R u15 Z308 15)⟩,⟨Z1364,(R Z4656 u106 106),Z1364,Z1364⟩,⟨(R Z2267 u12 12),(R Z5566 u106 106),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3004,Z6559,Z3004,Z3004⟩⟩,⟨⟨(R u76 Z599 76),Z3880,Z7486,(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4888 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3125 63),Z6712,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4202 u20 20) u84 84),(R Z7696 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,(R (R Z5194 u20 20) u84 84),Z1885,Z1885⟩,⟨(R u113 Z2633 113),Z6063,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6851,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3563,Z7036,Z141⟩,⟨Z1238,Z4432,Z1238,Z1238⟩,⟨Z2138,Z5328,Z2138,Z2138⟩,⟨Z2860,Z6439,Z2860,Z2860⟩⟩,⟨⟨Z364,Z3760,(R Z7287 u82 82),Z364⟩,⟨(R u76 Z1423 76),Z4708,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2313,Z5683,Z2313,Z2313⟩,⟨Z3042,Z6595,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z647 79),Z3992,Z7602,(R u79 Z647 79)⟩,⟨Z1783,(R (R Z5069 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u49 Z2520 49),(R Z5886 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3165 127),(R Z6755 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z961,(R (R Z4234 u20 20) u84 84),(R Z7730 u94 94),Z961⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5214 u20 20) u84 84),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2681,Z6100,Z2681,Z2681⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z6901 u82 82),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,Z6936,(R u1 Z18 1)⟩,⟨Z1070,Z4268,Z7766,Z1070⟩,⟨Z1990,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1990,Z1990⟩,⟨(R u113 Z2731 113),(R Z6220 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3637,(R Z7222 u82 82),(R u65 Z221 65)⟩,⟨Z1290,Z4502,Z1290,Z1290⟩,⟨Z2212,(R Z5397 u106 106),Z2212,Z2212⟩,⟨(R u49 Z2921 49),Z6492,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3817,Z7392,(R u65 Z446 65)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z4776 u20 20) u84 84),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2354,Z5779,Z2354,Z2354⟩,⟨Z3091,Z6663,Z3091,Z3091⟩⟩,⟨⟨(R u74 Z715 74),Z4144,Z7646,(R u74 Z715 74)⟩,⟨Z1826,Z5136,Z1826,Z1826⟩,⟨(R u49 Z2542 49),Z5995,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3220,Z6815,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z35,Z3463,(R Z6982 u94 94),Z35⟩,⟨(R u88 Z1105 88),Z4332,Z7808,(R u88 Z1105 88)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z5273 u20 20) u84 84),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R Z2776 u38 38),Z6275,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3683,(R (R Z7242 u82 82) u94 94),(R Z272 u38 38)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4628,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2244,Z5471,Z2244,Z2244⟩,⟨Z2977,(R Z6532 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3858,Z7448,(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1526 u32 32),Z4825,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2384,Z5831,Z2384,Z2384⟩,⟨Z3112,Z6692,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4190 u20 20) u84 84),Z7682,(R u79 Z750 79)⟩,⟨Z1854,Z5178,Z1854,Z1854⟩,⟨(R Z2593 u82 82),(R Z6035 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3244 63),(R Z6834 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,Z7005,(R u1 Z92 1)⟩,⟨Z1171,(R Z4396 u106 106),Z7846,Z1171⟩,⟨Z2104,(R (R Z5300 u20 20) u84 84),Z2104,Z2104⟩,⟨(R u63 Z2814 63),(R Z6408 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3729,(R Z7262 u82 82),(R u15 Z318 15)⟩,⟨Z1371,(R Z4662 u106 106),Z1371,Z1371⟩,⟨(R u76 Z2277 76),Z5572,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3014 u106 106),Z6567,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z3884,Z7573,(R u76 (R u74 Z607 74) 76)⟩,⟨Z1726,Z4900,Z1726,Z1726⟩,⟨(R Z2476 u40 40),Z5853,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3136 63),(R Z6720 u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4208 u20 20) u84 84),(R Z7709 u94 94),(R Z885 u20 20)⟩,⟨(R Z1894 u38 38),(R (R Z5200 u20 20) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2645,Z6071,Z2645,Z2645⟩,⟨(R u63 Z3267 63),Z6855,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3577,(R Z7183 u82 82),(R Z163 u12 12)⟩,⟨Z1257,Z4452,Z1257,Z1257⟩,⟨Z2144,Z5339,Z2144,Z2144⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6452 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3764,(R Z7291 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z4722,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2326,(R Z5692 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3051 127),Z6607,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4012,Z7623,(R u79 Z658 79)⟩,⟨Z1789,Z5074,Z1789,Z1789⟩,⟨(R u113 Z2525 113),Z5942,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3182,(R Z6762 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4239 u20 20) u84 84),Z7737,(R Z966 u84 84)⟩,⟨(R u102 Z1958 102),(R (R Z5219 u20 20) u84 84),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2695 u84 84),(R Z6176 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3320,(R (R Z6906 u82 82) u94 94),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,Z6943,(R u65 Z22 65)⟩,⟨Z1075,Z4284,Z7784,Z1075⟩,⟨(R u104 Z2004 104),(R (R Z5245 u20 20) u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2739 113),(R Z6228 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3644,(R Z7228 u82 82),(R u65 Z232 65)⟩,⟨Z1297,Z4558,Z1297,Z1297⟩,⟨Z2223,(R Z5402 u106 106),Z2223,Z2223⟩,⟨(R u113 Z2940 113),(R Z6500 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3828,(R Z7423 u94 94),(R u65 Z452 65)⟩,⟨Z1506,(R (R Z4780 u20 20) u84 84),Z1506,Z1506⟩,⟨Z2361,Z5786,Z2361,Z2361⟩,⟨Z3095,Z6671,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z728 15),(R Z4164 u106 106),Z7650,(R u15 Z728 15)⟩,⟨Z1833,Z5153,Z1833,Z1833⟩,⟨(R u49 Z2546 49),Z6007,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3227 u94 94),Z6820,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R Z6987 u94 94),(R u1 Z41 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4352,Z7814,(R (R Z1127 u82 82) u94 94)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u102 Z2787 102),Z6284,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z287,Z3697,(R (R Z7246 u82 82) u94 94),Z287⟩,⟨Z1345,Z4640,Z1345,Z1345⟩,⟨Z2250,(R Z5544 u106 106),Z2250,Z2250⟩,⟨Z2984,Z6540,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z550 79),Z3866,Z7458,(R u79 Z550 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z4848,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R Z2397 u106 106),(R Z5838 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3117,Z6699,Z3117,Z3117⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z4194 u20 20) u84 84),Z7686,(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1858,Z5186,Z1858,Z1858⟩,⟨(R u49 Z2608 49),Z6043,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3250 127),(R Z6838 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3538,Z7027,(R u65 Z117 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4406,Z7850,(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2109,(R (R Z5304 u20 20) u84 84),Z2109,Z2109⟩,⟨(R u63 Z2826 63),Z6416,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3742,(R Z7269 u82 82),(R u79 Z340 79)⟩,⟨(R Z1390 u95 95),(R Z4672 u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u76 Z2288 76),Z5580,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3018,Z6579,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z619 15),(R Z3946 u106 106),(R Z7584 u94 94),(R u15 Z619 15)⟩,⟨Z1736,(R (R Z5059 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u104 Z2491 104),Z5862,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3140 63),Z6727,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z889,(R (R Z4216 u20 20) u84 84),(R Z7722 u94 94),Z889⟩,⟨(R u102 Z1900 102),(R (R Z5204 u20 20) u84 84),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2655,Z6083,Z2655,Z2655⟩,⟨(R u127 Z3291 127),Z6874,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3589,(R Z7192 u82 82),(R (R Z167 u12 12) u20 20)⟩,⟨Z1265,Z4468,Z1265,Z1265⟩,⟨Z2153,Z5361,Z2153,Z2153⟩,⟨(R u88 Z2889 88),Z6460,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z391 88),Z3771,Z7322,(R u88 Z391 88)⟩,⟨Z1447,Z4754,Z1447,Z1447⟩,⟨Z2338,Z5707,Z2338,Z2338⟩,⟨(R u127 Z3062 127),Z6615,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,Z4032,Z7629,Z671⟩,⟨Z1800,Z5083,Z1800,Z1800⟩,⟨(R u113 Z2529 113),(R Z5963 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3194,(R Z6782 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z1025,(R (R Z4245 u20 20) u84 84),Z7743,Z1025⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5223 u20 20) u84 84),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2699 u84 84),(R (R Z6192 u82 82) u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3324,(R Z6911 u82 82),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R Z6916 u82 82),(R u1 Z6 1)⟩,⟨Z1049,(R (R Z4250 u20 20) u84 84),Z7756,Z1049⟩,⟨(R u102 Z1967 102),(R (R Z5230 u20 20) u84 84),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2712 49),(R Z6203 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3598,(R Z7198 u82 82),(R Z190 u84 84)⟩,⟨Z1282,(R Z4488 u106 106),Z1282,Z1282⟩,⟨Z2189,Z5378,Z2189,Z2189⟩,⟨(R u88 Z2900 88),Z6475,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z421 1),Z3799,(R Z7345 u94 94),(R u1 Z421 1)⟩,⟨Z1471,Z4766,Z1471,Z1471⟩,⟨Z2344,(R Z5769 u106 106),Z2344,Z2344⟩,⟨Z3079,Z6624,Z3079,Z3079⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z4124 u20 20) u84 84),(R Z7638 u94 94),(R Z693 u10 10)⟩,⟨Z1814,(R Z5108 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2534 113),Z5981,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3200,Z6791,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3399,(R Z6971 u94 94),(R u65 Z27 65)⟩,⟨Z1084,Z4298,Z7791,Z1084⟩,⟨Z2029,(R (R Z5255 u20 20) u84 84),Z2029,Z2029⟩,⟨Z2753,(R Z6252 u94 94),Z2753,Z2753⟩⟩,⟨⟨Z244,Z3661,(R Z7234 u82 82),Z244⟩,⟨(R Z1311 u10 10),Z4572,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2236,Z5412,Z2236,Z2236⟩,⟨(R u113 Z2953 113),(R Z6516 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z3842,(R Z7435 u94 94),(R u76 (R u74 Z499 74) 76)⟩,⟨Z1517,(R Z4792 u106 106),Z1517,Z1517⟩,⟨(R Z2372 u38 38),(R Z5821 u106 106),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3105,Z6680,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z735 15),Z4174,Z7664,(R u15 Z735 15)⟩,⟨Z1847,Z5166,Z1847,Z1847⟩,⟨(R u49 Z2551 49),Z6016,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3234 63),Z6826,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,Z6992,(R u65 Z65 65)⟩,⟨(R Z1153 u24 24),Z4372,Z7836,(R Z1153 u24 24)⟩,⟨Z2084,(R (R (R Z5292 u20 20) u84 84) u106 106),Z2084,Z2084⟩,⟨(R u102 Z2796 102),Z6312,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z300,Z3708,(R Z7252 u82 82),Z300⟩,⟨Z1356,(R Z4652 u106 106),Z1356,Z1356⟩,⟨Z2263,Z5550,Z2263,Z2263⟩,⟨Z2992,Z6553,Z2992,Z2992⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z3876,Z7481,(R u76 (R u74 Z593 74) 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4884 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5843 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3122,Z6707,Z3122,Z3122⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4199 u20 20) u84 84),(R Z7693 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1864,Z5191,Z1864,Z1864⟩,⟨(R u113 Z2623 113),Z6056,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3257 127),Z6845,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3553,Z7033,(R u65 Z129 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4420,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2134 u106 106),(R (R Z5310 u20 20) u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z2852 127),Z6432,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,Z3756,(R Z7284 u82 82),Z349⟩,⟨(R (R Z1418 u12 12) u20 20),Z4694,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2302,Z5639,Z2302,Z2302⟩,⟨(R u63 Z3030 63),Z6588,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z3982 u20 20) u84 84),Z7593,(R u15 Z634 15)⟩,⟨Z1765,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2514 49),Z5870,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3162 127),(R Z6752 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z4228 u20 20) u84 84) u106 106),(R Z7727 u94 94),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5209 u20 20) u84 84),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2670 u20 20),Z6092,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨(R u127 Z3296 127),Z6881,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3352,Z6930,(R u1 Z10 1)⟩,⟨Z1058,Z4260,Z7762,Z1058⟩,⟨(R u102 Z1975 102),(R (R Z5234 u20 20) u84 84),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2719 49),(R Z6215 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,(R Z7215 u82 82),(R u1 Z201 1)⟩,⟨Z1287,Z4496,Z1287,Z1287⟩,⟨Z2197,(R Z5390 u106 106),Z2197,Z2197⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6484,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3813,Z7361,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1493,(R (R Z4771 u20 20) u84 84),Z1493,Z1493⟩,⟨Z2349,Z5774,Z2349,Z2349⟩,⟨Z3086,Z6656,Z3086,Z3086⟩⟩,⟨⟨(R Z697 u10 10),Z4134,(R Z7642 u94 94),(R Z697 u10 10)⟩,⟨Z1820,Z5128,Z1820,Z1820⟩,⟨(R u113 Z2538 113),(R Z5988 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3209,Z6809,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,Z6979,(R u65 Z31 65)⟩,⟨Z1094,Z4316,Z7796,Z1094⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2766,Z6263,Z2766,Z2766⟩⟩,⟨⟨Z261,Z3668,(R (R Z7238 u82 82) u94 94),Z261⟩,⟨Z1318,Z4584,Z1318,Z1318⟩,⟨Z2241,Z5421,Z2241,Z2241⟩,⟨Z2965,(R Z6527 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z525 15),Z3849,(R Z7442 u94 94),(R u15 Z525 15)⟩,⟨(R Z1522 u32 32),Z4816,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2378,Z5826,Z2378,Z2378⟩,⟨Z3109,Z6687,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z741 15),Z4184,Z7679,(R u15 Z741 15)⟩,⟨(R u104 Z1851 104),(R Z5174 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2572 113),Z6024,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3239 63),(R Z6830 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z6999,Z88⟩,⟨(R u88 Z1159 88),Z4383,Z7843,(R u88 Z1159 88)⟩,⟨Z2095,(R (R (R Z5296 u20 20) u84 84) u106 106),Z2095,Z2095⟩,⟨Z2806,Z6336,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3722,(R Z7256 u82 82),(R u15 Z309 15)⟩,⟨Z1366,(R Z4657 u106 106),Z1366,Z1366⟩,⟨Z2274,(R Z5567 u106 106),Z2274,Z2274⟩,⟨Z3009,Z6560,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z601 76),Z3881,(R Z7567 u94 94),(R u76 Z601 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4892,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5848 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3126 63),(R Z6714 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4204 u20 20) u84 84),(R Z7700 u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,(R (R Z5195 u20 20) u84 84),Z1886,Z1886⟩,⟨(R u113 Z2634 113),Z6064,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3264,Z6852,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z148,Z3566,(R Z7173 u82 82),Z148⟩,⟨Z1239,Z4440,Z1239,Z1239⟩,⟨Z2139,Z5330,Z2139,Z2139⟩,⟨Z2870,Z6440,Z2870,Z2870⟩⟩,⟨⟨(R Z375 u40 40),Z3761,(R Z7288 u82 82),(R Z375 u40 40)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z4712,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2318,Z5686,Z2318,Z2318⟩,⟨(R u127 Z3045 127),Z6596,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4000,Z7604,(R u79 Z648 79)⟩,⟨Z1786,(R (R Z5070 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u49 Z2521 49),Z5918,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3166 127),(R Z6759 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z962,(R (R Z4236 u20 20) u84 84),(R Z7731 u94 94),Z962⟩,⟨(R u102 Z1955 102),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2684,(R Z6171 u82 82),Z2684,Z2684⟩,⟨Z3317,(R Z6902 u82 82),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,Z6937,(R u65 Z19 65)⟩,⟨Z1071,Z4274,Z7767,Z1071⟩,⟨(R Z1999 u40 40),(R (R Z5241 u20 20) u84 84),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2732 113),(R Z6223 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3639,(R Z7223 u82 82),(R u65 Z225 65)⟩,⟨Z1292,Z4504,Z1292,Z1292⟩,⟨Z2214,(R Z5398 u106 106),Z2214,Z2214⟩,⟨(R u49 Z2927 49),(R Z6495 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,Z7394,(R u65 Z447 65)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R (R Z4777 u20 20) u84 84) u106 106),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2355,Z5781,Z2355,Z2355⟩,⟨Z3092,Z6664,Z3092,Z3092⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4152,Z7647,(R (R Z721 u80 80) u94 94)⟩,⟨Z1827,Z5149,Z1827,Z1827⟩,⟨(R u49 Z2543 49),Z5996,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3224,Z6817,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R Z6983 u94 94),(R u1 Z36 1)⟩,⟨(R u88 Z1106 88),Z4340,Z7809,(R u88 Z1106 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R Z5274 u20 20) u84 84),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z2777 u38 38),Z6276,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3684,(R (R Z7243 u82 82) u94 94),(R u102 Z277 102)⟩,⟨Z1341,Z4632,Z1341,Z1341⟩,⟨Z2245,Z5472,Z2245,Z2245⟩,⟨Z2978,Z6535,Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3860,Z7449,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4832,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2388 102),Z5832,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3113,Z6695,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4191 u20 20) u84 84),Z7683,(R u79 Z751 79)⟩,⟨(R u104 Z1855 104),Z5179,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2594,(R Z6036 u82 82),Z2594,Z2594⟩,⟨(R u63 Z3247 63),(R Z6835 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3521,Z7006,(R u1 Z104 1)⟩,⟨(R Z1181 u95 95),Z4400,Z7847,(R Z1181 u95 95)⟩,⟨Z2105,(R (R Z5301 u20 20) u84 84),Z2105,Z2105⟩,⟨(R u63 Z2815 63),Z6411,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3733,(R Z7263 u82 82),(R u15 Z320 15)⟩,⟨Z1375,(R Z4664 u106 106),Z1375,Z1375⟩,⟨(R u76 Z2278 76),Z5573,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3015 u106 106),Z6568,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 Z611 76),Z3885,Z7577,(R u76 Z611 76)⟩,⟨(R Z1733 u38 38),Z4903,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2477,Z5855,Z2477,Z2477⟩,⟨(R u63 Z3137 63),Z6721,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z4213 u20 20) u84 84),(R Z7718 u94 94),(R Z886 u20 20)⟩,⟨(R Z1896 u38 38),(R (R (R Z5201 u20 20) u84 84) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2647,Z6072,Z2647,Z2647⟩,⟨(R u63 Z3269 63),Z6859,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3579,(R Z7189 u82 82),(R Z164 u20 20)⟩,⟨Z1259,Z4456,Z1259,Z1259⟩,⟨Z2147,Z5348,Z2147,Z2147⟩,⟨(R (R Z2884 u24 24) u40 40),Z6455,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3765,(R Z7292 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨(R u96 Z1433 96),Z4724,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2327,Z5694,Z2327,Z2327⟩,⟨(R u127 Z3056 127),Z6608,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4020,Z7624,(R u79 Z659 79)⟩,⟨Z1791,Z5076,Z1791,Z1791⟩,⟨(R u113 Z2526 113),Z5950,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3184,(R Z6763 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4240 u20 20) u84 84),Z7738,(R Z967 u84 84)⟩,⟨(R u102 Z1959 102),(R (R Z5220 u20 20) u84 84),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2696 u84 84),(R Z6184 u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3321,(R Z6907 u82 82),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,Z6944,(R u65 Z23 65)⟩,⟨Z1076,Z4290,Z7786,Z1076⟩,⟨(R u104 Z2007 104),(R (R Z5246 u20 20) u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2743 113),(R Z6231 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3645,(R Z7229 u82 82),(R u65 Z233 65)⟩,⟨Z1299,Z4560,Z1299,Z1299⟩,⟨Z2224,Z5404,Z2224,Z2224⟩,⟨(R u113 Z2943 113),(R Z6503 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z3829,Z7424,(R u76 (R u74 Z486 74) 76)⟩,⟨Z1507,(R (R Z4781 u20 20) u84 84),Z1507,Z1507⟩,⟨Z2364,Z5788,Z2364,Z2364⟩,⟨Z3096,Z6672,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z730 15),Z4168,Z7651,(R u15 Z730 15)⟩,⟨Z1834,Z5154,Z1834,Z1834⟩,⟨(R u49 Z2547 49),Z6008,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R Z3228 u94 94),Z6821,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R Z6988 u94 94),(R u1 Z42 1)⟩,⟨Z1129,Z4356,Z7816,Z1129⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5288 u20 20) u84 84),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u102 Z2789 102),Z6288,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3699,(R (R Z7247 u82 82) u94 94),(R u102 Z288 102)⟩,⟨Z1349,Z4648,Z1349,Z1349⟩,⟨Z2253,Z5545,Z2253,Z2253⟩,⟨Z2986,Z6547,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z551 79),Z3868,Z7459,(R u79 Z551 79)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),Z4866,(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96)⟩,⟨Z2401,(R Z5839 u106 106),Z2401,Z2401⟩,⟨Z3118,Z6700,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4195 u20 20) u84 84),Z7687,(R u15 Z760 15)⟩,⟨Z1860,Z5187,Z1860,Z1860⟩,⟨(R u49 Z2609 49),Z6044,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3251 127),Z6839,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,Z7028,(R u65 Z118 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4408,Z7851,(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2128,(R (R Z5305 u20 20) u84 84),Z2128,Z2128⟩,⟨(R u127 Z2840 127),Z6419,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3745,(R Z7278 u82 82),(R u79 Z341 79)⟩,⟨(R Z1392 u95 95),Z4676,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2289 u106 106),Z5583,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3019 63),Z6580,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z620 15),Z3950,(R Z7585 u94 94),(R u15 Z620 15)⟩,⟨(R Z1737 u38 38),(R (R Z5060 u20 20) u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2503 u80 80),Z5863,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨(R u127 Z3151 127),Z6728,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z917,(R (R Z4222 u20 20) u84 84),(R Z7723 u94 94),Z917⟩,⟨(R u102 Z1901 102),(R (R Z5205 u20 20) u84 84),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2658,Z6084,Z2658,Z2658⟩,⟨(R u127 Z3292 127),Z6875,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3591,(R Z7193 u82 82),(R u76 Z172 76)⟩,⟨Z1267,Z4474,Z1267,Z1267⟩,⟨(R Z2159 u10 10),Z5374,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u88 Z2892 88),Z6463,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 Z392 104),Z3773,Z7333,(R u104 Z392 104)⟩,⟨Z1452,Z4756,Z1452,Z1452⟩,⟨Z2339,(R Z5761 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3063 127),Z6616,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z685,Z4048,Z7631,Z685⟩,⟨Z1808,Z5084,Z1808,Z1808⟩,⟨(R u113 Z2530 113),(R Z5964 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3195,Z6783,Z3195,Z3195⟩⟩,⟨⟨Z1038,(R (R Z4246 u20 20) u84 84),Z7744,Z1038⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5225 u20 20) u84 84),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2700,(R Z6195 u82 82),Z2700,Z2700⟩,⟨Z3325,(R Z6912 u82 82),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38274 ok38274)
