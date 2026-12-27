import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s19487 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347764326416) (lf 90117) (lf 90117)) (node (lf 129754989936780) (lf 882810541465698342) (lf 129754989936780) (lf 129754989936780)) (node (lf 778319) (lf 9002857885863061717048) (lf 778319) (lf 778319)) (lf 3326247)) (node (node (lf 15944059559947) (lf 12080611356) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524279136281) (lf 1044957723190165586) (lf 66524279136281) (lf 66524279136281)) (lf 7181262891) (lf 3211625)) (node (node (lf 3691175955) (lf 1116992771199598646) (lf 3691175955) (lf 3691175955)) (node (lf 1613893) (lf 8560172030501967134728) (lf 1613893) (lf 1613893)) (lf 16443547829) (lf 10939121692)) (node (node (lf 1237135) (lf 1044909887320743944) (lf 1237135) (lf 1237135)) (node (lf 114912858300615) (lf 7453367392674450538516) (lf 114912858300615) (lf 114912858300615)) (lf 2105583) (lf 117658683654230))) (node (node (node (lf 1409359877) (lf 1116976278525034520) (lf 1409359877) (lf 1409359877)) (node (lf 100617462112403) (lf 846777891391242296) (lf 100617462112403) (lf 100617462112403)) (node (lf 1925351) (lf 9003056044246666379320) (lf 1925351) (lf 1925351)) (lf 3506487)) (node (node (lf 13892706443) (lf 100067638165550) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 6789068426640514777096) (lf 1531963) (lf 1531963)) (lf 1639378441600868452) (lf 3342709)) (node (node (lf 1677910037) (lf 113258019799104) (lf 1677910037) (lf 1677910037)) (node (lf 663623) (lf 9003074032256896827400) (lf 663623) (lf 663623)) (lf 16577781975) (lf 10939482158)) (node (node (lf 303139) (lf 909804096918732812) (lf 303139) (lf 303139)) (node (lf 6510223377) (lf 882806686598234148) (lf 6510223377) (lf 6510223377)) (lf 8658034801) (lf 963853888912556048))) (node (node (node (lf 2617368583) (lf 837753101091291160) (lf 2617368583) (lf 2617368583)) (node (lf 103916265447573) (lf 1044942878508122180) (lf 103916265447573) (lf 103916265447573)) (node (lf 7852564517) (lf 9002902928456405270596) (lf 7852564517) (lf 7852564517)) (lf 3522881)) (node (node (lf 3422740499) (lf 8322236462) (lf 3422740499) (lf 3422740499)) (node (lf 9224227824150620029082) (lf 1062924286098178056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13577380161132323209296) (lf 10939293742)) (node (node (lf 828750302635262088) (lf 117655261151318) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1663051) (lf 9002839847275296391180) (lf 1663051) (lf 1663051)) (lf 136905641238713) (lf 12080930912)) (node (node (lf 10847144907794593103878) (lf 909808494965243924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161584277) (lf 1098992666072973348) (lf 14161584277) (lf 14161584277)) (lf 3211529) (lf 7516569616))) (node (node (node (lf 83572078723204) (lf 83571206127640) (lf 83572078723204) (lf 83572078723204)) (node (lf 65424633258023) (lf 945866978798223434) (lf 65424633258023) (lf 65424633258023)) (node (lf 16040911015) (lf 9003074071839315427408) (lf 16040911015) (lf 16040911015)) (lf 3277139)) (node (node (lf 1243006692703223812) (lf 136351522422848) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 516143) (lf 6936804508817045258248) (lf 516143) (lf 516143)) (lf 16846315731) (lf 136350381572112)) (node (node (lf 85835946946058649289785356) (lf 74773166325768) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663117) (lf 882786895388770324) (lf 1663117) (lf 1663117)) (lf 68727732019261) (lf 102265520865338)) (node (node (lf 58827831894059) (lf 111063492804644) (lf 58827831894059) (lf 58827831894059)) (node (lf 794711) (lf 7674737340853250474026) (lf 794711) (lf 794711)) (lf 3522845) (lf 6442975248)))) (node (node (node (node (lf 155659) (lf 83567178907672) (lf 155659) (lf 155659)) (node (lf 11142328850567594852366) (lf 909832139229970470) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 876645) (lf 7748515317645549535288) (lf 876645) (lf 876645)) (lf 3326251)) (node (node (lf 1206980094371930122) (lf 102261024309276) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11511308769138242404376) (lf 1099005865245966440) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 16040943787) (lf 3342701)) (node (node (lf 10268893331) (lf 1116992771199860790) (lf 10268893331) (lf 10268893331)) (node (lf 56630687883271) (lf 8560181037701221892104) (lf 56630687883271) (lf 56630687883271)) (lf 8121147479) (lf 10939269148)) (node (node (lf 2214830105) (lf 1098983321566609416) (lf 2214830105) (lf 2214830105)) (node (lf 8191291231262545068174) (lf 9002893894868871446548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056431) (lf 10939662426))) (node (node (node (lf 2483134469) (lf 963869286505037848) (lf 2483134469) (lf 2483134469)) (node (lf 133603213631667) (lf 882810542942093372) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990891) (lf 7748515319844572790844) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 18143082815497) (lf 12080611374) (lf 18143082815497) (lf 18143082815497)) (node (lf 33539064422427) (lf 7674512142180183867400) (lf 33539064422427) (lf 33539064422427)) (lf 7584211047) (lf 3219847)) (node (node (lf 1677893641) (lf 136347495694400) (lf 1677893641) (lf 1677893641)) (node (lf 581641) (lf 7674512144379207122956) (lf 581641) (lf 581641)) (lf 2039929) (lf 136350381572142)) (node (node (lf 1368227) (lf 1044940126306500620) (lf 1368227) (lf 1368227)) (node (lf 12470512453668972421186) (lf 882808885621522468) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 8657969217) (lf 83571205406736))) (node (node (node (lf 9597689991) (lf 83569326686232) (lf 9597689991) (lf 9597689991)) (node (lf 846777897163571348) (lf 1062957271447494724) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15638241477) (lf 7748569367438147846212) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 10134659219) (lf 8322416686) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 7231889363602151653384) (lf 68723839311931) (lf 68723839311931)) (lf 8255348851) (lf 10939662403)) (node (node (lf 3959660571) (lf 7516979290) (lf 3959660571) (lf 3959660571)) (node (lf 12175328513094792527882) (lf 7674728317161321299980) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1121531563521933496) (lf 12080611363)) (node (node (lf 1035927981061849222) (lf 1044916484390510612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 2007189) (lf 7231889380094826070054) (lf 2007189) (lf 2007189)) (lf 3293453) (lf 12080119824))) (node (node (node (lf 2885787659) (lf 4295344156) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957927) (lf 1062960569982378058) (lf 101717107957927) (lf 101717107957927)) (lf 9076870068535266164902) (lf 3490139)) (node (node (lf 10268876947) (lf 12080382042) (lf 10268876947) (lf 10268876947)) (node (lf 11806492703664705601592) (lf 7748461248061741924360) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 2007157) (lf 83567178965016)) (node (node (lf 270351) (lf 828737104602660872) (lf 270351) (lf 270351)) (node (lf 14027366541) (lf 7231871355800711905300) (lf 14027366541) (lf 14027366541)) (lf 68727329366077) (lf 102265521143866)) (node (node (lf 12550758539) (lf 115461539381284) (lf 12550758539) (lf 12550758539)) (node (lf 712729) (lf 7231970451485188653106) (lf 712729) (lf 712729)) (lf 3473695) (lf 963883575726948368)))) (node (node (node (node (lf 1106053) (lf 1116976278524887064) (lf 1106053) (lf 1106053)) (node (lf 63225878470707) (lf 1098983323579875366) (lf 63225878470707) (lf 63225878470707)) (node (lf 942183) (lf 7674737348549831868472) (lf 942183) (lf 942183)) (lf 3522863)) (node (node (lf 1155205) (lf 7516717084) (lf 1155205) (lf 1155205)) (node (lf 12416639129) (lf 5460866824533992112136) (lf 12416639129) (lf 12416639129)) (lf 9224444023324234301610) (lf 3457393)) (node (node (lf 12282159251) (lf 102261024358458) (lf 12282159251) (lf 12282159251)) (node (lf 127007486173319) (lf 7748569334452799012872) (lf 127007486173319) (lf 127007486173319)) (lf 7986798647) (lf 10939662364)) (node (node (lf 2214797329) (lf 105012755988492) (lf 2214797329) (lf 2214797329)) (node (lf 1712209) (lf 9002947938064399990804) (lf 1712209) (lf 1712209)) (lf 1958111) (lf 136350381572192))) (node (node (node (lf 4630814725) (lf 6863008534118911098904) (lf 4630814725) (lf 4630814725)) (node (lf 8929061900174174208146) (lf 909834889686761540) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7315726437) (lf 8560181066288524214332) (lf 7315726437) (lf 7315726437)) (lf 3522875)) (node (node (lf 10035389081661512728588) (lf 102261024309294) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 94905178124558541550665754) (lf 765686706262540296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449731119) (lf 3539325)) (node (node (lf 84122774184073) (lf 136347764326464) (lf 84122774184073) (lf 84122774184073)) (node (lf 5436383241) (lf 1044912086343516172) (lf 5436383241) (lf 5436383241)) (lf 70926621122617) (lf 102266662314042)) (node (node (lf 160535408844834) (lf 1098955282677751820) (lf 160535408844834) (lf 160535408844834)) (node (lf 16309215443) (lf 936856480001851428) (lf 16309215443) (lf 16309215443)) (lf 3219847) (lf 4295196688))) (node (node (node (lf 13355901063) (lf 963853889584152600) (lf 13355901063) (lf 13355901063)) (node (lf 1098981675520925844) (lf 1004417079401119814) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 7047274535) (lf 8707908145663846449220) (lf 7047274535) (lf 7047274535)) (lf 3260747)) (node (node (lf 12013756563) (lf 100067638509622) (lf 12013756563) (lf 12013756563)) (node (lf 1423205656265465914) (lf 9002776794681489833992) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 8255332435) (lf 12080930832)) (node (node (lf 6107389979) (lf 136347764326512) (lf 6107389979) (lf 6107389979)) (node (lf 14027415749) (lf 7674737324360576057356) (lf 14027415749) (lf 14027415749)) (lf 8389615707) (lf 100066497396790)) (node (node (lf 15637880999) (lf 105014769303588) (lf 15637880999) (lf 15637880999)) (node (lf 5839151175) (lf 8707745999584586399782) (lf 5839151175) (lf 5839151175)) (lf 3490065) (lf 12080611344))) (node (node (node (lf 9597722763) (lf 136347495284764) (lf 9597722763) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 1044949475577888848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16712016103) (lf 3473761)) (node (node (lf 12147957909) (lf 136351522422896) (lf 12147957909) (lf 12147957909)) (node (lf 565315) (lf 7231970428395444469768) (lf 565315) (lf 565315)) (lf 1675407238955417700) (lf 963877532842246168)) (node (node (lf 86441664369572614215221262) (lf 891817738707189768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1941701) (lf 7674674278363839266836) (lf 1941701) (lf 1941701)) (lf 1056879) (lf 10939531328)) (node (node (lf 1053944578863022218) (lf 129755190755364) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8120967193) (lf 7674728338052042227762) (lf 8120967193) (lf 8120967193)) (lf 3195173) (lf 117654187327504)))) (node (node (node (node (lf 1204359) (lf 927825091356901400) (lf 1204359) (lf 1204359)) (node (lf 11289920813158002606098) (lf 1098971775352168490) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1892581) (lf 8560226100085774745656) (lf 1892581) (lf 1892581)) (lf 3277107)) (node (node (lf 5301739535) (lf 136347495694364) (lf 5301739535) (lf 5301739535)) (node (lf 16711622837) (lf 7674476113383164837896) (lf 16711622837) (lf 16711622837)) (lf 13429788193594314408036) (lf 3178869)) (node (node (lf 14429905047) (lf 102261024571450) (lf 14429905047) (lf 14429905047)) (node (lf 1035945575395639430) (lf 8560235080896750436360) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16712130775) (lf 102265520603182)) (node (node (lf 6509830161) (lf 882810539720867852) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192783) (lf 936839987327189028) (lf 62128917192783) (lf 62128917192783)) (lf 8658067577) (lf 83564762955792))) (node (node (node (lf 10000375941) (lf 9150404799263056248856) (lf 10000375941) (lf 10000375941)) (node (lf 134702591025331) (lf 936856481008582724) (lf 134702591025331) (lf 134702591025331)) (node (lf 7852630117) (lf 9003056046445689634876) (lf 7852630117) (lf 7852630117)) (lf 3408193)) (node (node (lf 1543675923) (lf 7516717102) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 882780298319003656) (lf 102816351084699) (lf 102816351084699)) (lf 70926084186217) (lf 3506559)) (node (node (lf 720660063086346376) (lf 113257214640206) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 860241) (lf 6936777489418304241676) (lf 860241) (lf 860241)) (lf 8121032761) (lf 113261778591822)) (node (node (lf 1368103) (lf 882810540257738772) (lf 1368103) (lf 1368103)) (node (lf 1728709) (lf 936857579513495588) (lf 1728709) (lf 1728709)) (lf 3318163) (lf 12079972368))) (node (node (node (lf 1677860873) (lf 83570400690200) (lf 1677860873) (lf 1677860873)) (node (lf 31339772698647) (lf 1062958370959122502) (lf 31339772698647) (lf 31339772698647)) (node (lf 16040927463) (lf 8707800060372300988486) (lf 16040927463) (lf 16040927463)) (lf 3490127)) (node (node (lf 15944596496403) (lf 102266661896250) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564735) (lf 7748434226463977652232) (lf 1564735) (lf 1564735)) (lf 16443662547) (lf 113260637044752)) (node (node (lf 15944730714125) (lf 630578720997998600) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663173) (lf 9002947933666353479692) (lf 1663173) (lf 1663173)) (lf 16846315707) (lf 100066497888310)) (node (node (lf 1908873) (lf 107764957872164) (lf 1908873) (lf 1908873)) (node (lf 999917328870719638) (lf 7305793452179133595690) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293461) (lf 1116992771199516688))) (node (node (node (lf 11476885643) (lf 12080119836) (lf 11476885643) (lf 11476885643)) (node (lf 9076653868811560468630) (lf 1062972121565462608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315742795) (lf 3162467)) (node (node (lf 1677910035) (lf 9150422830154240180278) (lf 1677910035) (lf 1677910035)) (node (lf 1614019) (lf 9002857859474782650376) (lf 1614019) (lf 1614019)) (lf 16443662517) (lf 89620399128600)) (node (node (lf 1564833) (lf 936853734980976648) (lf 1564833) (lf 1564833)) (node (lf 1695823) (lf 7674692292762348781588) (lf 1695823) (lf 1695823)) (lf 909407) (lf 8322048064)) (node (node (lf 1548429) (lf 860285396503117862) (lf 1548429) (lf 1548429)) (node (lf 12765696389844702937114) (lf 8560226096787239862322) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326245) (lf 7516979216))))) (node (node (node (node (node (lf 155653) (lf 83565970948120) (lf 155653) (lf 155653)) (node (lf 25841409253391) (lf 882796792805621798) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827031) (lf 7305793459875714990136) (lf 1827031) (lf 1827031)) (lf 3162411)) (node (node (lf 15944059559941) (lf 837769590141796380) (lf 15944059559941) (lf 15944059559941)) (node (lf 66524816023577) (lf 1098993770618060882) (lf 66524816023577) (lf 66524816023577)) (lf 16846266603) (lf 3178861)) (node (node (lf 3691175943) (lf 100063880151094) (lf 3691175943) (lf 3691175943)) (node (lf 1459221259480481796) (lf 8707745983091911983112) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1117027414004498612) (lf 12080930844)) (node (node (lf 1564823) (lf 1044957718224109576) (lf 1564823) (lf 1564823)) (node (lf 131405666967751) (lf 7674728321559367811092) (lf 131405666967751) (lf 131405666967751)) (lf 2105567) (lf 117660831187030))) (node (node (node (lf 2483101701) (lf 83571205586968) (lf 2483101701) (lf 2483101701)) (node (lf 133602945179827) (lf 882806686598291512) (lf 133602945179827) (lf 133602945179827)) (node (lf 1990887) (lf 9003074058645175894072) (lf 1990887) (lf 1990887)) (lf 3178809)) (node (node (lf 13892706439) (lf 102266661453870) (lf 13892706439) (lf 13892706439)) (node (lf 33539064487979) (lf 6936642379230459625480) (lf 33539064487979) (lf 33539064487979)) (lf 1941739) (lf 3252619)) (node (node (lf 31337759301641) (lf 117654187327552) (lf 31337759301641) (lf 31337759301641)) (node (lf 7047094343) (lf 666609713080860684) (lf 7047094343) (lf 7047094343)) (lf 16577781943) (lf 7516569635)) (node (node (lf 319523) (lf 936825694683004940) (lf 319523) (lf 319523)) (node (lf 7583965201) (lf 936849882931986468) (lf 7583965201) (lf 7583965201)) (lf 8658034785) (lf 83569326358544))) (node (node (node (lf 2617434119) (lf 9150422813661565763608) (lf 2617434119) (lf 2617434119)) (node (lf 134702859493557) (lf 1044942872669577284) (lf 134702859493557) (lf 134702859493557)) (node (lf 6778560549) (lf 7674755369545411149892) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 3422773267) (lf 7516979246) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150619963546) (lf 1098953083654012936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13577380161132188991568) (lf 10939293760)) (node (node (lf 1269787) (lf 1117010363385905238) (lf 1269787) (lf 1269787)) (node (lf 50033081278475) (lf 7231970430594467725324) (lf 50033081278475) (lf 50033081278475)) (lf 1153058410315284712) (lf 13087703136)) (node (node (lf 10847144912192639614982) (lf 936830092729516052) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16443400341) (lf 1062977062656868388) (lf 16443400341) (lf 16443400341)) (lf 3293449) (lf 8321875984))) (node (node (node (lf 1138699) (lf 1116976278794076184) (lf 1138699) (lf 1138699)) (node (lf 65424633258007) (lf 1044946177043005514) (lf 65424633258007) (lf 65424633258007)) (node (lf 16577781959) (lf 9003074072938827055186) (lf 16577781959) (lf 16577781959)) (lf 3293523)) (node (node (lf 1243008891726479364) (lf 12080611392) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564859) (lf 7231952413996934955016) (lf 1564859) (lf 1564859)) (lf 16846315699) (lf 10939760656)) (node (node (lf 10478020867438799962132) (lf 860278797419986952) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15906463885) (lf 936830091722522644) (lf 15906463885) (lf 15906463885)) (lf 70926889558125) (lf 102265520914490)) (node (node (lf 10994520702000933650442) (lf 111057050353700) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8120967255) (lf 8560181056392919564330) (lf 8120967255) (lf 8120967255)) (lf 3359007) (lf 7516717072)))) (node (node (node (node (lf 548875) (lf 963853888912588824) (lf 548875) (lf 548875)) (node (lf 11142328850567594819598) (lf 945860936248999974) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 942181) (lf 8560172056890246201400) (lf 942181) (lf 942181)) (lf 3359023)) (node (node (lf 1206980094170578948) (lf 102262098051100) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1405189058262908952) (lf 1099005860212703327) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 16846250187) (lf 3285391)) (node (node (lf 10268893319) (lf 1116992771199991862) (lf 10268893319) (lf 10268893319)) (node (lf 98531217821735768159698950) (lf 8707754990291166740488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121147447) (lf 117658683621404)) (node (node (lf 2214830097) (lf 1098953083654496264) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092566125297806) (lf 7674737328758622568468) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023663) (lf 136350381572186))) (node (node (node (lf 4630618117) (lf 98966247833624) (lf 4630618117) (lf 4630618117)) (node (lf 6863008549520194945170) (lf 1044940129527726140) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1925315) (lf 8560172059089269456956) (lf 1925315) (lf 1925315)) (lf 3391803)) (node (node (lf 44531361882121) (lf 100059853537326) (lf 44531361882121) (lf 44531361882121)) (node (lf 67624059232299) (lf 8559955857719852957704) (lf 67624059232299) (lf 67624059232299)) (lf 7584211023) (lf 3375485)) (node (node (lf 3825410069) (lf 8322285632) (lf 3825410069) (lf 3825410069)) (node (lf 7047012361) (lf 801717702841630732) (lf 7047012361) (lf 7047012361)) (lf 66528440393785) (lf 10939760686)) (node (node (lf 1400995) (lf 1044912086343999500) (lf 1400995) (lf 1400995)) (node (lf 12470404365078690807826) (lf 936852081955274788) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 8657838145) (lf 3087237136))) (node (node (node (lf 10134560903) (lf 83570400428056) (lf 10134560903) (lf 10134560903)) (node (lf 1098981675520925874) (lf 1098986074036666436) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16443613413) (lf 8560226106682844512324) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 10403094675) (lf 136347764326446) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860061) (lf 7305676339897124077576) (lf 68723570860061) (lf 68723570860061)) (lf 7852679251) (lf 10939760707)) (node (node (lf 6107144219) (lf 8322285658) (lf 6107144219) (lf 6107144219)) (node (lf 15772278987) (lf 8560172032700990390284) (lf 15772278987) (lf 15772278987)) (lf 1153058410315186360) (lf 12080930940)) (node (node (lf 1515687) (lf 1044957719029415956) (lf 1515687) (lf 1515687)) (node (lf 16443285653) (lf 7231952430489609371686) (lf 16443285653) (lf 16443285653)) (lf 3375377) (lf 12080381968))) (node (node (node (lf 5033271307) (lf 6040174620) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669491) (lf 1098989367538212938) (lf 135802102669491) (lf 135802102669491)) (lf 1908841) (lf 3318163)) (node (node (lf 12147925139) (lf 12080513120) (lf 12147925139) (lf 12147925139)) (node (lf 96718788228421268288241696) (lf 8560117987306438590472) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13724936103172250681444) (lf 89620398735384)) (node (node (lf 221207) (lf 882810539452432392) (lf 221207) (lf 221207)) (node (lf 1941713) (lf 7231889370199221420052) (lf 1941713) (lf 1941713)) (lf 114852675792889672658419772) (lf 113260637044800)) (node (node (lf 15772115115) (lf 115455096930340) (lf 15772115115) (lf 15772115115)) (node (lf 8120885273) (lf 8560136024794692288562) (lf 8120885273) (lf 8120885273)) (lf 3490079) (lf 113256140750864)))) (node (node (node (node (lf 1138821) (lf 83571205439512) (lf 1138821) (lf 1138821)) (node (lf 63225878437907) (lf 882810541734133802) (lf 63225878437907) (lf 63225878437907)) (node (lf 942187) (lf 8560181064089500958776) (lf 942187) (lf 942187)) (lf 3162419)) (node (node (lf 1171471) (lf 136347495432220) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 630578717038575624) (lf 16711622839) (lf 16711622839)) (lf 1941613) (lf 3482023)) (node (node (lf 14429642899) (lf 102262098100282) (lf 14429642899) (lf 14429642899)) (node (lf 1035945575865442498) (lf 8560226073697495678984) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7986667575) (lf 10939760668)) (node (node (lf 4362346521) (lf 76972189581324) (lf 4362346521) (lf 4362346521)) (node (lf 6510223439) (lf 8707908119275567382548) (lf 6510223439) (lf 6510223439)) (lf 1958079) (lf 136352529055840))) (node (node (node (lf 9463472261) (lf 819738699360550936) (lf 9463472261) (lf 9463472261)) (node (lf 8929061901273685835922) (lf 909834883244310596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852597349) (lf 9002920938456868274236) (lf 7852597349) (lf 7852597349)) (lf 3277117)) (node (node (lf 10035389081661512728584) (lf 102262098051118) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 94905178124558541550600218) (lf 801715503818375176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040943823) (lf 3359103)) (node (node (lf 88520954912905) (lf 963883576398102606) (lf 88520954912905) (lf 88520954912905)) (node (lf 860229) (lf 1062926485121433612) (lf 860229) (lf 860229)) (lf 8121131113) (lf 102266661527610)) (node (node (lf 1315106069256880132) (lf 105013292859412) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14430134419) (lf 1044942872669356068) (lf 14430134419) (lf 14430134419)) (lf 3260675) (lf 6442680336))) (node (node (node (lf 13356032135) (lf 963853890657894424) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 1044943978019749958) (lf 1499191) (lf 1499191)) (node (lf 7986798663) (lf 9003056050843736145988) (lf 7986798663) (lf 7986798663)) (lf 3293515)) (node (node (lf 14161436819) (lf 100067638640694) (lf 14161436819) (lf 14161436819)) (node (lf 1423205656064114716) (lf 6936777487219280986120) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 7718199347) (lf 100066497314832)) (node (node (lf 12550627475) (lf 105014501302310) (lf 12550627475) (lf 12550627475)) (node (lf 1712331) (lf 8560181039900245147660) (lf 1712331) (lf 1712331)) (lf 8389615675) (lf 927841589735833654)) (node (node (lf 15637733513) (lf 105015306240036) (lf 15637733513) (lf 15637733513)) (node (lf 135804116164807) (lf 7231925411090868355114) (lf 135804116164807) (lf 135804116164807)) (lf 3522833) (lf 100059853537296))) (node (node (node (lf 10403029131) (lf 8321875996) (lf 10403029131) (lf 10403029131)) (node (lf 9076653869361651925158) (lf 1044949469739343952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16712016101) (lf 3490145)) (node (node (lf 12147925125) (lf 12080611440) (lf 12147925125) (lf 12147925125)) (node (lf 581699) (lf 7674692286165279014920) (lf 581699) (lf 581699)) (lf 1675407239156768868) (lf 89620398948376)) (node (node (lf 1319067) (lf 891787499385962504) (lf 1319067) (lf 1319067)) (node (lf 1613965) (lf 8560117993903508357140) (lf 1613965) (lf 1613965)) (lf 1056863) (lf 10939662400)) (node (node (lf 1548459) (lf 134153237332004) (lf 1548459) (lf 1548459)) (node (lf 991257) (lf 8560172053591711318066) (lf 991257) (lf 991257)) (lf 3227941) (lf 117655261069328)))) (node (node (node (node (lf 1204363) (lf 963853888912736280) (lf 1204363) (lf 1204363)) (node (lf 11289920815357025861650) (lf 846774592856358962) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1925349) (lf 8707800052675719594040) (lf 1925349) (lf 1925349)) (lf 3309875)) (node (node (lf 3154239499) (lf 8322285596) (lf 3154239499) (lf 3154239499)) (node (lf 136901614280857) (lf 8559919828922833928200) (lf 136901614280857) (lf 136901614280857)) (lf 1639371844329750628) (lf 3228021)) (node (node (lf 1253401) (lf 102262903668794) (lf 1253401) (lf 1253401)) (node (lf 581701) (lf 9002956938666584981512) (lf 581701) (lf 581701)) (lf 16712130743) (lf 4295344163)) (node (node (lf 6510092321) (lf 882782499154460684) (lf 6510092321) (lf 6510092321)) (node (lf 53331750412305) (lf 846770192460890148) (lf 53331750412305) (lf 53331750412305)) (lf 8658067569) (lf 98966247243792))) (node (node (node (lf 882786900221427845) (lf 819738703387082776) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 103915996995733) (lf 1004417079266902084) (lf 103915996995733) (lf 103915996995733)) (node (lf 7315693637) (lf 9003074060844199149628) (lf 7315693637) (lf 7315693637)) (lf 3440961)) (node (node (lf 1812111379) (lf 136347495432238) (lf 1812111379) (lf 1812111379)) (node (lf 138001260109995) (lf 891787497707962376) (lf 138001260109995) (lf 138001260109995)) (lf 62129722695761) (lf 3539327)) (node (node (lf 828750302635278484) (lf 1117005965339394126) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 663561) (lf 7231925394598193938444) (lf 663561) (lf 663561)) (lf 136905775554793) (lf 117659825102934)) (node (node (lf 30239724199943) (lf 882786897200971796) (lf 30239724199943) (lf 30239724199943)) (node (lf 2007251) (lf 1044943972181000228) (lf 2007251) (lf 2007251)) (lf 3326211) (lf 102258474074128))) (node (node (node (lf 9739988966106397196292) (lf 1116976278525444120) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 65424767508519) (lf 1098987168514957382) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577798375) (lf 9002947965552190685254) (lf 16577798375) (lf 16577798375)) (lf 3539279)) (node (node (lf 15944596496389) (lf 102266661994554) (lf 15944596496389) (lf 15944596496389)) (node (lf 532543) (lf 8560090965708674318344) (lf 532543) (lf 532543)) (lf 16443662515) (lf 117658683621392)) (node (node (lf 18143888187405) (lf 860268901815189512) (lf 18143888187405) (lf 18143888187405)) (node (lf 15906463941) (lf 9003056020057410568204) (lf 15906463941) (lf 15906463941)) (lf 16846250171) (lf 102265520652346)) (node (node (lf 127555698213000) (lf 107758515421220) (lf 127555698213000) (lf 127555698213000)) (node (lf 1108007568553951382) (lf 7674728333653995716650) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326229) (lf 102258876825616))) (node (node (node (lf 13624500363) (lf 12080381980) (lf 13624500363) (lf 13624500363)) (node (lf 1515577) (lf 1098992666073096272) (lf 1515577) (lf 1515577)) (lf 7315742763) (lf 3228003)) (node (node (lf 1677910023) (lf 837769594571014198) (lf 1677910023) (lf 1677910023)) (node (lf 1630403) (lf 7305793433487435923464) (lf 1630403) (lf 1630403)) (lf 16712114405) (lf 1116982327987077144)) (node (node (lf 1826977) (lf 1004417075240370184) (lf 1826977) (lf 1826977)) (node (lf 44535523139655) (lf 8560136008302017871892) (lf 44535523139655) (lf 44535523139655)) (lf 115457138689183988937637950) (lf 113260637192270)) (node (node (lf 1941693) (lf 860288695038050342) (lf 1941693) (lf 1941693)) (node (lf 794719) (lf 8707908135768241799218) (lf 794719) (lf 794719)) (lf 3162407) (lf 136347495694352))))) (node (node (node (node (node (lf 90119) (lf 819738698689249304) (lf 90119) (lf 90119)) (node (lf 61026049810471) (lf 1004410480183771174) (lf 61026049810471) (lf 61026049810471)) (node (lf 1827023) (lf 7453367412465659838520) (lf 1827023) (lf 1827023)) (lf 3244331)) (node (node (lf 9887580933094851559428) (lf 100059853537308) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1405158271937331224) (lf 1062977068226936936) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 15906726059) (lf 3244397)) (node (node (lf 5838659591) (lf 963870382258569270) (lf 5838659591) (lf 5838659591)) (node (lf 1876165) (lf 9002893888271801679880) (lf 1876165) (lf 1876165)) (lf 2023543) (lf 100066497314844)) (node (node (lf 1826967) (lf 1062954524547579912) (lf 1826967) (lf 1826967)) (node (lf 114912858267791) (lf 8560172037099036901396) (lf 114912858267791) (lf 114912858267791)) (lf 2105535) (lf 117658683834454))) (node (node (node (lf 4630585349) (lf 819754098428919832) (lf 4630585349) (lf 4630585349)) (node (lf 102816485367955) (lf 882810542673657912) (lf 102816485367955) (lf 102816485367955)) (node (lf 1892547) (lf 7305793462074738245692) (lf 1892547) (lf 1892547)) (lf 3211577)) (node (node (lf 113259295359110) (lf 12080119854) (lf 113259295359110) (lf 113259295359110)) (node (lf 33539064487963) (lf 7231790284410349322248) (lf 33539064487963) (lf 33539064487963)) (lf 1941733) (lf 3449251)) (node (node (lf 31338296188949) (lf 1117010363385823296) (lf 31338296188949) (lf 31338296188949)) (node (lf 5436399625) (lf 6936642381429482881036) (lf 5436399625) (lf 5436399625)) (lf 16577650871) (lf 10939662382)) (node (node (lf 352291) (lf 1004417075508805644) (lf 352291) (lf 352291)) (node (lf 62128917192721) (lf 1044936275599491108) (lf 62128917192721) (lf 62128917192721)) (lf 8658034753) (lf 83570400100368))) (node (node (node (lf 4765048839) (lf 837753101896597528) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 1044957722250641476) (lf 134702591025301) (lf 134702591025301)) (node (lf 15906709733) (lf 8560199085085080240196) (lf 15906709733) (lf 15906709733)) (lf 3178821)) (node (node (lf 5570256915) (lf 136347495694382) (lf 5570256915) (lf 5570256915)) (node (lf 1548349) (lf 7231871349203642138632) (lf 1548349) (lf 1548349)) (lf 1990771) (lf 113260637044803)) (node (node (lf 1946378259) (lf 117656066457686) (lf 1946378259) (lf 1946378259)) (node (lf 12175328519692063694914) (lf 7305793435686459179020) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 9445854497302812360888) (lf 12080930928)) (node (node (lf 12282290311) (lf 1004417076045676564) (lf 12282290311) (lf 12282290311)) (node (lf 2007237) (lf 1099005860212703268) (lf 2007237) (lf 2007237)) (lf 3178765) (lf 100067638165520))) (node (node (node (lf 1006739467) (lf 12079972380) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 1044946171204460618) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577781927) (lf 9003074085033454960744) (lf 16577781927) (lf 16577781927)) (lf 3342675)) (node (node (lf 1243008891927830532) (lf 963883582035247182) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1564855) (lf 7305739390291907379208) (lf 1564855) (lf 1564855)) (lf 16309182643) (lf 89620398587928)) (node (node (lf 10478020867438799962124) (lf 860280996443275272) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1712325) (lf 1044916484390027284) (lf 1712325) (lf 1712325)) (lf 70926889558077) (lf 102265521045562)) (node (node (lf 10994736874783047434250) (lf 114362027737124) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510272537) (lf 6936804531906789441586) (lf 6510272537) (lf 6510272537)) (lf 3408159) (lf 136347495432208)))) (node (node (node (node (lf 548883) (lf 83569326391320) (lf 548883) (lf 548883)) (node (lf 1466419) (lf 1044940128051331110) (lf 1466419) (lf 1466419)) (node (lf 827459) (lf 8707746009480191049784) (lf 827459) (lf 827459)) (lf 3457327)) (node (node (lf 1206980094371930116) (lf 1116994970222805020) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1405189058732695576) (lf 1099005867393450088) (lf 1405189058732695576) (lf 1405189058732695576)) (lf 16846250155) (lf 3375473)) (node (node (lf 12282175639) (lf 1116992771468492854) (lf 12282175639) (lf 12282175639)) (node (lf 127008023109831) (lf 7674755336560062316552) (lf 127008023109831) (lf 127008023109831)) (lf 7986896983) (lf 10939482140)) (node (node (lf 4362346525) (lf 1099000913752653832) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092566125265038) (lf 8560181044298291658772) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023647) (lf 10939760730))) (node (node (node (lf 2483200005) (lf 98966247964696) (lf 2483200005) (lf 2483200005)) (node (lf 8929061901273753084066) (lf 891820491177246788) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1990851) (lf 8707746011679214305340) (lf 1990851) (lf 1990851)) (lf 3473723)) (node (node (lf 10035172900632860393480) (lf 100062001020974) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 32439015923739) (lf 9002677715489687502856) (lf 32439015923739) (lf 32439015923739)) (lf 7584210991) (lf 3391869)) (node (node (lf 31338296188937) (lf 136347495825472) (lf 31338296188937) (lf 31338296188937)) (node (lf 663621) (lf 882782497342259212) (lf 663621) (lf 663621)) (lf 66528440295481) (lf 100067639058486)) (node (node (lf 1466531) (lf 1062926485121916940) (lf 1466531) (lf 1466531)) (node (lf 12470512451469747699730) (lf 1044938474622779428) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2105592) (lf 12079824912))) (node (node (node (lf 13355786375) (lf 1116976278525181976) (lf 13355786375) (lf 13355786375)) (node (lf 1098979476296319124) (lf 1098986069003329604) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1099008067021611204) (lf 8707800059272789360708) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3211591)) (node (node (lf 12013707411) (lf 837769598329110582) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311901) (lf 7674611221371986198536) (lf 68723839311901) (lf 68723839311901)) (lf 7852679219) (lf 89620398407696)) (node (node (lf 3959644179) (lf 136347495825504) (lf 3959644179) (lf 3959644179)) (node (lf 13893197963) (lf 8707745985290935238668) (lf 13893197963) (lf 13893197963)) (lf 1153058410180968632) (lf 12080611395)) (node (node (lf 1368201) (lf 1062930883168428052) (lf 1368201) (lf 1368201)) (node (lf 134154513055892) (lf 7231970444888118886438) (lf 134154513055892) (lf 134154513055892)) (lf 3408145) (lf 12080513040))) (node (node (node (lf 2885902347) (lf 6442827804) (lf 2885902347) (lf 2885902347)) (node (lf 100617327796375) (lf 945870277333106768) (lf 100617327796375) (lf 100617327796375)) (lf 8121098345) (lf 3375457)) (node (node (lf 99516071190661) (lf 136351522422880) (lf 99516071190661) (lf 99516071190661)) (node (lf 11806492703664705601568) (lf 8707691939896383438856) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1675407239156768882) (lf 83567380529176)) (node (node (lf 221199) (lf 882780300131205128) (lf 221199) (lf 221199)) (node (lf 1712269) (lf 7231925398996240449556) (lf 1712269) (lf 1712269)) (lf 14020102025499227619388) (lf 117658683621440)) (node (node (lf 15771984011) (lf 127556167467044) (lf 15771984011) (lf 15771984011)) (node (lf 991329) (lf 8707709977384637136946) (lf 991329) (lf 991329)) (lf 3522847) (lf 113257214492688)))) (node (node (node (node (lf 1204357) (lf 98966247424024) (lf 1204357) (lf 1204357)) (node (lf 11289668611578869858322) (lf 1004410480452206634) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 942147) (lf 8560199078488010473528) (lf 942147) (lf 942147)) (lf 3195187)) (node (node (lf 1140973575) (lf 117654187327516) (lf 1140973575) (lf 1140973575)) (node (lf 136901614297241) (lf 7231754255613330292744) (lf 136901614297241) (lf 136901614297241)) (lf 68727060930667) (lf 3506545)) (node (node (lf 12282159239) (lf 1116994970222854202) (lf 12282159239) (lf 12282159239)) (node (lf 963883583311200390) (lf 8707800026287440527368) (lf 963883583311200390) (lf 963883583311200390)) (lf 16712130803) (lf 12080930862)) (node (node (lf 6509830169) (lf 860278797688422412) (lf 6509830169) (lf 6509830169)) (node (lf 7583965263) (lf 9003056024455457079316) (lf 7583965263) (lf 7583965263)) (lf 9445859000902036996286) (lf 10939760752))) (node (node (node (lf 10000343173) (lf 819738701508034584) (lf 10000343173) (lf 10000343173)) (node (lf 103916265447603) (lf 1004413780731969604) (lf 103916265447603) (lf 103916265447603)) (node (lf 7047258181) (lf 8560226102284798001212) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 10035389081661512712200) (lf 102262903357486) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 103916399648923) (lf 828737101985251336) (lf 103916399648923) (lf 103916399648923)) (lf 16040911055) (lf 3383707)) (node (node (lf 101715094446217) (lf 963883577471844430) (lf 101715094446217) (lf 101715094446217)) (node (lf 565257) (lf 1098955282677268492) (lf 565257) (lf 565257)) (lf 66528306077753) (lf 12080930880)) (node (node (lf 1315106069256880132) (lf 81370236092436) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16309182611) (lf 1062957271447273508) (lf 16309182611) (lf 16309182611)) (lf 3285391) (lf 136347495137296))) (node (node (node (lf 7305658333200028598407) (lf 9150548914451132366872) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772796967) (lf 1044943972181205062) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986798631) (lf 9003074065242245660740) (lf 7986798631) (lf 7986798631)) (lf 3342667)) (node (node (lf 7748434236364146507923) (lf 1116992775226589238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107381) (lf 7231925392399170682888) (lf 12685107381) (lf 12685107381)) (lf 16577896691) (lf 102265520603152)) (node (node (lf 12550627467) (lf 107764958093380) (lf 12550627467) (lf 12550627467)) (node (lf 15906513099) (lf 7748569336651822268428) (lf 15906513099) (lf 15906513099)) (lf 8255332411) (lf 100066497609782)) (node (node (lf 1515657) (lf 105015708942372) (lf 1515657) (lf 1515657)) (node (lf 135804116066455) (lf 7231952432688632627242) (lf 135804116066455) (lf 135804116066455)) (lf 3178773) (lf 100062001020944))) (node (node (node (lf 11476770955) (lf 100067638165532) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925142) (lf 1044957723055947856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 136355080093924) (lf 3514795)) (node (node (lf 810731505810817156) (lf 136351522455672) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 614467) (lf 7748479262460251439112) (lf 614467) (lf 614467)) (lf 16712114419) (lf 89620398997528)) (node (node (lf 1319063) (lf 1004411577682149384) (lf 1319063) (lf 1319063)) (node (lf 15906414733) (lf 7231970434992514236436) (lf 15906414733) (lf 15906414733)) (lf 1007711) (lf 136350381572160)) (node (node (lf 1400973) (lf 134148203995172) (lf 1400973) (lf 1400973)) (node (lf 1549304248956272664) (lf 8707746006181656166450) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 3260709) (lf 1117010363385823248)))) (node (node (node (node (lf 7158066364012550996100) (lf 83569326538776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031319406406267060242) (lf 882810542271004722) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1990885) (lf 9002947957855609290808) (lf 1990885) (lf 1990885)) (lf 3326259)) (node (node (lf 3154239495) (lf 8322416668) (lf 3154239495) (lf 3154239495)) (node (lf 16711622809) (lf 8707493781512778776584) (lf 16711622809) (lf 16711622809)) (lf 1639378441600868458) (lf 3277173)) (node (node (lf 13745439023113) (lf 102262903799866) (lf 13745439023113) (lf 13745439023113)) (node (lf 7047012421) (lf 8707908112678497615880) (lf 7047012421) (lf 7047012421)) (lf 16577880279) (lf 10939269166)) (node (node (lf 1319064) (lf 1004410478438940684) (lf 1319064) (lf 1319064)) (node (lf 62127843434513) (lf 846774590507466788) (lf 62127843434513) (lf 62127843434513)) (lf 8658067553) (lf 819738698689216528))) (node (node (node (lf 1105927) (lf 837753097870065688) (lf 1105927) (lf 1105927)) (node (lf 134702859460787) (lf 945863686705791044) (lf 134702859460787) (lf 134702859460787)) (node (lf 7315693605) (lf 7674737355146901635140) (lf 7315693605) (lf 7315693605)) (lf 3473729)) (node (node (lf 3422724115) (lf 8322023470) (lf 3422724115) (lf 3422724115)) (node (lf 7010609527555859234970) (lf 936823494652755976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 13577312605488510992464) (lf 10939293712)) (node (node (lf 828746454143238280) (lf 113258019946574) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7047094281) (lf 7231952416195958210572) (lf 7047094281) (lf 7047094281)) (lf 141303956283625) (lf 117660831875158)) (node (node (lf 56628003266567) (lf 1004410478975811604) (lf 56628003266567) (lf 56628003266567)) (node (lf 1728661) (lf 945870276460675108) (lf 1728661) (lf 1728661)) (lf 3350935) (lf 4295344144))) (node (node (node (lf 10268778631) (lf 83571205996568) (lf 10268778631) (lf 10268778631)) (node (lf 65424767508503) (lf 1099000917913403462) (lf 65424767508503) (lf 65424767508503)) (node (lf 15638257863) (lf 8560226109981379395658) (lf 15638257863) (lf 15638257863)) (lf 3162451)) (node (node (lf 10182728842672787832836) (lf 12080382016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516155) (lf 8707664918298619166728) (lf 516155) (lf 516155)) (lf 16577880275) (lf 10939531280)) (node (node (lf 33537319477261) (lf 666607518017028104) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624713357) (lf 828743699055018004) (lf 13624713357) (lf 13624713357)) (lf 138004951548090) (lf 927843788759089210)) (node (node (lf 1400875) (lf 122608700391460) (lf 1400875) (lf 1400875)) (node (lf 1108007568553853078) (lf 8560172049193664806954) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3391773) (lf 102262098051088))) (node (node (node (lf 7453250302387237781643) (lf 12080513052) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558553) (lf 1099000918584492112) (lf 35737953558553) (lf 35737953558553)) (lf 7449960491) (lf 3309923)) (node (node (lf 3691192343) (lf 100062001102902) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 7453367386077380771848) (lf 1663171) (lf 1663171)) (lf 136905641205941) (lf 1116999920173121560)) (node (node (lf 1269911) (lf 945860934235734024) (lf 1269911) (lf 1269911)) (node (lf 100949364644900102929465358) (lf 8707709960891962720276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105595) (lf 113260637323342)) (node (node (lf 1941645) (lf 860290894061338662) (lf 1941645) (lf 1941645)) (node (lf 778331) (lf 7231970454783723536440) (lf 778331) (lf 778331)) (lf 3211559) (lf 8322285584))))) (node (node (node (node (node (lf 155655) (lf 837753097467166744) (lf 155655) (lf 155655)) (node (lf 11142328850567594852390) (lf 891817740720455718) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12987084341976450596896) (lf 7674728341350577111096) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3309867)) (node (node (lf 1206973497100812292) (lf 1116992771199516700) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1405189058732695606) (lf 1062977062656868447) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 16040943819) (lf 3260781)) (node (node (lf 5838921751) (lf 100063075106870) (lf 5838921751) (lf 5838921751)) (node (lf 1613957) (lf 7674737322161552801800) (lf 1613957) (lf 1613957)) (lf 8121147495) (lf 102265520603164)) (node (node (lf 8191210140627507527822) (lf 1062924286098661384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092566125297862) (lf 8707745989688981749780) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056439) (lf 1117010368419266646))) (node (node (node (lf 1409392645) (lf 98966247571480) (lf 1409392645) (lf 1409392645)) (node (lf 133603213615283) (lf 1004410481391730744) (lf 133603213615283) (lf 133603213615283)) (node (lf 1892515) (lf 7674728343549600366652) (lf 1892515) (lf 1892515)) (lf 3277113)) (node (node (lf 9346855575561) (lf 12080381998) (lf 9346855575561) (lf 9346855575561)) (node (lf 67624059232307) (lf 7305577260705321746440) (lf 67624059232307) (lf 67624059232307)) (lf 7584211051) (lf 3187075)) (node (node (lf 31337759285257) (lf 7516979264) (lf 31337759285257) (lf 31337759285257)) (node (lf 860231) (lf 7231790286609372577804) (lf 860231) (lf 860231)) (lf 9150697582724241866934) (lf 7516741678)) (node (node (lf 417827) (lf 945832893937762316) (lf 417827) (lf 417827)) (node (lf 1712334) (lf 1098979471933243428) (lf 1712334) (lf 1712334)) (lf 8657969249) (lf 1116976278524854288))) (node (node (node (lf 79187223900077411688054791) (lf 963853888912883736) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 134702859460757) (lf 1062957277017636932) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443580645) (lf 9002920942854914785348) (lf 16443580645) (lf 16443580645)) (lf 3260741)) (node (node (lf 5570453523) (lf 8322285614) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 6936741458422261956616) (lf 35738222026781) (lf 35738222026781)) (lf 7986913395) (lf 10939482179)) (node (node (lf 1946378251) (lf 1117010363386036310) (lf 1946378251) (lf 1946378251)) (node (lf 12175256455500754599946) (lf 7453367388276404027404) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1153058410315284664) (lf 12080513091)) (node (node (lf 15503646887) (lf 1044940126843371540) (lf 15503646887) (lf 15503646887)) (node (lf 1613973) (lf 1099008059235991588) (lf 1613973) (lf 1613973)) (lf 3244301) (lf 102266661453840))) (node (node (node (lf 1812045835) (lf 102258474074140) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407757334) (lf 1044957722653294666) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15503777959) (lf 3342681)) (node (node (lf 99516071190675) (lf 117659824554070) (lf 99516071190675) (lf 99516071190675)) (node (lf 70922862567481) (lf 7674674271766769500168) (lf 70922862567481) (lf 70922862567481)) (lf 9224480056519836713138) (lf 837759151089598488)) (node (node (lf 270363) (lf 860285394489851912) (lf 270363) (lf 270363)) (node (lf 15906513093) (lf 1062930883167944724) (lf 15906513093) (lf 15906513093)) (lf 70926889492541) (lf 1116994973108994106)) (node (node (lf 10994736881380117200906) (lf 114355585286180) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 991319) (lf 7231952437086679138354) (lf 991319) (lf 991319)) (lf 3440927) (lf 8322023440)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83570400133144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32439284424723) (lf 1062954526560845862) (lf 32439284424723) (lf 32439284424723)) (node (lf 876647) (lf 9002893914660080746552) (lf 876647) (lf 876647)) (lf 3506479)) (node (node (lf 1155211) (lf 6442975260) (lf 1155211) (lf 1155211)) (node (lf 12416639157) (lf 1099008059235991647) (lf 12416639157) (lf 12416639157)) (lf 15772246187) (lf 3408241)) (node (node (lf 14429659287) (lf 102260621705274) (lf 14429659287) (lf 14429659287)) (node (lf 118211393151111) (lf 8560199052099731406856) (lf 118211393151111) (lf 118211393151111)) (lf 7986896951) (lf 10939531292)) (node (node (lf 6509830173) (lf 666609717040283660) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 8560226080294565445652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023615) (lf 10939662432))) (node (node (node (lf 4630683653) (lf 1116991673835913240) (lf 4630683653) (lf 4630683653)) (node (lf 8929043885775664726162) (lf 1004411581708681284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929278100447367282850) (lf 9002893916859104002108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506491)) (node (node (lf 10035389073414974177288) (lf 102258876825646) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 67623924949035) (lf 747672307484622856) (lf 67623924949035) (lf 67623924949035)) (lf 7449927727) (lf 3416479)) (node (node (lf 3825410057) (lf 8322416704) (lf 3825410057) (lf 3825410057)) (node (lf 7047094341) (lf 936825693676011532) (lf 7047094341) (lf 7047094341)) (lf 70926621122665) (lf 100067638272054)) (node (node (lf 160531180961796) (lf 1098983321835044876) (lf 160531180961796) (lf 160531180961796)) (node (lf 12470512453668770955282) (lf 891820483057057828) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3162371) (lf 102258473926672))) (node (node (node (lf 13355835527) (lf 83571205734424) (lf 13355835527) (lf 13355835527)) (node (lf 1098981675319574676) (lf 936857586962661446) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1892455) (lf 9002947964452679057476) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 12013723795) (lf 100067638247478) (lf 12013723795) (lf 12013723795)) (node (lf 1423172670715281436) (lf 8560054936911655288840) (lf 1423172670715281436) (lf 1423172670715281436)) (lf 7986896947) (lf 10938974224)) (node (node (lf 3959644171) (lf 136347764326496) (lf 3959644171) (lf 3959644171)) (node (lf 1053955576127045770) (lf 9002893890470824935436) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2056315) (lf 837769597188259894)) (node (node (lf 1908903) (lf 105014500835364) (lf 1908903) (lf 1908903)) (node (lf 1761367) (lf 7674728331454972461094) (lf 1761367) (lf 1761367)) (lf 3457297) (lf 136351522422800))) (node (node (node (lf 5033517067) (lf 7516569628) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418983) (lf 1004418179583852624) (lf 135801968418983) (lf 135801968418983)) (lf 13282196226605860044900) (lf 3408225)) (node (node (lf 10268876933) (lf 12080611424) (lf 10268876933) (lf 10268876933)) (node (lf 11806492703664705568800) (lf 9002839845076273135624) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1675405039932162148) (lf 963859940656201752)) (node (node (lf 778267) (lf 1004410478170505224) (lf 778267) (lf 778267)) (node (lf 15906513037) (lf 7231952420594004721684) (lf 15906513037) (lf 15906513037)) (lf 14020102025499227553852) (lf 10939482176)) (node (node (lf 129205167022219) (lf 127558314950692) (lf 129205167022219) (lf 129205167022219)) (node (lf 794649) (lf 7305793456577180106802) (lf 794649) (lf 794649)) (lf 3178789) (lf 113258019799056)))) (node (node (node (node (lf 1138823) (lf 83567179055128) (lf 1138823) (lf 1138823)) (node (lf 11289920815357227327522) (lf 1044940128319766570) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 106994141370981130044981282) (lf 7748569360841078079544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227955)) (node (node (lf 3154255887) (lf 6443188252) (lf 3154255887) (lf 3154255887)) (node (lf 12416622745) (lf 7305541231908302716936) (lf 12416622745) (lf 12416622745)) (lf 68727060930661) (lf 3539313)) (node (node (lf 14429642887) (lf 102262903406650) (lf 14429642887) (lf 14429642887)) (node (lf 1035941177349128326) (lf 9002947931467330224136) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712130791) (lf 100066497314862)) (node (node (lf 4362346513) (lf 860288693293219852) (lf 4362346513) (lf 4362346513)) (node (lf 5436465169) (lf 801731996492808228) (lf 5436465169) (lf 5436465169)) (lf 2105473) (lf 136350381604984))) (node (node (node (lf 13221568645) (lf 819738702581776408) (lf 13221568645) (lf 13221568645)) (node (lf 101716973740181) (lf 936856480001851455) (lf 101716973740181) (lf 101716973740181)) (node (lf 7047258149) (lf 8560235109484052758588) (lf 7047258149) (lf 7047258149)) (lf 3375425)) (node (node (lf 1204243) (lf 6442975278) (lf 1204243) (lf 1204243)) (node (lf 138001394393267) (lf 846751500763168776) (lf 138001394393267) (lf 138001394393267)) (lf 131407344877774) (lf 3473791)) (node (node (lf 6789122479188201341064) (lf 9150548944137946316878) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7046995977) (lf 7231871351402665394188) (lf 7046995977) (lf 7046995977)) (lf 8121131065) (lf 12080144448)) (node (node (lf 1315106069256880132) (lf 860278798225293332) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1089988771729391762) (lf 1098986069003108388) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3293443) (lf 8321728528))) (node (node (node (lf 1122313) (lf 963853891463200792) (lf 1122313) (lf 1122313)) (node (lf 65424767508531) (lf 1044957722384859206) (lf 65424767508531) (lf 65424767508531)) (node (lf 6912794663) (lf 8560226107782356140102) (lf 6912794663) (lf 6912794663)) (lf 3359055)) (node (node (lf 1220629) (lf 102266661503034) (lf 1220629) (lf 1220629)) (node (lf 12685099188) (lf 7305712368694143107080) (lf 12685099188) (lf 12685099188)) (lf 16846332147) (lf 10939269136)) (node (node (lf 102264984453258) (lf 860264503768612872) (lf 102264984453258) (lf 102264984453258)) (node (lf 14027415693) (lf 8560226075896518934540) (lf 14027415693) (lf 14027415693)) (lf 8255135803) (lf 100066497790006)) (node (node (lf 1908921) (lf 105015977410596) (lf 1908921) (lf 1908921)) (node (lf 1108007568553951430) (lf 7231970447087142141994) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3277077) (lf 100063074762768))) (node (node (node (lf 11476787339) (lf 102266661453852) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 1062963868517261392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925227) (lf 3539297)) (node (node (lf 1237015) (lf 837769590544482358) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 8560136001704948105224) (lf 680003) (lf 680003)) (lf 136905641320629) (lf 107212585041944)) (node (node (lf 1319055) (lf 909832137216704520) (lf 1319055) (lf 1319055)) (node (lf 1062963874826322060) (lf 7453331363877431509012) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 974959) (lf 10939760704)) (node (node (lf 1941675) (lf 860280998456541222) (lf 1941675) (lf 1941675)) (node (lf 12765696389844703002650) (lf 8560181060790966075442) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3309861) (lf 6443188240)))) (node (node (node (node (lf 872488965) (lf 83570400280600) (lf 872488965) (lf 872488965)) (node (lf 102816619602099) (lf 1004410480989077554) (lf 102816619602099) (lf 102816619602099)) (node (lf 1876163) (lf 8707908139066776682552) (lf 1876163) (lf 1876163)) (lf 3424567)) (node (node (lf 5301985295) (lf 136347764326428) (lf 5301985295) (lf 5301985295)) (node (lf 1116994424628740248) (lf 666607514057605128) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 1639378441399517284) (lf 3309941)) (node (node (lf 31337759301653) (lf 1116994970491748410) (lf 31337759301653) (lf 31337759301653)) (node (lf 4765294601) (lf 9003056017858387312648) (lf 4765294601) (lf 4765294601)) (lf 16577880247) (lf 4496818222)) (node (node (lf 1335331) (lf 891789698409218060) (lf 1335331) (lf 1335331)) (node (lf 7584096337) (lf 846777889042399268) (lf 7584096337) (lf 7584096337)) (lf 8658067521) (lf 83567178874896))) (node (node (node (lf 2617319431) (lf 837753100017549336) (lf 2617319431) (lf 2617319431)) (node (lf 134702322573461) (lf 1004418178778546244) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852564549) (lf 8560181070686570725444) (lf 7852564549) (lf 7852564549)) (lf 3506497)) (node (node (lf 5570207763) (lf 117654187327534) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029098) (lf 1044909887320260616) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13577380161132323242064) (lf 10939293724)) (node (node (lf 828750302635278472) (lf 1117005965339525198) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 860169) (lf 8560117989505461846028) (lf 860169) (lf 860169)) (lf 141303956283577) (lf 12080930906)) (node (node (lf 56628540137479) (lf 891794096455729172) (lf 56628540137479) (lf 56628540137479)) (node (lf 16443400389) (lf 1044949469739221028) (lf 16443400389) (lf 16443400389)) (lf 3408135) (lf 6442827792))) (node (node (node (lf 10268778629) (lf 1116976278525575192) (lf 10268778629) (lf 10268778629)) (node (lf 30239992635415) (lf 936859779543466058) (lf 30239992635415) (lf 30239992635415)) (node (lf 16040911047) (lf 9003056057440805912656) (lf 16040911047) (lf 16040911047)) (lf 3195219)) (node (node (lf 1243008891927830546) (lf 12080513088) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 516151) (lf 9002812823478508863496) (lf 516151) (lf 516151)) (lf 16577880243) (lf 10939662352)) (node (node (lf 33537050976269) (lf 105012487553032) (lf 33537050976269) (lf 33537050976269)) (node (lf 1941707) (lf 846758097832935444) (lf 1941707) (lf 1941707)) (lf 68727732084845) (lf 963872585778118714)) (node (node (lf 32438747488267) (lf 108864469516324) (lf 32438747488267) (lf 32438747488267)) (node (lf 9076798001593970114710) (lf 9002893906963499352106) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490077) (lf 102262903357456))) (node (node (node (lf 1155085) (lf 136351522422812) (lf 1155085) (lf 1155085)) (node (lf 66524816023607) (lf 1044950575089516626) (lf 66524816023607) (lf 66524816023607)) (lf 8255266859) (lf 3342691)) (node (node (lf 5838675991) (lf 100063074844726) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 7674728314962298044424) (lf 1728707) (lf 1728707)) (lf 16712114357) (lf 89620399226904)) (node (node (lf 1269903) (lf 1044940126038065160) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929432590) (lf 7305793440084505690132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105591) (lf 113260637421646)) (node (node (lf 15906349197) (lf 846767995786592294) (lf 15906349197) (lf 15906349197)) (node (lf 778327) (lf 8560136028093227171896) (lf 778327) (lf 778327)) (lf 3227943) (lf 136347495825424))))))
set_option maxRecDepth 524288 in
private def p19487 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195c2e54c6d8c9a191a1fbc55107ed2ede0718009011523560c0813e8d7715bc345866e8d73332c63a80b288cb11942f546b7803a1ad6074813a8bd316dc2f446b382e219e22e9c5d30d2d0fe62a883f88d5f026405946318c6219da356c0d309ca08c2354c56d087215ba287c2e30a1d18260d286088b7b068c2de46a7804232f2351c44119251a7616d8cb28ca701bc329469385c2235233ac2db199918160d0860486070bc4181466b89022eda1fcc3fd07f119a60168c888c87110463341b5834206d210ac1a7042906be0d081ae85df0b6c177420985c208220f3c1a503cd07960d281e4880f065c63643ad87f6101a133c2df04cd070e0d181c28383068c0e0420b85c2082a1a4c2f50691081e170820683c706940f1421d834e087210dc1a70435085e0d3821685d70b6c17542e985b60ba2185c2f707590bce179830a87530bdc1d443ab85ee0eaa1bec40106f9178e32185e28c83190c32046318c8618c2308c6430c21174e32185d282e319d40b845df8cea177a32cc6750cb118d633a86688ba319d42e8400f8c6a003a2fcc6350bf1187631a861c8b6f19ac2db45c98cd61722331c66b0cc51a4634986908c1b1a4c306468b8d5e1ab2315c6af0c5517b635a85ec8b771ad42dd46578d6a195a314c6b50c5119fe345869c8c671a2c31946278d16189a2e3c6a30b8d18963548624882f1a9c20b45af8d4e16ba32ec6a70cb915ee35b857a8cfb1aec2bd46798d7215ea2f6c6b30af5105e33c84168bd719fc20b45e98cfa105a0b8c5eb02e1179e2f481708bc717b40b845bf8bce05c22ddc5e302e1011e2df8046801f16ec00745b78b6e003a2d9c5b3001d16be2d7800e836f068421c81b685630b7415842b385ba0aca1fbc3fd07ed0dfe200837e868f0bd41a3434585ea0d121d7c2f7075d332e0cc8cca995f16ac6574c818902320265dc4e5197532361788c8c995b10f4651438f85ba32b21a7c405071d0bf617e834e871310141c44387880a0e1a1c6c405071909ce172827284ef0b9413b427985ca09e215fc2e3057d0af617182bc839306a40e4422b835a08aa117c1ad045d0ede17f83b686330bec18c43df88060f7a1eec40307b90f6e20183da84e30b94138427585ca09d2119c1ad046508b60d6822c846306b411841f1835607c218bc2fb062d0c4e17d8312862b0bec18a43d788060f5a1ecc40307b1321e2018c86994b06b46524c8f85ca323a671c6af0d5a15b2352c4470a0517962f281708c3f1a9430f4c6b98d60862670c5d90d3d337e0c682c719bb05240b14cdb831e19dc0b185e18c86178266cc2e5021a09c2160c2e30581182623d8069082e079433f84658c6a1822230c46508c2165210cc1a70431170e33585c28d031304305c6810c15235604b820a8b7b11542678261082e070c2de867e85870b8c161482f834a01a40f14827834a01a40f34825904a209c467828311a9209e13e828111c12096417882504fe209a66bc5870afa152a66ac59b0ad9194e17a84810ca63202669c02b0605334617184d709b60afa640c1a500de079a181c43b0605192633586488cf705cc0be813e8c0b02fc0168c890bff320407045d98cd617622edc6350bb5173e21084230ab9143e1d281990b4e0fec25682e1012e0a8433686710d6a1a4c2f1860b0d66173c3488ccf041602c405984bf09820774228803f00d2007c23d843103ce181c302866b0d4616dc33d85ff001e105c0e181010a1e05c42bd81430a9e0b0a667c4ad05c2025c1044ccd8b3e0baa665c3fb0b4e0e942034cc98046319a663c0691951329e21c8ca6998b10f423d81a500d2328c0f28cc38c0617ba660c6130ba932fe097812916dd32f609480e0976f01bc0f246138d4e184a0a0c141088210f462a4141976a10e45db413d827a05d40a04cbb81a60eda657c2db195d32e631b8cb78d6a182a2eec6af0bb932d6340865687f3052c1fc4cb387f6066c6578407196318fc339c6750ce532be0cd82ee995b155c0a882b0994b1394069822e8b83105c652849e836b10dc0da454d8be21aa42e045498a9a15fc2a44cab8d0a17ca654c01f0156021a653c569093d329634186a70cf106c60d081b09947068401481b6994311e424d4c9f81c2327608d80608b73326432485b90bee326e0188c6699330bc41814c9788f6126a64ac56901951a163518684992715a42784c918d06126a2dac5b50d3a13c2647c525023209d2327c64f0d4e19120d9c02b034a110c0d94c8d887e00bc1814c8b817e038a644c441036d321e292811907b5321617b84cb017e0eba641c0e3190317d42ebc68b0bad128632786a70b89127629d853d0b29032e25084090939032606580c9030d31ae30986a70d3118060d6823f18d50e2e202838a8b7b16f43004c7f8af6130435986818d6a1a32330c6a70c9d180e35386028c9b16d433045b18b621a0230cc5b50c3118562d8864c8bfb17f435486148ca70d24329860698fb193c353868298f7166c2604c798d5217f2329c5b90ca517ee35385fa98ef17ec35386228c2f185c351860498eb19c4639c6930b9d31c60898117003931be08a81110039042e0858109003931b604b80b28d5718a435a86aa85db0b6c1764c6b819a136c1174c69867230aa633c1a103652a466338a91003e008c5914a9198ce2a7c0148a9098cf0084013802d1525) (ReplayFast.packedGroup 6 0x28444e7812d005a319c2fb85d91b1e038409f81830b1e13fc1dd83db07e60fa44924d9188ee273c096802d18ce17d433f85f70bb2364223bc4cd08ee27e26c8c12d1b1e273c01684ef07e603826c7c0bf017a282c4fc8d8d85c60b946c4c0d309ca08ca6c3c1f904a111de17182e5098a132c11980d3141504b64db812d08ee07e44ca4477936e04b409f8d87141e11dc4e782471422110411d89f9058a32b42f98685093636240f989f69b1332b42fb85c90bde180c0148cc5104e01a46b682ad095a021c0c5869302c6177c3074d879b1204fc096823b13f2091c50884cd139e110463385f50cfe13bc096813f048e2844120853713f504b64e7813f05c60b9409689f9046e08fc06689fb142208cc22084c51b0e362463385f50cfe362e29b84ee9b13273c0148031132a0dd45004d87825a27e417182e5019a08cc26289cf027e08fc508844113fa283c2b48d870b6a17d26c3c9cf142211040d8447788f611dc4fb4d038d0a12622e3c1af0b8e021a096c1d90259159e000800303ce185c10d412d939e258c01189fd025a07d40fe89f7141e0a8c21e8c670bea18cc168856907922842096c96313fa273c09f895305c60b641728995025a23dc4578d87141e0804656847703ba17d42f98d030c661a141688ca70ac2159c50888ab048a095c4fd4d8785c622bc4ca896308d6124c48984ad0fb602ac349860b0979340e4e782a5995a17cc342843d093504b64e7802313fa11ac0eb81af13f617d4313812d0a5204bc146412d939e008c0d785f30d0a17d431385ef054627dc15382a5025a340a47fc92d050223fa681c9cf03ee283c21e847709320b2c448412d93ee273c0d0895305b207dc507843d08ee04b414682850a161684108820f11561c7c3de84171a0602ac254868d098122ae25682070c2219f2096c2d9024604b445582811176361c3f248ab85b20b9445587d31b0f025c667860d0bcd36160708ce109dd360e26d822c9b030b1c46d4d73878e28026b6c069011511de171847708f207c403d8a089ad70a8c440c47b104d04fe09f89ce8b8f171c2f9413f827e075c6b5487790f221dc16488809ad735ac4b1833f141935ae0ea813f9ae604fc5008d6b1ada16ca6b8c02d1ae135b64fd818302f204ec29b83cb142135ae0c1858502f2163c09d83cb0a8d04fe6b9811b088600c463385f70bb204fc4db8d6b01c104fe6b98d6d13f2110c0188c670bde197409f4d7d88ba0c6209fc9fb0b0a163c09f8a110a8e14dc2d9413f827e16cc1e18a0b07ce35e626980c7061504fe0c18179027e16142c781d90a9535ce4fd818305ca163c4128d791ae635f423883c51402110c19a831b18ce258c50385f7009a0c642ec83db1b020f0c4db4d819ad635fe09580e09afb0b944fd88251af716142c7854a9ae700c40168d729af30b944fd88250b0a163c2a34d6d85c60b94116822b1a76136c05b89b7142200b42208c670bee17d42ec867f01c235b408d8529053e20944fd4d7789de35d633f85f49ae728041e589b69ae303846b7c5d70bea319a6b6c2e305ca08b426284db09de28426b5c2e305ca02dc05e822b13f135a622084cd1acf13bc6b2c6a11ac717e46334d61895a12fa6afc2dd0aa617b267ec5a9032e33f26aec6410cf934a62718d289ab7154c2b74d59805a06ba6abc4ad074613021bec09f06f915362a68c6699d733ac1774d558292354e2a982b098df31bc00e822104e9354611282c0927f0e7c49f4d4f850203f4285826690a3250c42d83e710a1250e1f483f3128535361f783ed102121561f783ed07c2215268ac59f0aa2345249fc393127d15c605085709a9711d40ed4d498566351e31586389a63065c66785a9196e18dc1774c758bda34c2077cc75016103a607480ef0039351622585029a8700fc0e14d41806a018269fc11104e134f6138851f046134ee066822a9a7304641ee46bb8b3a1aea69bc66d07591ade35b813f027a03bc08546b780ba017c08586b6820f041c28986b29a6b015c0594d33991202ca47ac5e102c923c60f3803f11db16dc30347cf88c60c622d9c7cf11da16cc1d288f091c30bb40b2887f8bbe18fa2d9c8f511c221fc3e7818b19ee18fc3398d1b11d903e607d80f9043218642d94d1982920b2c68c4d318d1a12fa697c0b118e619c46654d2d83e20802695c51d0b290df6258837c9a53137c2ca4d27896208222d8c5b10be1349602680609a47156c1614d218b5e17bc6334d1f82920b1c0b24cf7859a33da341c2cb0d05347604b80b09a3716741d64d09859a342268cc5530565345e2cf8d1585da15bc689c68b0c71344602c80b299d3066c6744d0f996e172a686cc6f04ed342e04f837e9a13063468346838aa6052416e859d031e0fec336866f0c52177434582b30562058c0b2856f0ada1aa4034847b099a02f424d86830c06184c20b81e50432144425785ec9a0f0e946744d05821a09d2681c613082e086428884a90bd9340604c837f0656130267fc09719fb0bb467580b099f712b46778ce5097d17862f086b099f3043413b46bb8d760eb267bc59f05d933d6233831899e710f4678ccad1956127a2b8c34d00f9130e2c583dc897b130c2b884bc99df0634676c5a905d933ae2e8863e99d316ac1768cb199620eb2673c691098133963208696999b0eb465ec6730d2932ce2e980b29913)) (q (ReplayFast.packedGroup 6 0x291c34081f914511a060168d8d147a319c2f785f70be6180c2ec868519160d84518868103ea284a340c47b093e0b2c64044858996324a00dc01b05c60b943008d931a76131411d8485133206c42fa867f1452292c0fe86a3148d12160188d6505ca0b8c69d82371b2613143008485135e362c4cb448585ca0b8c69d823b1b26180424286810d1207645154689898a1a8c0fe81d915091a060ec8a8880eb0b8c03a448585ca0b8c69d82371b26107426284230c0212142c2858f09de2a242a38474890b0b941718d3b046e364c20e84230a5204b40dc8d4a86eb14d4277401b8666006a1adc0150032018200dcd8d147a0bdc4cc812d08a2068c17182e506b608ac69d822d003626e42628429005a07c40da8a130bde105c23d8481148e0d8c518435b8362363451e82f7133204b422881a305c60b942f785f70bb20d6c4b5803303fa291c0fa8a1308f6105c2628d93046626e405b8019005a327a1adc99906b607f4523435d85c6121403a435b80ae17d433f899908d6363451e812d0372076c0fc82391452292c26586a2864b17e40d843238936358c344412d864a04b40e6835b06ba0c8c195897886bb0c9409681cd06b621fc4b8833d149d0d6e1b2812d06b62834192812d10fe28b21adca0b064b04b40e689fd12fe0c941ad8a8506ea369a1adc9fd12fe369c4fe8da1064a0d6c096887f14a625fc4f2802306d20d745388a6306f626a450b806f0d020d224d4c1f506491a064f28d630ca90d6e4f289fd1b2e10f41ba8a84864b27f44bf8681150a0c944fe8681150a25fc4d481f7142e1204531835b1b4d0c964fe812d10fe294c6cb8367064a29c24d4c9fd0d022a144d489e512fe008c63389fd025a21fc52985ef0cc2363c520836706b629c4531837b00d60d22340c9fd135225fc3408a6300d636942fb85c9195229c41b28da79b1e29026d2c9e5141310f4664468193fa36844f289a9087a25fc0118a09142e319c03485ef0bee17cc30185c90d0a07940438ca90936127c256859b0d021a4a6d0c47b08f2285c5048a6293cb27f44f68da113b204b443f89df06460d944f24a2d865628b26d1c6070b9235b26d0c9fd13da282e505812c9b1f27f46c7812c93ef00b44fb895a9b3f0a8c5094d9d885207c2541c0bf05c60b946c6823309b62a0a6cdc52909dd3666034806b142628245184465890211946404d979b2e10dc21a89d89b2f290422189ec9b2b031c2d74d9385c60b946c8c0cd046535866b0860b0d25363e18f887f066e294a6bdc529104a0a7c5124d738852140a2d8c31d13d911be2d8846e99c308b4115842300320722508c2e305ca292c6c18a1c941721fc18e8337141501d603a81f0941f01a40434a0d839a25aa505c1cd12e128261718a07891e01ec0f84a0188f6105a4fec1cf025927ee2ec80e293f312041a449f7804600844d949b7817a1a7467086a68d3b10cc4db45ab8b561a724e7c3eb07e21fc23fac7f50f4e0f943fd479d8f3a09fc3cf49b7899a26524b1c441151124b62db85f690ff0b943bcc46700a60722175c5ef0bee17cc33085c90d0a0d24043839d0935095e43f8162825b04b44db83c71402095c18d8a0684af095c09689b705d628341e38a0108ba060c2c783db066a0c6402689628c4301ac2fb84778b92022a175c12d136e0ccc6b94257825a0ef44db413f809a0c62096cd8f04ae17bc30985f50cfe273c01685f70bb2038c0708621025a1de4508412d825a063409f847709e213bc166859f050627f417589fb0c7608d430f89f91a9e08623bcc9cf005a363c09f82570bee176407080e30bde184c096812b13f6090c11c89fd13f20b1c4fb46218ef2273a12bcd59139d04b631089cf025a283421b8257005a319c2fb85d91b1e038408d8a0914020cdc4b1831d006624b2310c621140228261e28a1108ee273c0968a0d086e095c0168c670bea19fc4cac53309dd18864ca89cf025a283421b8257005a319c2fb864905e218846698a0e8c4318840fd89fc93ef086c26983bb141518866bd8621141207d44fb4d7b939e04b4506843704ae00b463385f70bb2363c4ca815f01c518864e7812d141a10dc12b802d18ce17dc2ec8d8f01c635ec50889cf025a283421b8257005a319c2fb82cb0c4128264e7812d141a10dc12b802d18ce17d431985ef0c060b3c640815f14120d844ca4d7b858a273c0968a0d086e04fc12b802d18ce17d433f85f70bb2035c2748477049e36345058c8b02be1a8c4ca81fd141d095e0968a0d027e26dc12b8245142214cc4e7813f025a283421b81b10bea19fc4db8257048a364450849538bea22ae33f84ea84af27ec0968a0d0a7222ac12b8953117522ae17189531229095e09f8d93047e27e44fd89cf025a283421b81b10bea189c1438257048e27f415382a31156254e0968d7a925b349450348ab93ee04b4506895305b207dc4968a0f097222aa6c9c9cf025a283421b89fb036217d431385f70b92254c171858505b20b942c78a110a8a14d448a88bb12020a3407e81db00ae24b43f284ad012e1a4c0c8860f0ba205c40568149029e00a40454d9188ee13ba48bc5d70bea3562096c9cf025a1de62208a1108860f1450046218bb204fc4e7802d1b1e038c07081890342254c17182d905ca13fc4988779122e240c45e8d4f029203f43108171013a026c2db412d9b22) (q (ReplayFast.packedGroup 6 0x347608b81c89a3700c464c4d138a021132179c45705e5341e08c82769a07340c2f94d018652315a33ac2cd0ce933fe05e86a6928f253442f83e5128d33ee01b806099ef33dc19d832d157133de5d88335157933d628580fd0d65339e6738ab906362aea673c329066a2eba660c0131981334e2c0858b09fa11cc2a24cc380422ae2046c0f104a102260468001011126ce02689b29983005c030454d8046153253ac3a314e926be01489ae8d3700a434d446585ea11921bac43306e932f62568d60997716a467d4ca9832e33fa538c19914e1327e0168c66993700ac64c49a9804e26a224dc4310935324e0cb8d1c9907066468346f1822a1bc21d7c10d075d1866018861898f30b2c6aa4c6b831a33da546c18f1a3524e61788cd28cd706943354669834219a23fcc7f912721da4163871292730b2416687068ff31d6c3bb82cb0e110796034847b03c91fb62928d388fd71fb43f58397074624e23f5c7ed0fd60e543fc47ed87420e7c1c987ec950b117c18b4a83809e061a378c1c504ed15362a6805a8ddf1bbc378842e950306340cb81930f3129d625580990c7e18f42e886590d22340405944b3896610ba538c097074a34ba1bfc099073a12ac1bf4a6789fe1522531c4ab1265295e0c7816294a7063468f485b84fe09f442d4a4f899a0862522c3d11af128b611c822e8a07136c2814a2b817a1334635869c942f260c5284991805a26421dbc3b70799283601680e0939f100c50689cf105528361f183f11051282e134822c940306942188a0093fb132c27749ef858a08024f4c0cd01e9272e30982168383114401f81c0930710141d34937819a08c23f4c4db019a08fc118437b8fd20dea019c03300c10dee4f78a45130616342c1854306f60d64533437b93e2295c4f483b915020f4449b837b06ca29d249bc403080a250c49b4983930627bc52289e9078e04a44e549e993d227bc52249f1880610143fa49ef93de0c6c52b47e98fd20f1452247e98fd20eec4f88a8093f7101417ec07b091e0bf24f9c4db046127c61e88a5713df100c2028335062a01344c149e9878e0f141dc89cb151a2a0430289ee93cb35bc06e49e184ea09dc11181c7085d1fa620283a70fd1277e04f8d2693af063c3f9c7f3075924d64ea82ee9267169c1d28ccb0fe732f426047e994ea100c20287e9126625041ce87f08fd329d420184050fe60e641d287e88fe7100c202893507361fca4eacce70c79274e689856c928714a420183f11285273e1f588e6932b0bfc65d47f5809a0c52331c2cd059620f2315c05319e90ebe14882768613273c3fa41bd88662652082c5d90cc603841f5830a808f105c03481a50c06209c0f282f70cba16bc1d7830b020a02740de8309071e18ac02346178436185c44044d189a2134c15849d1887a319a175c06b08f20baa4d9c45d062d26be6418cac9353057c645499182be320c633497180d6021a062c2f7018a019c2d7449b88f212ec24d48fb80d6238623c8348913311446a1487f88f6319c66188268d3717fc65646198052008c54a415583d2055415e45678ace102c0d885ef0c06184c34d4567842e159c30c88758bea06ba34fcc790be11a6e10b8215082600240f3429f80ea0d8c14f468187e6226230dc44319350a7e03a801b13320a7c0fc8998853f287409689b90c3609545128d59143a26e405e802d05ca17bc2fb85f50cba176433f80e102361a041278a4b053e11042668d9a8d0302f41dd8a3d09a626ba30dc0bd005a07f452381f903ea10f45148a1318ce0a8c2f78613042916e630985ee8b6333dc2dd8636881b063447043cf84aa0a2a1b1c4430b7101d600d89d900ea27540eb89ed03aa0cdc4af435d85c60b9447b88fb059a220a0ffc8cf058e21d203ac9d3025a09544c88075081610ec21f89f113e60d8c0ff835d079226ca1aec0bd005e0384660821883ff0d744e8812d04aa0b8c172828303fe23da1b1c35d13a20d8c0ffc2a303fe275a1b1c2e305ca233427f88f880eb274c03a89b3079227cc1b183bd13d10d8e266812d04aa031c10c86130d32362a03ac9d3025a095405e802f00ea27a41b180e10baa184c10c84cd077627ca1b1c991024e257c019840d009a277c0ec85b080eb00bc05e812d04aa134c10c89710c35006e17182e500360d8c4ec8991079e01d44f9823f09b61a0411980150032060c0bc833512be04ec030440d8236049c030895e80eb006c4c8840d003636344f4836313220f3c4ec80751b261a7c4d94075881a10a403a89d108f636344f484cb10fe26cc11d89d70ad213c434d88db8d0a329a43fcd8d13d21a7e26589a90d3e13c42b481f913ad0f3e6c682e305ca08ac69d822d016e136c16b89f313d227644d989d7079e10360fe89f0879f00bc1718569090a236c471869f058e27ea1b1c01b06c610fc4ec43638036363417182e513b227cc26d8233045a08fc05b89e9136600bc21a843b0816103409681a305c60b9426d8681046600644f6899113e227541ae89d11afe175432e830b079e0d8c4f0806f0b5e01146be89de8037083400d8443088228445258239047e28944dc802d10fe35642fb85d91afd006e2dc801a935f0fa418549a98c9232322dcc0310b71265e211841d08e925c63248c9890ff02dc5414689888a11d2340c2e305ca136c11c822c8037006c4cc89b903fa) (ReplayFast.packedGroup 6 0x4b40d1895505c60b641728a1100b6228c46688d70e660954130825f037628940eb81d51b2e25ac3e388d90362008c0cb80971b5a12b469885a90bde18fc31b81710bda11fc6ec41ff9102070e30185ef1959016e50889d903862664014805a838707d40fc8d9e80b728444ec82e300b60a8c5098a0703ee07d45188a47133211e421e8cad1b3233c42fb82cb08ed016e0ff82e505b204b44aa89d91422070c51281a3145207cc0fc81fb1426266452382af1b3232b466285ef0bee08142e182a704c206ec2d7873703ae0754520896b0e8e12e46ae805a854f27640fc89991b3204b4172872f1aa2084e0ea896a83ff0b9416c812d12aa276450881c3144a068c006820f042622840ff8a2903e607e40fd8a131332291c0f0843d195a17bc20b845103ae29020ffca1105ca083c0ff41c384aa06bc45088cf0bde17ec30987c511a6065c04b84ad0b52104410c8007029a03040e181710bc6115431f867d054e3712208c097032e10442aa84cf038615ec2f6867d008618dc30685e31b8a0aa41044a1193b20b8c1728a1d1422362400d8d3b045a28f401489b9098a181408d8d7b1acd23e605b82e305ca3624115823b147a02fc4dc45459496151429a88f89b3f367c5144e01870226ca6f5c02702be022a6c9c2e305ca08ac11f8d93149613146f54dff899a292a6fec2551439127e23d849e9bf7069403485ae9bf3151c2c94df78806101418944fb89f613d4217431388ba0c4a47ac8f50ad917fe6ac802d017a17fa6fac45d027d27864f0892685d70bac6564df38bf232b23fbc3fd07f625241d187f69be3116c28e842e8ccf17e43334def8052190a6f6c02d0369269e1dc89a69bd714dc6b3434788020ff41a34de9877a269a6f3c1fd150d0ea626583fd07fe0ea26f2c1d912d9378e6ef86650bf219a2636c3fd07fe132c1818c6d0751378620083fd08f20d121a3c06b068d377e1fe83ff017e0eaa6eec1fd1361376e0ec8a8a8a9b00fc1d1854c9bb3180c03681e7029a16ba02dcdc505da064c02d4dd789a608626eac5a70759370e2b484390931027e04f8dc2939709540d785670bde104c4e54dd380a6374a5eccbd917ba0cac5644dd388ce0c5a6e8c52107b9359e2208d6689c32b5c18d8ad489af14742ca84e107bd135626b84d50b29295e1668a569b9f145c28a842e99d7065c6754295852a33e2250c971094223ea675cceb0165373628c83dc9b97118c2ca4dc9832e27e26e3c4ad10b537160cb82ec94eb065c2d48a7505d9182e256820b0c16216e2d0885a9b8712c41be80e50415370667580b093cb00b44f24dbf88ba11d2072c6590c1d037e072800301bd35460d0803f125b24b40d749d78b4e275a488c07b140e354400e489d85922272444c889122136f66038333183136a621c8484886b110c21a49d589262752685c51d1b51168e2d085a29a0f12c46854a858a4a341a082c0bf020903e607e80f887070e0c5424c5798ae30f41938c4a98af0ccc18d8c569b770c6c199832d18ad35d60d88d7509e5369e6d38928999b169c66684be9b7303c409e44b788be0e0c25b49f993f233b2672ca97063a2a6a4fccce516a501be03789f8887710dc6324435887610d45e14db7886e10f42218c5095b3132c2668ad89b6b13342784db3899613c2443c2c7110d1fce2d387f29b632e141988aaa8b8f01a42e34daf805a2a924eac43b028124262d489d519dd221e0a4840c900b221c141880490b711b4260483590b62424141883494af052c52b4dad8b520bba6d3c92307d621226b1c3dd0b252d4e2d484be93c3241c13e8858927f0c7c5a9493b8bbe058248dcce519d9226e1478da113c1222644d82c9059a222244dc91b058e226a48fc0d3079917862a981490bc215ba443c88704fa2042318ca8d0c623462484c85b12110e5649f894d072a24ea44fc84304fa23e2446c89f05920b34446489f913e0b1c48f490d90c609f448647e78f5e1f9a3edc17d030201f408547b1808a070a3d7c7af0f620b2c3ed46ab8d563462637c5910b251ebe16482cd0f5d251e60c85331839243e16a82c28fcb154448747d981ae09323e9c21f1b5a0b02179c04505e51e763ec879d05060a043e947d98fca1e9c13e87d892571f4416687ac8fdf0c3c02a439387261fba184c11b06112016404827f100920c641e827f10611e463c883ef0df524464478911059624aa497c94718de24bc42c4c6f87e20fac4a0492f87c6214a485c4db045d168e2d185a5124d20de41b827f109523fe48588fe92270ecc1ed46f18de231ba448c3ff1b4d215642a8333067e2bc242acc2b066a2bda428c7ed0b251e1e49788910596244a2c9c85510a116466b78d628b1316242c887928b130fb42c4459187c21e1a2c4c3e70f0501ce2c985890b2216046d7407180e601c40c34daf88c207226d6c17d04e936ae6d087508d571aac6ad49198aa224626d4c3b107b5369e2848d5e9b4b00e407a4da1835206b41394d9b88b211d2259c4b50965363e11382c09b1716042c5829909ee15126bfc3b11af30f6c1eb8117062d35be17f82fb07ad13960d682ff09ca10ba6b2c4e50799358e63883dc9ac3063c3d845e18bc2058a669c29919a5355608c827899b7336c1d64d4b809a0e2269cc3ef07e62532485c28304fa242a697c28f04a1349e0be82789a3f2af45d88337177d)))) (q (q (ReplayFast.packedGroup 6 0x33a41ccc3990db114460cb8dac837f0b246e241658e2a1cac38e8701059a06343c381ad0e5219d431f85df02ca093c06b86bb0e41059639587010e521e1c39282d50e321e4c0b282970dc905960b2828f0e2d059638e818d0cea18dc3148d1918f2154c0a486390d1618fc2ef863b0c3e0b342d486c1033e083c10880fd0f62036c0b2856f0d5201a40f286090c0e14442db81bf04cd1ec638e818d0cea18fc2ef8cde8f271c740c686750c7e177c0d6824d01ae337a394c7870e3a06b40d4827b049a03c4372828304fa1e4c39447878e3a1cac3c382cd0e011e1e3c387008f271a0c38b47878e5613a438e87210a8a1ac43208c6a8f070a4c341474781e209323a1c13f19f1145e28b846885d3167c4e982e88e7b1cf439bc737065a0c6c58344d395b22b7c2698b1a8e7b1cdc57d832115fd1cde194833b066a30f2399c2cb11c51cbe0c7818d03161f8237ec18d03161b5a37bc5a912691bbe02c8cea8c4b0cac60145f195ca0c7457545c3863e0cdc60945b1869e0e9a16dc4ad05b5162631285f08a4b0cdc5f142db8372082a0a5c2db029616c2216c51b04ed107e2368c4487bf162c1ef43438596337217dc3430b5d0be617d841f07c20be417d86f7083d0be617d841f07c20bec2c482f90e850496166812485ff05f409d42f985f20bfc2e1442b867230fa212c5a909810bee29282fb07de0fcc3c9441f8b121e0c216841f08560be421282ff0e7a13fc1e680f107de1bba2e1c4ff0b851bde1f486f684af095c6e2429b89fe03c414d82508b7319142dc42fb85f6149437e83ed0ded1aee0c6814b02c515162a8859f0ad91206035848103cd0bee17d82ff0a891a866a38c788d07146c13946438cc2191464d45c381e20f322dcc44319350a1616f82db050912660d0802900d6348223fc49908fd159e1bc83a6864710f4191415d843e09cc138858702b915962c3857d0a8d115e22b87b081df066407783ac8a9b1a0c5464545821e0f62292c5191add133e10f824a897f0b2c6ad4499859a21da23fcd8110ed11f61af838a88ef13f42a4443584ee04fe2318525027d106e0c78cda8823063c35d440f894a128c21744098f0e102444582cd12391026163889c86bb106c6b9432591a620b413e88de85d7044c14a42e7940e0b5448842d98a32244a169c58b0b02152a15acdb7086a2ed42188bb2854f2e942998ba68243048405c8a0c853f043c14ac51907b508fe2928d548443368c440421b88ce072c64781c884330cac56a421786522fba10ac51b0529084e0a482cb02c9078e19286a08387070c6b541a38c26068c26680bd082e16bc0df8a4e8377100c6954189899602fc6c24169856a08ca05ac8ff10bd02be0578169016905760be82c0824b167c0a5840c82030264699837e818f0b1c67781491a9103162ac8d8e802b10f400a40c1818e375a042c0c70b72375a02dc4370361011e2388473085d006e22184371815005601482ea801b108420d8474800f0884138400385ca0b64096895513b2000c51481f303f207ec5098999148e366465685f50cfe006c525800d000e28940eb869d1481001e23d8cad0bde180c0f385f30d0a17d431385f70b92184c6628203040a10f40148006801b006c52589d9000628a40fc899903f6291c65685ef087a07cc509847b0052366409681a305c60b9450e8d8911f228f417b84cb1aa2011a003c47b055a0abc26682550432003400380c10b7a005402d818d03120a1202dc085032e221200dc003145207cc50981fb148e11ec0fc89991b32276402d8cad0bde180c0f385f30d0a17d43138613025a33141018205087a00a40d1895505b20b9411e8247048628744dc8a25055a0abc05e82550432105426785af008600540ad812513c900560b8863f0cf200544818ced093100562cf8599050d000e02d89d9025a0b8c0018a13140e07dc0fa8a31148e266423c843d195a36640148cf10bee15a42e48a4b1bd6022c4dc82cb048a08fc1ae8dfd1449000e4ec812d05c60b9400182a3143a362400d8a3d1b3200a417b80c514961fa426d89b90466057c05f8015003206bc6a885f712d6176464e80dc818b276400182a3143a006c17282e31b1228f401486430bee17644d489b9019a016c11b8d931449000e02d89d905c60b940018a1d1b12006c51e8029018a08dc08089b90bee17644d440c585ca0b8c0018a1d1b1228f417b89d9003600a46cc812d0346255416c8a25035e17bc2fb85f50c06172431981e303ce0814101840f08fe084c0dd825b04b216dc06280b70466136c525821502ba05c433c82e70aca0b4210ac2d3010a0b3c2b281970d65084e4ec801b0052016c0968a25035e17bc2fd82e30b0a0b942c78d4312d607645208213047e1512109c2e305ca26e40af88828007276409680030426289412a81b10812159a109c00313b204040118212820306bc4ec400393b204b42f7861300060404512400384aa272c0018214820317bc10b84090201085e309860300b6209c0f3829f001209146ff821a820317bc309860300b604b4209847d08fe11ec10d82170012040405e80c304c2078c4dc8203048a292c52381fd133217d4319805b13b2255409682e305b20a5c14c81d512d6104415382cf05a2245441e815d0aca33d2208c7dd00b22102153c5a90af619e43488171097e064c2a6405b93b2) (ReplayFast.packedGroup 6 0x67c3b4877f0d9617043cb87590dfe0524200855502cd0536036814d05aa1b420a6c06d05aa053439c439d8f1e01b41628ce90ee505360b284b108021c0c0c5874b00da0b1417082d70e6a0a842cf8c6b0e7e18fc31b86390aa2345431a8659196e17b4345856d08720fe468389df08a6131c0a64399873a0e62364c4ad0ded1afe0288a828d73028c00e451d874a066435c437587ae1fb428e822e83c711040f183748d6f0684496445f83220164659885a876b117c6e542f9876a136c06a42e785f20b9a207c2f9081d011e17c804689f70be427d46b185f237c234fc2f91b9d17f617c8d0c8bc30be43ed45c785f2226a2bbc2f90de112ce17c84b281d30be4074454f85f21ada085c2f90215151617c8c70803b0be400e442f85f210ba289c02d1ad1030e0d681a901861d42286c1fb00d914260cb82ee837f167c0df4425859a151210dc4ad0849014e029821a829f14540a7416981a205a2003c111000d11963fb89c287d71fdc51c43c38fee29ca133c7f713cd08763fb89a2834b1fdc53b41938fee297a0b7c7f714d905ae3fb8a7a82cf0b7c67a40f9834e03e20b0c0290b8d053e2118d7e829b069423241078e6a06b40d4823f0eda0f9414780c399b21baa056c75b02921c22036c165015a09ec03687770f2a1b8c25685a9032e053a036c0ad020e01b40cb81930d9a0a5c368406d835a06ac036854f0aa2154c15f876080db041c2cf80ad04f60bbc0368297029a030c368414d82ca12b43a240c387861d12036c1070b3e02b413d82ef0c6e0594036814d018612b413d814f87860bba061c0c30ead05360b281ad03521b7c36984ad047e1c6439086db0daa2244370406d820e167c056827b05de01b431f814d029e1b34368829907e61b820a7c2ef0c6e0594170814f02c21fdc35885ec829f059404b82ef0c7e0b8437c80fd02e21fdc377414d82ca0b842bc84ad0dbe1be404b80fd02e101b631d861f020e02b40ea827b02ca06b40d5816b02860af40368577095a1d9436482c9029a053c061875704ce08145cd8729158d030e147874480db06b40d58143057a05bc0b68637196e041c2cf80ad03ae07540b282e1041608242f6845500da059c28985090a1a087406185e1055a2b4c6a1869f07d517863a787210ecd030e0d68ab7173a350c2fe80c2843b0b24392828f0e9d030e15680c304390fae01181ae82cf18dc65b816d02ca08240d681ab02860af436d875f0f0a059c0b0406d8c6e32dc0b68165041201b410581ad0356050c15e83eb0d7a1b54164814d055a2e743948ad287d706b40d4823f0c6e32dc0b6816504160b842cf816f0bda06ac0a182bd07861d5c3b286f904c20b2402c8ad287870e8c0b0416785920ab45698beb015612ec59c81fd17d9058631e86910c7e17440b281ab16a61c046494107815a1cd414b82990dd60fcc3ba40ad815a1cd40b08107015a05940d681a90356167c39286d10e761d140cb8dc507fe12b431f8637196e059c0a185e1057a09cc36c873082cf0594368809705c206b40d483c30dca05c20b0c0ad0e95041e056874b035a02b40d4823f020e0fac0b081670b3e1c9417686370bc332dc0d681ab02860af40b282e10da21cb43a28731199e12b42a982ad0bda1a4c12d8be487d706b40d4874b0e4a286c4ff8a2104aa1cb20b0c0ad0e96041c0d681a9047e02b43928161031a31ac31f8637196e0f0e0b282e1035a1b443968745012e12b40b8820b04be09645f24161815a1c0a083c735015b059417081ad0356092412580ad02c21ddc36b87730eb6025c256859b057e0af438c876f0786161c2a7814302fa1d4438483fd0dfa041c1ed876c82c302b40d6824b049205940d583eb0ff20afc15e87190786161c2a7814302fa1afc25685a909fe03c454083db02c21784166871d02ca0b84367870b012e065c08346bf8e220b343ca46b18c6e32dc31f82e1012e065c349826584ca05c22f0c3ff07fa1e021f5c1ad049203c41f5456b8b3e371463586ce87d702b40d6824b09d2092454084ff079605842cf82ed0c721a2c2de85e10ad61c641f586e68bc309f413f86fa8b7b2e7c1b18bfc87d706b40d4823f0e321d7c1f587668ad715143aa416182ca1e5437187690dfe1e5c04b87190e2e1d62056c1ad0492035c0b281ab015a1ddc3ca86e3095a16a40cb856b1b8a18fc2ef87130292058403f820109260e8c4fc456b85421fe2056c2a10ff202b43b9859b0aa606b412584e90492035c0d587090dfa05242b58493040201fc47a456b8b361782056c1ad049613a412480d70b3e0b2439580ad0d6219046e286ce815b06b412480d7049613a439582c90b3e154c0d5856b092608043678711092e065c03f81650592167c3678ca90fee1c4425680970d7e154c176863f0c6e174465b8629015a1c34105803f1abe0544159c2b10b7a0aca395c2c90b3e154c0d5818d18d6052431f86390bbe1a2c0b087010ad51ca60118d508e4b0b343814721835a06a43c1471d8ea20b343824719835a06a40d582bf057a161c69347178b42059425682e1035a06ac15f82bd0f1a153c0a183fd19e91c5624982008e03124c03f82008b7b07842de46e581ee09c236cc5051abd1b063488c73035212ac35784c100ae1aee23581da8ceb0abc12f82610d651826282827887330e6436e439d874a0e743bd46079906)) (q (ReplayFast.packedGroup 6 0x38a1cec17b045d0e6e1f48944872f02f434d4393872624f41cb87fc87270e841c9439987da0f9c473439582a600721c7c3d50f9d0dee603812b17050dd605083a686171ac42c842fb829601ac1c142b38886346a158c079026909e6147857684c7098c097812916b9098e55a812b153d084621e81b080d701ac35f41d180d60ed20c3c06b09ad01c60358070830b01ac26a417b80d634a20b2c06b08c1058e035849c819301ac064414b80d6165209ac06b030d038e34f8546817702ec0ac80e280d7052c03541078976325a035c06b0636041c1bd833300d5041e0b284051366285a070c3f1124901ae070837102ca076409a810700d6160c2c6840506f6150c2998394826b041c0b289f100d60c8452e410781c20d940358a7d14f210e408383b914dd041e03580e106ca29f42658373134a05944f88a5107a20f1c4e280bf004e084418540e19306052c51d406b80d603840c2817b079204ea035c0e102360eec1e28a3f02ca04d44ee89bd017e00b450685d70bea07441e2816501c204d44de89dd02360eec51f80bf141a175432e802d034201ac4ce8361146a0bdc2018405136628bc1e88a450756287c11c88e502c60bea070c4030b2603842a0810681c3100c2c984ff078a0eec51f81650b06100c2c68405139e16cc2a589b3145e0f4441483ef11cd01ae1dd83c5147e05942018405079226f403580e1020e13fc4d98541145e289c1e8812b10510386201859300d70eec1e28a3f079226f405f802700d60bdc0c2817b023604ec07085d50bae27742fa81a10b5e058c0e8c1b506f5058e1e28165080a26cc517804503a1041e1e2816306f501ae0358069020d0596131827909d20592108c0bf0996199432e85db0d3203844a184ee82cb06142c1840302f61634108896f078e04e42c985431bee0d940b2897484230c041084279931a0f144b7821186360842132c0bd1ae1098e19f832906760dec1088df706ca294212bc4cb140107460e88a048423058c1bd8df712ea0cd451741638666058a107c7a30f420f8c3d341e1817a03820efc255018106b612a8456834713fc2a3419f806a03d20b2c329064225ea0b1c32708061014517833f0fea25ba0a8c0291acd052e20287ea824b11046da4107946a27ec50a41038bf2186a07bc1b10bea17cc33f8685018f13c42098ca68187198c40382c9101102b627e84f7085d01be05080a301d100fe1ba811307b1003e00786e3001e01b401f82d50eee1da438987950292065c0b2809700da0b1417081ad035212b42d48cef0c7e18dc65b86290d26333c3c683fd071e155c0b886750bda03dc3048758807f1d2c007c06d058a05940d6800f0d7a1b4436f859b0dae0b54367856b0daa063431d863f0c6e18e42a981490c3e177c314868b018e0ac40ef81e1097e125c66a888702c613a406b8027049a283c14c8297051e171437086cd0da6068c6a7400f807e0de403682c5020e0b5400787730e221d940cb87890b3e0bb431c868b0c7e18d42a9812507f2345c3548ca118fa01ba007c06d007e041c16a800f0e0e1d6c6848762801f166c0b284ad00da00fc061810705aa025c1bc82c505c206b40d48553001e065c676863f0c6e190465b8693015a1c341fe815102e217b410780f70a0a09e438240ad82ca025c0cb84ad00da0b146768637196e1a4c05686c70c5231e40a48ccf03c2077c31c868b0c7e177c2a9859b035a294c12b8cd50d52020c06b84e9034609342f7829705320a3c0d786f30f161d541338166815b052403682c519da18e434586370c5218fc31a85530b36059425682e107fa052c1fc85ed0d52010c17a82b2801f166c0b2809700da0b1417081ad033e06a43618709015a1dbc0c583fd0422177c31a817104260d0c1fc83f701720204041806f0caa18742fc800f035e010c08180c1172d01be03788fb0d5508462a9859b02ca12b4170860f0c5e19e43498c790a0a09843a8828f1b5503f61d280fc820f05941bc806d058a1d1439a819719da18fc31b8635196e333c03682d70e060a8432983f90e7d030e1c8806d058a030c36e8ce90dad030e061839d02ca025c2cd81070ce6174405983ad00ae0594256806d058a06a43a080590e1e1dc437a8909052e1aea083c06d058a18fc676877100da0b1431f8ced02ca025c256860f0416333c317859b0e6a0fec0b2809705c201b416a87090eb602b40838c790cea1d42107c2650cf905361948bba818706640c5870e807f0534061803f0efa0e6c3c7414d8dbe030e1cc803f80da0b141ce803f0186083c303814c841f06642d386571a6d05361ce80c30ed600fc1bf8165012e14741958a628187030c36b40ff812e147207ec1990b4e32c2061c39d007e01b41628606807f0e7403682c5007e1dec53a8770807f1b3c36e839d029a01b416b803f0eb61ddc3b580ad0802166c2a9818b02ca025c25682e101fa1bac14b86c1018618b42f3857b04c631e207ec40102ca025c25682e101fe1d440b380fd0eea179c14c86c081ff10040b2809705c206b40d4823f051e1db436080ff0bcd00fe03682d7073a0b140b28097095a067c0d489090b52372467e8dc508d610c404080830c7e18dc2e88cb70c52101c667820b00ae00fc23d845103b60a64147829708a61554362875d0ea631e410782110bd1155603682c514e9114e0c58165012e) (q (ReplayFast.packedGroup 6 0x175c0a047619b16334c259456b80da15aa3afc3311afa1cf23aec0bd13211d5e3ab8ac88eb72ae419f8bb28eb3259c4c48d6912bd1d5e19f8bdc8eab18ac0ed443188622f0c21c8bc4886310dc2198431178d1d4e19f832715751b3e63389d10d9d033e09a80cf00f11d4605e89ae832b2a040ca472195021c840c887e08e432a040ca8848807f1fb401f439d89860e720cac19903290e76390839c872b03540b9813a857b154c48c4155857a05541ca46eb8e8a16ca247c3c90279114e13e89048573114c3d240f78ad203da03cc079057111a625a846880f7123c03d46758ab61baa254c2dd0ce9044626d811085cf06ac17340f7887203da22fc3a308bd129e25384a9082d1bfe0be81810dfd181e117860704590246048803a8e9f04ac0978aa88e97015c0dc81da857715fc15d4745928e14dc29c8c5e8e8306646b0456b8ad60b0a39fc5af1895171e18485c68e77073c5424277838e09da39cc1c703b51cd63f387af0fbe0b1c3db473390c2203c166884a8e630dc4380472d86720cec57b438987160e2425a83188e571cac013802d165d1cae5b1802916511b2e26186ca84d709ac15b814a8e531ae41c647258e4a1f341d088ea8e4b0e8c1cf87ca8e430b8c115471d87620f321c1c04d07051c6661383631755163600e86b90b191c5e4a981b08e270c7456b471197062e3c19b8aa88deb1bd400e470f895a229a386c025005e2a7a385c62b190e1de2384ccd11a89085e19a82168d371a6c1f783e110151a6623f869910ed1c060ea836b03ae0cc619883630e02312c19f8afe8cf312b433c47078b4616742d389508d73028435c4705896611a2381c15f16c911a618684688e030cec196833916011bfe03e85448da7213443182cd10210bc617882f71891043e08783db0b6315fc369435586aa16c2369c5870b1606ea2abc6d30aad1bf60158b2e8577161c2c5858f037501ee03d82bb03e11bee29b853916b51bd6085805485631bd44c2407780ee0ac2140c28111ed1be618c8583002e055a312c62515360ccc54a4625866a17c619f8b4a8b8718942e185f08deb0c8c4b246d987161b640518318891b0aec2464117822e1bd2343c8ab0d0d0c8e23d83228deb028c3f746f392561f22378c805110a202414088928c4b302c3128ae28ddf1e741d085048d531aa41f783e1108d1afe36d86be8dd707ac48746e783d610ba36ec24b1b220942363c6dd0d8e2b8a304c88901860fc435e40c38186182442782c710891af644686bc8abb2b9c0948b70851b0a342c48c66891b12342ae46e5867e2bea371c17711a91b8622e85828dbf0c2413b438f84e60e3c13844f3861209ca244c489091a058a276c0cf0465102e279840b09d9170607985c08a47148c5a046dd866a0c6c57246db87c20fbc414460781a20b0a175c22f194a0baa2f4c5e90c0d1b6625983868daf2ccc0af8b6685df36b417785a312991af635e8915059624c22e7c5cf06311b561968c688da70ccc5df46d1846a0802367c44118c91af644688928b9f173c0e843e3908e0f8c426448b898a359a172c2e51a7e033e06786bc890f121c24544c3819a247a0c3c4c3030d0ae615c86cd9b3a08ca365cd65076d1aee259838c820f10c408345598746371a05dc0270175127e21e849e8a43156435d44e389c6148216cc4db1459044e08982d88d8b003c00e412d837204b224cc6c518dd0bd617a849884eb36240f584e482d309340b48250835309d40d482708bfb36842fe46c78652300a362c79107e60fb437a46c3850609fc41d4505906a1412360c8dd0d7f20ac13e88d08d7b034409a46bb844e0afa358c22505791aae14c82d68d5321241f489228d3720341f488948d331ccc46b46638a8a0f6a2f4c3ef0bd106ee0dd814a8a430adc116418d831a0bba076c0ed01ce00720b2cd0318cd04b6096816488df11bc0da442b98ae36ec190842a830f061c6e8842e88d314842344659847a140a30ec61d17720ca455e465786760cb4564463b82522d8a064c10b003a032409d463586420cec585461d86760c8455d46098186204a303c84907e624a22f4c3ed109909d618482748bcf0c246824483890615722edc34b0921175e21f844313aa2f1a2a3c58b0b02151a2eac5590ab6011a2e2c45d1ba10f762c7818307b91706075801c8b5f301c29a8c4e8b2b161c2484185830a35122c6c34d0715160e03583188aef15dc6728337127d15de5a28b4b06562a5201fcca5007d15ae2418559085d06ee0dd8521085d155e5d88339176515562aa8baf064e2eca2aac33306362eea202c4051261141647e8505125106560ca879e8a87156c21745238a662cfa28fc51f170a2aac18f8b8c8a3f147c19b831d154d147e552832b16fd0c26291851f085d083e184820e8917122c0a54541878a1522292c4e30ab914161408848871f01441c744d795c20cd45fe44d586662ff2230c4610a7214dc61c449d893a30ac1938c24893b0c6c1998c30892f2f6424b85251595125e18e831f159d1186600853317fd114e3eb827d0fc510164818281109d100e1dc8af48663347c1988ab9067a2eca198c32f06622afa1fcc0491a9504464f9822d02220f421fbc1eb09210f9e01385d90b922eda05ac8ff106e02d21e8c42d04ee116c23a43b5899635da1d6c5191af10a9623c82a487330e642d943ab89f6) (ReplayFast.packedGroup 6 0xea432a85f9195a06ca179c40107fe0bca18ec16b063a0d94524431d82d6040c21f833303262a1c534831b14b2380419a898683670ee44f541938c860d1a0b5c1fd02d6040a082c441020905ae1b5821d04ce37bc2f78661068e0d7c0c9410382062a3c6ee816b149a0c7419a898a82d706cc535835102d506ce0818a8f02d606cc1b38a4c8367040c54783470caa17e40fb89f50366286218ec103151e05ac1b38a4d13ea0c74535836f13620d1c33085b8863b0c740818a8f02d60d9c5268e0106662a2a18ecddb14b6040c547816b06ce0c74526410393ea05ac08183651499040e08189b1096a040c65689b0868b10043bf88fa8207040c526836902d5040e0b5810306ae29aa081c40107fa11e41a281030ca916262a987e48b0b065c6e0458396fe0c9c5c2454f8a9e0ccc3a9454f8a9e0ca41938b008a9f1b9461f418d841632e40c641b5836a1b3a276cb310e062eb2001c00309d901de00180768377000c0dd454b800616c22a1c0030ec5052e001814a84d7000c13540cf8006033a087c003021d143600186f889fb000c2e744f780061b82244c0030911121e00184868193000c06444bb8006160a0c2c00303090bee00182fa80d7000c03541d180060742038c00300e1058e0018162826b000c09a4475867e34021d5cc671956127a0c8c1911a210b8e2a58473075504de14c82d5026d0ac618c84270039060e05e815f01b905760ec83c50a1a0dac251815d02f313d4023415d888e11d422e873c827704ec5bd815d03060cec5bc413b96be05e45ba813b16fa060c5bc84bb06b20dcc5bb82a51649060e0bc836516e905e619a8aa3066607645bd413b82762dec1b8833316e904ee0ec813b16ea0cd4551415d83b22a8a09dc1d915460cec1b38b78826f01b428d815d099e1f4c0e384fd09ee150a03ac2e10cf1000e2a78075026e000c0c1858502f2163c2a583b907b604ec2c940758b1201d415881d513110ac609b833f151101d635586a3026e01d40ea897f0046319c3518003026e0f1c1dc868680eb0754355800300ea0cfc4ab8653130a0ac41b28978856300a41718493097600541588a0712ed01d6355807513ee1a8c19f853312b6319c082897d1b1a1d62355c1d512be04dc19f89ec8d4704dc21b89628d0f271c0828a7e8d0311b436446639a9a1a04406465386e2000a09bc1d70a9e060c0ec8179026e000c2c2858f07720f6c1e28df88b130f14001454f878e000a297c05d00be0072254c589079d000e254852f00060d8c4f6452f8666000a254c77b0951147629b840a896b17dc324893889530764001833512bd06362d4818c88670aec33140cb886612e42978687019505de5a4815f184d031e2b48439018d04e63888db10e220cf40bb402182722d8c0108abc841712b410544a185321522231c67f0d450f761dc8c36865f10f419743d984a60722197c669020b17d433f85f7005a132c08289fc834f0bdc0d34195806e34920a9c1530d6103460ca872080f3034403c431783361d02188c2ad09510c3625986d885df32bc1774111888e04420c3c3dd030d0b7e16f85990a1615ea160c3db07b2118c18b417795560cbc5524139804600b45544093896a024c1c3830d062211743af813906760ce455f8aab06e200b425a838708ba0cec19c8b0f06220c343af8379163a10f419c833b02ee0dcc54d417788f223ec25086610746324209cc4b5070e0c4418680930ebe0e2c0bb851d058209ec0c0813908ba0de42a786b50daa07741b882010ca60a8435546d58d521b541f083ef10a6206c69887a08dab1aa43b683e9117e1fc469889408d6b12d41c38093061a0c441b9875e8a9f317419f8b0c8a3b024c25a838b02ee060409c8387061a164a160c093096a0e1c22e846703b5024e25a838b014206040bb83870622109c0498037003a01840ea86b48127153c3c284b5070e117438085490f0a153c20c8421096a0e1c1c5870108ce11740c084270dbe05dc02b817f0126108c27f83c90276335c1ad822f03f60b0428e86d50e31147639a88890a3a10223c2c4b5071602840c08177070e0c440ea8785006604ec21380e88f0b12d41c38311071605dc05081d5084e1e141bb454f896a0e2c0508177070e0c340ea84270a9e164a3c2c0370a9e01823c1c25101da35023c0c78317120cd419987808f070d943c181d9155a0cec5c8478386ca2e4419c8b948f032ab40ec8b948eff37cc32a41a7834e36523bec11504e116562ca83da80eb01fc1e38075078e1dee1b180028d7f1afc35442e998120eec60742bd857a0ba23bbc029141d03d6066823b01e90f2e12483cb04951dd603f81dd040116c62d883d68ee705dc0c0813a8ee31104664405380a618aa3b7c76f163e0ccc582476f866a0cfc62941bb83761d8a208c553059610423b6c7a310922074698885882cb10f40b2462180521884651476b8d7204fc2fe42a7854e14e429b8bc4827f162c09f834e84af0bdc12b445f812e12b422f42739b4209cc26d842e8ed320fc350c6a118d5086e48d821a8e2f110438b456f8b3e15ba3aacd7d0ea9029602480a48ea70cd418d8b08829b1d4c0a68abe81cb341c07289de8ecf03dc6274527895a27e2246c69d160905ee55f812916c9052e0bd848d029513761e9846309ba149a3b2c1ed04011d8e0e883188baf0cd41998abe8283))))) (q (q (q (ReplayFast.packedGroup 6 0x192e04e817087c31cb4325439b87c20fbc1cd46518d321182327cabd067e2efa326c4491b7d192e579833f1869035608480d48c8f12cc1aa86ba863f0c7c3898ada863f0c7c19b8bf68c8b05c43174643812e062c63582cd0a2b18fc10d85d11a69082665b87750411139e28a84e68c4305841d183228453016c30d8d59170907c6214822903e1185630a83a10746216230ac7a5073e1e8a2fec1490aa60d122f6c06107860e9a2f2cbc70bca076421d81d518460ee41e38c630f0202fc2bd45e583b231541998c64887710f421d45e38dba08b22ebc45d0d11116e22d868880d7055c03545d583ae1cea2e9c69311e2082221cc5330e2d109e69e8cf8883312b449940b7816e10e41ad43f78ab60fda1a3c427083103762d480dc806300c41a345cf8a921baa0aac06d02a9106620c870484e3087c13845bf825200aa2ddc3c504a116e6220843d18c116d61e3802a8b6307e423045a58faa0e7c3eb42db8742249a10dc097032e16a46e2821b0c6e11ac65b82db03b5167e0ee87148a371a2410044f585da33b406e41a5834a00c40148b4887f70a6453341a58dfa2ec2012c0250c322ae400f8b2c826304c40d2438d871a028c67d43df801e0fec1d3430f8a3617f20b1c4f50966058a00ec545003a1ae418783df069d163e4cb86a488c307541e381d9078a11821c4c2510e4901be03785e107160e2468584b2893300dc0ca8cc10931118612884610a9216ca28bc2d30a2d0ed61da8668878701341e14581874e0d341a743fb8d720fea037c06f0ee515ee0958d708af3110429b8d770ee115763a7855c8aeb0d541c642b98aea27841d082b88aeb0e8c1cf87d50fc209f43d14573862e1cbc447432d9b7a0cb419c8c0a89c300c4386402f805e00b466144b58f96229c47788eb1056025c63d85d30321114e6748401903a086c42c43e987de0fa422943e190ae0f8442e40dd8b4a167c4a84027804e245c06e80810d6d05ae1c2816a85030a04200446583f2075c1e3825086fb025c0598c8906f9110e1668ce8887f10f43104439823635c2015c02b16e210e41b28b6e887310e419a8aa088730ccc21c402b872200ac19d81d9154110e60ec8b7280572dcc19c8b70804b00ac0128031152507be214817d0302151400181ef05850a0641882830501100644f891487ff175466b43fd9a1e1aba17fc17305fd0fee1a8834e834716042c581a287eb0fd419a833316390fd6628833f16050fae2eb875a87cb0f9454c8321152d0f9619d832916a10f8e2c988511a3a358a1e1c049069d0ea61b283cc842f085c27040e181c20cd41948b7e86df04a42ff43678bea104c2da4347804636ba070caa506362a9a042c085042101d66d383e307ca0382019c03300e90b7e01982de862300cc188434580661aca18ec03318e90c0e0198c7e82cf00cc0b342f38066357a160c0330b7d0ace01985e482e300cc0b8429f806616ea133c0330bc50876019857a83a700cc33e41b3806617b20d2c04b1a8105be0ec842a82d70b0418a410388ba0eb41894033834a0cd4019816f12c100ce0e9816f02d600cc0d2810307fe0fec22181b3130208744b4812b032614a464f866707e908760d981d302de075c4c041d3866606920b7c16f03a60d5c0ec81a506660f0a0e9c1d902de00cc0d2802f066629941818de682d705ac0d98973034a0ccc0ec8a5483670cd40d24033806606960b78103078a0db41f5403380660eec081403382d605bc0d289bf036600cc0e983331391074e232816b137e11747008df5136a270414f803106061a244e641b3834a0cd44ae4033809a00ca0c9c4471b7d03a600780e882d70c6c1a3816b020605bc1b481b282d70c6c0c9865f0c2a0bcc0b58a0306520c9c4b681d31485064e18d8ddf034a05bc4dd836908c905be10e816f03260dac133421d86a605ba0c9c3fd07f6225c0c9815f020613a42ba8573043a0acc4a58ce30d1d0ace1fe83fb0fee15e42b984c112910876199821c84cf06940c9821d0056270418189cc82df040c0b783c908c905be0818267077605ba133c21d1bbe193432382b304cd08760b583eb043a0dac524421d83260c7410e89da863b0d4c1f5421d868a28ca0d9c3bf02dd064e0c9898f034b0f240814193832626840b5899b063a08720c9c16b133600bc0818303135a05740d9416b878a040e0c981a502d6269c0c981a506ce263c0818de3132506960d2836902d50d9e1e3816a863b0ccc4d58335063a2562181cde10c9e0c0a18ec31b1c02267a0d9c333135505ae0d2819302d6040c1b68353135a266c4d08de10ca219843268645191a263c1d48de8834b040c0d283eb036605bc1d486650bf20f1c232866904cd06ce0d283b907d50696081816b034a10e413380311932192c2fc81b68327064c081816b034a099c18e83eb005610e464c864b0bf206cc0b78669077a119218ec1b3077205ba0d9c1b307d60f1c232832f04cd06ce0158c6c8327040c18e8439036600ac636819306ce0d4c53043678366040c18e843903260d9c1a983bd13810d9e081831d03660d4c01584391932192c2fc86690326278a0d9c1b307720d9a0d9c3670366040c1b78a61075219942fc83c7138219a44f1436f86a20d9e0d9835314650d1e19383291bca290a0d9c103063a100447d86550bf206cc65689da8367100447d86510c9a) (ReplayFast.packedGroup 6 0x2e0c0bb8deb01120b3c0028009001601940338197004e047414f85cb032100f60008bdb03e6309c01c8c4d17620f243b34039800207dc5ed40018002313401c81fb184d00e60008c4d007207f45a44039976200e46278def0bde180c01e8c81188600041af8c4c807b00f41508408807b000462682ab176200e46278def0bea19fc2fb85c90bde180c03480290e62301c51b808b05960d7c621811f0cd500e60008c4d176200e45a4803d001a312c02d85ef0c0612041af8c42807b00e45d8800d1896016c2fb85d9058a0a841518bf10fd22e0c0bb8b830002313439880fa807300040fe8c4c80032ec401c809d184e02140008c4f001a312c02d85ef0c06320401e400188f610f4060860303ce000463388db0be503062f78210810b00e45d8843d0109027601c8bb1087a07e4042cb49034a21fa01ec361188500e65d8843d054200f45a480c1024a027401c80851892361c35640859762313c5c186690bea19fc0c98c06807304946278bb1013a301c06082a108f610f40d08a37019a00e469d8d89046608ec17884c5184e0aac2b482110e2e17bc2f98685010a370a01cc0c1019a00f45a48039024a313c5d8809d180e0a840b48937098a27a4086842703c6073c6254169989e2ec410885f50cfe08ec6138569180e147462741678a6e04bc145409d818200f45a482a1013a033411b8da5052234ea04ecb83024a313c060803d0542027462486ad1b1208d4697409d976219a42fa867f169236a404e412581820a845d8843d001a1fa426d8c4b170600b40928c070472282c1168bcf04a6319c2f785fb1132059a092cbb101820a843f48b83001a312c01e8b491bda17cc342809d024a0b2c24f412581820a843f48b83001a312c5d88ded0bee176413d80fb86f6037a060c03d16922fc4151809d83f2309a042c4a701f500f6092803d189e0034625809d180e0a8416b823d17e203045f88085176103061298255179e1de40e68c3d06562bfa042c0850181049603f859e813b00f404e8c4e81830eec624409d801a312c19f8166807b0a845d8809d170600f45f880c1046e34ec1298269179e075457f8a090bde17ec44c81d71895030601e8bf1013a2e0c5d88029054211ec21e8a37180e319c66285f50be619fc34280c1184e0aac2b48dc3023f12b420580fb8a5614c429a83028183301c0668bb1047608c469d84c509be030467c819f0af22bfa060c1cf1762301c0f18c4a807b02745c18069176200a4150847b087a06840e184cd18ce309c2f785f90c26047c60380fb05e231242f581a703be0304227803d07b22f3a08fc24105ad03ee04e83bd170502765d8843d08f600a40348cc502d605640ad809d03ba05a461382a101f6047c092839717e1049635682350a6e301a08fcbb10cd217d433f840b176219a42fa862705420b5c28982a117e21a846c4823504a60a2460340fb976233140ee806902d205ac0ad81590cd217d433f85f70052068451b80d9023a03ec6b38d69081610546a985b70c9618ba07dc16b176210f423d802900d233140ac815b013a07740b48c270cd217d433f84e9054228dc07d8165024a13c425685a117e2132426386ad046a16bc18140fb9762331408e816b01b2056c0ac86690bee17242f78613146e158c2af80fb012e1dda08ec11f023a301c0b3c1d515fd03ee16081710c3e18bc63c8a4f02ce08146a7409d976219a42fa867f0bde19742fc85f7034228dc1788c490996181405f8c8513fa17ac2db8db30aa2166428384af01f602741a241938c0a27f432981d90e7d05ae5d882a10cd207740b48c27005217dc2ec8c8b189205ac356875117e105ae06b8bb1135e037c05e837b046a2fc20b4c07f092627ba088c06911da0792001c11109f2164c00781cd03b2000c1d38469081d000e2c981cd150a076408884f90a0213a40268d410706003c1a983bb02d2161c1ea82bb092205ac0f983f70492067400141698b262a1400783db02fa05d41d38469085e0e442f485ad05f6156c3048ce90a0a0af44a783f310b904462c9804d1a820934128871d07520f4c0e68a851b1205a415b819d0b5a0bea077c2d70ca103860078011002e006402e86e30de901b6475870f096900360778447001a0384036848f03260442070c3c9078a03bc223865903b2064c0eb8ce70d8e038410b812b0bfd06ae0b8860f041505e6281835d0ca9058e19d8329182104462c983bb0a9503be1e484ff03b203bc0d58111091e058c1398179064909ce29e853b090e10a40078111072211c422385d5061a1faa0bcc39f0d81058e0078178822313fc08880ef03b205740eb83c90aba0db40b182008357075c3324163801e075c22382d7074e0ffc0b1411188e214ec29e81d70356122417140ef8cce03bc27f8111091e11ac49984ad1029044627f848f0f3503be24788610cce1674247884b0cce18543d2800f08e2073c0ae881f012e33a42d580ef058a01fc1008111091202b2088c53b03ae111c19283d10d0609cc0be81110912348a104c0970a12161410486368ccf123c406885903ae1e8c30a885d1092190c40e46658b7e0cba247c1d903ae123a1f8c7a90ffa0fc4400465f878a0dda32ac4f3104900be0178b608ca72bfc0938b82865f0cbc571836315690cbe1e283710ca62bbc57683c700560cbc55a465387722ba223bc47308ed)) (q (ReplayFast.packedGroup 6 0x9e40a981c904a2092429284ff0b5a04b2039c73100b6076c31584a503f60c2c2ba84f91b1602342c940618e5e0c5c030857280df1cc4036c1fb0496009a032c17d0ae207c201cc2db07460e7c3f0402780da1114398805b004e366c2eb845b00720d540c086e31ac500e603680270bae0dc402d873c804f1cc401c802704aa01b422280390e6215940fb81cf00ca1a0c02d84930852038c0fd8597057e0dc4392806f0f961f1c3e687b90f921f440cd82c90a4d01be249806f11e62364475841110f901be036846b092612f434b864100de22a445181bf114901be34c8493197a12b4036846b097a1a3439884d70436233c47188d704b60bca036c0390e621c941b585ce807b1de42a74039801a1cc401c805b06361de4052403980ca1cc4647844b09460af40d482730c560604036858f00720f1401e406d8e6200e400682d30aea0d543f5812480cb0194036822f09be1074211822b194a01cc0fd81f70ad605f41ed86bf0e620194036822f084610740fb822b121607ec0398ca509be15ac0be83db0d3601bc354839b059a0dc426b407380ca01b4117822b083a108c398805b0cf607ec0fb856a80db1cc4032806d003207246708073084607dc0fd86070afa0c1c0c28371073901b61b8873100b60c6c261406580ca1cc425184a504d201f423581cf07a22a1467c817d02ea060427b85930a8e15d43f586db00d901f625284a300b601f40e384e50e1602961b8854e80fb1cc402d81da80cb016c398800d09b61ce412a405b86d600e439881fb00be01740e680ad00ca01bc00682d303ee124c03e830d014a032430080e702aa1a6402d40c98e621dcc23e40a582161cc405280c902e604cc17c82550a2e044c18a407d83fa00e403781f707921cc43b982ff06be01f2056c0650072073410a406580ca0e641b88731007203c417f877300de13e402f806500ba07ec2d684a503fa07dc056830b0ae2150c1588153090502b603283a70fea05ba032c03900de129425183bb021d00e6037800d094a128c0fd80570e62124c0e68065015a092426d825501de034c2f486630b260b341448347072612641d3803906c6155a077c06f0e6201940068a66815b01940e6806f001a128c3988d41009a03bc28b80ac81df350402684a5094600d42d6816480cb0734037800d094a128c39880651a82013407785ad05e103be28b823e80cb01bc1ad81f703f612940e680ef001a1cc466b806500ae124c34c80d280cb1294251823119a20afc1618255045e05f403240ef8e621c240bc80ef0d3216f2178c0351a8201340b2406f83f61cc4178808d06be0dac25281fd03ee076402e805f0b9e01bc3f542f186be0dac1b881fb0e62076466082f10fd60e241fc8d4085e31cc401c85cf1b76013417843258df6148a18fc19f17510c6e00681da8433146410c40c5818a19d40f342db85b61f8a104c2e1012e099a030c1970f6500c62568208805f1384018802e805b00b41d5400f801e0182002c00f000905e60078178861b003c297430b801e191a00ec00f003901be007806e8613003c3b04307801e0ffa071c00f01c507be00781ee85f7003c21942f1801e1e0a076c00f01d90b8e007876a8377003c0dd42cf801e152a160c00f0dfd0af600784f28577003c2e342b7801e1ca2151c00f0b190a4600786b8821f003c0874289801e0aea13cc00f0b8109de007830c8193003c0644273801e179a134c00f06110966007830a815b003c0564255801e103a023c00f008d08fe00784fa8463003c34f422d801e178210cc00f0b21085e00782788423003c259410b801e042a0f8c00f0a89079e007842e83c70c8455341df84860d720e9c3070121047e2c1831b06662e3206fc42106320d2c1a740618b2a043a02dc1cd01be00d40c3846103be1cc424e833309aa04c40268bcd0a7210d403081fd0c02046c02d84a917d1037e0c3846103cd034e0c381b708c2074c0f3813b03c613640c38461086e00b40ef81f117fa14e40958ded051a17bc2fb85f50c061764313828b04a607345e68451079e047c19c8be901a608cc15081fd03ee2d0c5eb882f1976037a0f8c333030d078e0c384610e62077e1998c2c83a706dc0ea81b708c2061c0e981df030e04ec23080bf03c6079e1998ba883c710dc2bd41df836e118426a818683a70ccc61441b7836e074c1b28af083a70d8c55b41b7956e06dc1b18af0836f0f840068af9078e04ec33481050805069e18f8bf304322fba0d2c73103b5067e2308ab706760d945d54187830e30ac0cf818718562eb42308af702520f1461c860507b9067e1e3813a832704a409d418786c62eb204fc37d0e96027a044c1b7011217d4209846282ef05dc0c381d906662d5a0c3ca99066a05de0058b2902ee2d645978669020a2d541dc8b4882ef0f145a4416b832e025c28a82ec82d3025c0e983450c2209643494165801e164c6608545030d049623a8b07064e2c4a02dc61b035e016c0148b4a823f10dc237411d8b4a0e841d18906821b0064089831881f711041da40c1888210ea04ec29d078e04f40ec85408117159c47d40898ad20592042ca850da208fa033c363000101961498276807b18ac2a7402788e21522005c3c7000100160f886e70461000601c8c4d176200045ed81f5169232b42fa86330bee17240f98c27146e0ddc50382a1007a) (q (ReplayFast.packedGroup 6 0x342a3801908d6045435f82b907360fa40108111058a1a6c22184008043004400b81d7039e0c3c0ec800d0a8e006408a83e9057205640ec81d7001a151c0088019022a005c0e7830f08e211cc294802100aa05440bf84c5018a08ca010cdcd039e11cc0eb83d10a5211c40ec800d08d60cbc0ad802101c201540bf80a3074e1fac35f80a50c3a2c5c062830108ca08cc0058a910915056e066813d012a0b14261806105721aa41b2855d08a500862a3802100fa007a091c0ed02790086362806f0ebe0adc30e83010fd6002c0918b1700422aa44ca89d1020a2c420acc20d0c2a11c4239801f02fa031434d84430ed10546194833502a2339c2bc8c4082a3007c23283df02ee18740a88c5a822b1b1c19783df02c5037e29481d7001a151c0e781d904a61754216868302b2060408a8027003e088c02380df074e1fac3af861d060216e400581b10aba17d4313828b02c60cba0acc1cf03b2175421680510ea903762d180dd0e0e24a2002c2010022004c00281c882ab030c1f7888882a7162c151414f836e0cfc0c3414781e2007a0a2c7ff1baa1fea099cd3910bd04b616a801e824b12ac1bf8cb518f500ce0a4859b074a00ca091c0271629046614b801e822713fc00f41118496007a035c06b129a0e843ff410f8492007a085c24d003d03f633088e0812b094400f40598f3e1e643d482cd0f461854674401f803e1eb402c809481b707a43624059803e016439284430fa1036625689d6803f042c02c8095003e342408788a8803f025402c81990216169c392886501fa371400f8510806700cc06c841a8103335c00685648067332c33785dd0332020406d8342803f37543368cb70ce619dc2568ccd0fe6169c53880ff199e1a4c00f822105520aac104803300b6048c296828b18ee2262087c059031e042c3928dd5012a33a422182c50de61d343a4850f08fd042e392809500b223cc221887c80b323bc04a805904f623ac39287cb10f6190c453405980b223ac39287cb012a16a40858cea80b3044447587250f960164415829d0b660254236810e822304442d987cb11d60254288863d0d2215644534111812a04443e588eb012a144431c868b11de21ec2a484e9084a23a2088c7cb11d61c94235810f90f6062c38786f68217025c4534101831617f207ccb4d066a2a72058c0b5095a1e7404b82e10162172c2e88cb70d2a082c26081b304b614b448040b18f3a025c0c8405b895a025c170805b02d1020e37880d1016a12b43ce809705c209ec321884d10661bb437481010a160b7c0a3831d18e6183424a80b10166020c07c4101816a12b43ce82e1109a20cc285816881f71014361890c817f31e41a1820d0fb102be1478a8481330cec197406b87460e7c3fd4069801a0cc2022c06b0d89010e1e2824e8083065c05780b11926016404c88188053006c0ec832e8037005407b8027181a0e445d0801b02160db459e802901f600ac0af815b17fa07cc5ea804117ce02f465685ef0bee17cc33085c90d0a0d4c602897111f6328402182f5008a0402020c0f706a600545d0801b01ee009c606810b06da2cf40208c0901f600ac0af8bfd03e62f5423d8069104e0a8465685f30d0a17dc2e485ef0cc217ec6c4825302b600a41c88c0512e223ec650804308ae0402034c6030bde19a41744041802a0cbc5d0801b01ee009c606810b06da2cf407d802b02be05640ad8c0b017e0102021c0690bde17dc30186610b92079447d808709620ff4349404185ee2ff40f98bd508f62e8401481a1144607346518bcb03fe17bc22884171bf6134402080430c8903ee00a832f01ee0db459e810f03e62f5407d83bd181103ee0138c0d181603ec5d0801b194617bc12b83c9181d03ee22880fa821f2e8400d8027181a0db459e8bfd194617d433f83c9077a303c2428c088217005407b810b06da2cf2085c01501ee009c5d08353181a10fc60240fb839a2f2a07bc32d002b0cbc1b280fb065e042c00a81d906b20ce460a401583b2005419c8ba4802b076419c8015167e0f1461080f70b6103ee0ec80fb078a307207dcc19174614cc1dc8c1701f616d2085c32f03b20dc460f83650672306a07cc097029205142e9409591be229443c88dd0f920e944718a8d0ce21a442d380ff067e355a040cccb0cde1a2c2ee866d0c5219dc1d2859d05ba12fc63c81490426154c31880810ada133407c8209053e025408840318b5200c2084c109072903be00681868193046406440c585aa0312073c7310401034e2f28b2081970e441c640c982ea07ba056c563019502960b7873c8143049c6b84073887a32b41b38cf280df0dd42c0405b85c2096c12e81aa804f009c03781f703fa128c252805b051201f403982550762342c0328d7880e7016c0fe802700e6069403e806f03ee119c6e8835f058101ce013805b00fa129425181fb03fa07dc0378731001a0944039845908ba1714167825903020f042c0873c80e7095428d8d0b00ca053a037c02703f61cc4039800d04a201bc06684a303ee02340ce80a10bae11742868521008d02860fd873100e60034128806f019a016c03e80a10522129418585750346265a050c05b0fd60e9c189800b06021cda039c05b0e62076c315807d00e60dc41d3842a80fb03cc0e940738e62016c0ed84a5094607ec0fb80730302028405182910576) (ReplayFast.packedGroup 6 0x99c0b8865b0c7e0ca40268c470a6e01cc635828c809b0a941bf88fa80132d3c5a383290d4e14dc23c8ca10012102c0928348806b002c017814118ce17d43138cbf050a04f402c867f0bee176407c8c55024202ec2bc80a9014e14dc26482b308160a34345856e8053002c0ed83310a9e0fd431283531ba60de447d833f18890076005802f0282319c2f786030bee0cbc54a8b03154a2c14095853700e60f9c14686a103e62204564400b803e007407881d903aa07340058cc106b600746a0804d006a00b40ea805706c600a405a879d01fe141201ac3a7004e04c40e681d5006a1df4171827104760d5c1a58d2c809b0e9c0ec830906a60f0a005c01d1a8201346dd801d0016024c215401d83aa0072030c20f125e01d4304816a809f1af439a840908be030a024c0b501f60a043ce859b0aa605ac027401d80920d9400e400f83e60b54116800f09f900de01b83a70bda162c1848498803b0124030808300c602741b6810f09b6017402f802704020bfc3b981d9045217bc3308027056a0e9c6898363042216b40a5858705ce0d3c09f81bb03a20c6426e81ed003a02dc5c38b2701162e0204ec0630106017403081d900920e9c0fc81f305aa08f417f8571061a04242d68027056a0ecc05b84fd023d020e024839100ae018c00183630052214433185e901f6110c282406389fe018612882d5049a0734025c6cb079a02bc6c44049804e0764041803714ce012402e804b05fe018423083cb00c6023c186822500f71af41f6888880c7197c100807b05cd01860248083009601840ec8027039a024c53380dd05fe0efc274802d00ae0b140fc82d5047a05dc395865f01aa06bc1a0830d0bee018c1a685c9010e027c04b80b30b9a31cc345863d09ea24842c4856c8097012408d81d9004e020c0e6809314ce015c00a802d018209446c382c50e56018406e874500ae0a34176863f0ce6174420381448093020c1e2808319f601240258cc106b6094416a819d02ae04d2049c057002a00dc3f58039012601ac141827f0c2a047402e83af000e054a049c7eb013a0c240ca80ca8107019c0418615012613fc1f9806a812700e4041861503b2015c07b8283094201aa041c067010607340ec803900ae01ac2158743023a09fc1b18028810707641fd40458796007a019c3fb003d00b60418033025a00b2019c083008a00cc1f78816808b020c049804501330a6c00f4093806622f2041c8b70067028c058801f0146024c04183ed0f7e00cc4368c6b0c721a2c31b86290c7e177c1668197052e11b405f82d5014a026205fc0ef0119020e05f80a30106207205fc0a307e6024e04988c48163024c46340a3814600cc1cf80b10f86110c3d540b1816221ac01980a31a122302058c0a3033600cc1cf8dd50cde1774058801f05aa0a64051803309fe023412880d7017e0fbc4118d09100502fe3e18a570f5502c601680a38f7e065c463801f053221b41668c6b0c7e18dc2ef862909fe299c00880a3003e13fc14c82d5026e02342de88ad04fa2072052c5530149028e05f809880ab128400f4033919221bc3e08055118500b604c802d117a21cc46487c3058e320a016c093013200b43e087230e4e21bc1d0854c805b0c5c04c8553005a0e94051871b0e3e21a41658033151a205c00f866d0cde0a7431485dd0d16029605f84e919a900b63de802d0f55028e1648c8281270fb40494099916a1eec45988b110ce342445740939196011602287ab008a1ef4016c2cd005a33a2041c3ed07de2082022c04507da21c2022c045117201561d08442808b34241f688ba805b0e7c3e04021909a204443186a11085004600681cf078e11240ec802d03ae04f4085837306ca2a4400f819d01061574008842d150a024c0be832f09ee0112008c36503b2075c1e3810b027a007c04a82d5005a01542bf85471b1200441eb8295020606041ac838a80230e6c0088020812714a4129842d150a0a2c0be84f70c4e21d430e4083827a02643f582b906b22a14111809304ed0156013802d03ae151c2b283c7012a112407181f306b21242028c12f0b7d00b61b280a306760ca40ec83c703ae02540fc8a9100a219340fd81f300aa020c085820d08d62f8462d802d1715028e028864d03b2075c1e3809503f607e40f9805501062a44085820d08d60d9405180a50642188456540a5959a00b458b40a383c62aa2028c64d03b20142041c1d906ca0f9202ac1d90c6a07641b28b1506523162028c3650c3900b62208c670bee17242f78603005a0c8c66288811ada1ddc2b18c790c5a1a446ab404f8162020a01fc3df056d00ee294856506f2007c14a801d0192018c0f384c5044e055418f81af1ace17bc61d80fd186500860eb81d90042013c022832e8043076439e836d03ae00342a381d90e7a01bc36381cf0076008401f805101be1afa028c73d0a8e01bc07080e88043073c0eb802101c203b2010c0f304f20864010403b80760864365404f86e614a40eb800d0a8e009c0ec846b013a0f1c1b28359012a2a4430e8387058a1fac2ae85b9051a2a0422940458d8e0d940b1401183b2075c3aa801700220144027859308e20434030800d00aa025416a819d00890156354859308e2009c06b80f5033a1a6c25d80cf18d60b340a182010c7e01fc49d40218b261aa40eb81d900c2004400b81cf061e)))) (q (q (ReplayFast.packedGroup 6 0xb4028846b039e016c1c88069007a0d8c0028bdf17922f4c0338bd4807b008c4e885f70b9200f417085f30d0a17bc2fd8603087a22046b68c97075605842a98149095a31ec2cd80a90d1a0c0c65b86290416354c18884551a8501a601189d10bea189c2fb8649087a000464c8005169e2cdc59e8b3b00cf14dc09783ce80b7002c02d8067198e195a02dc33b02ed014600080050016076c029854e805f0f1c004c001000a042c004802f0087002c00683f4805f00040048051004600140d785f70bb2004419f8bfb03c22e4a004c0050002042c005831b039e00bc021800900020014085805b001601a202dc33b002200141b78bf8808711ac0218009872200a40044043801611ac0148330805f0cfc014800100160014085831b039e0cd45c24029800200141e2810a80130004005800502160c6c01180530a3e0024294843d0002002c011800502160c6c0d785f30d0a043c16281f903e600b402985770b86125c0b08127192e086c1464009887a0004005800502160c6c0d785f30d0a17d431385f70b9217bc30181b9021e0b140fc81f3005a014c2e18577034e125c01e8161110235b464b82af055a0eac305818b0052166c02d40018002010c398800b03ae0fd2000c363003e00bc120800b000206dc0218245160a001456a84cd0ad2075c21c8b0080030d8c0eb8001003e008c4e885f30d0a17d433f802f048a090421e80430e62002c1a9876f10aa002464a8ca7082611e420f84ea8003010c19d8000805f0d8c038836d00ea01c40058043005e27442f986850002075c580849b06c22bf203ac33503ae01d4021843d000a04a419f826517e501d602181d7010501c60058043010e01c40db8363001610f40028aa515aa1d7454a4071866a021c0eb800b008600bc03a89d10bee176400285f1067e061c0388bf280eb021c0eb800b008600bc4e885ef0cc217ec0e5800502762db45938b85038601dc19e807506562dac0728b7f11f62e041c082fc810f007c121804303ae0d8c005802f13a217d433f8005010e2c042468ad4810f0014041833f06de2fca041c33f170901de0e0833716d101d6005813880e304a40c14043878e007c0388005008501c60fc87310022007c121824100162a440da85f50cfe01c403a80050016034c58e869d15b901d6038801f04860044398824100162a440da807515562c7c08283b9163101d6038801f04860044398824100162a440da85f30d0a01dc03a8365162d01de00f824104860044398800b152206d42fa867f00e2001400581bd0772134a03ac10703e62b42038c33f0676007c12180110e6209040058a91036a17dc2ec807119fe00441b28b8e80e30044002836517f100ae1028310800b007c0158373000900f604b809b010d00ae01e8299052e00ac03880e680e7064c0db4071805a00141dc8239046e00ac00581d307520c1403881e903d60bec2c9407180160014008804f07c1018e11280da809b36e40ce403d800a00ac1e385bb000900ae0028011046a002c11e823b058a07e416a802d0a9204f4015803d006900ae005813d000a00442a4820d002a00ac094805900420c9405583650e8900f611a823b047a00f41dc80048093185401c828300d500f600280110016076c0e3826f027a152438583e2806b1bbc0244029895a0a1c2d484f50c6e32dc1058693040e05b43da81610819002642a876f0ad20fd2002c01f000a075c147829701a20014398800b046e00bc11c827b005a00241e68d89054206d42fa86330282002c42a876f07ea0cc42b48089072235d434082d0803b01e406286cc800b007c00e80050c0200240468027006a00a4235801d000a18040168009007a002c1978141036217cc34285f50cfe0cd46068bfd018e303a01ec79d0a0a106405a4035803a0014300854700520204013804d03ea0db401e8227008e176c01a403d804e05040d885f50cfe0024294803c809b00740028601004e05040d885f50cfe00a4238800908ee14a41008079018a00f62f18155098a13bc1b18c2e806b1fac03340298016076c01e8005803e0014004800d011a003401384cf02aa05040d885f50c4e094c00581b706c616f40b38c2e800b00141e4801c800b009c002801f089a002c0ed826d038a002415d812303da023c1004005804e113400581db038e007406680090052369400289e880530674013844d0016076c13681c5003a002415d827900e21d9200ec009012a003400f801d001600f418d401d8012025426d800b063604f413681c70012002c12a8091003a023c100819d00ed002600480198476007a004c1f906c6002c017800903f600a40eb82b518ce17bc301823d03e600646c182a107ea1894440875680330024005823d0052075c00c81df006a013419884b70a9d013613582d6806b16b400cc0290012075c26d823d00160a4c29f82d909c60bac00c85430a9d00a6004800b001a0c6c1dd870b0a9d00761378216801307e40048235003d00260fd8363041a0074005813d197e0164017814118ce17bc33080290676000423582c506a601340048781164e2e1c01a8b80809b0cec6078b3d181a301401ac07306520a9409288fa8013002c09e8cbf00b20cec017814118ce17cc34285f50cfe17dc2ec85ef0cc200d400480a70152319c2fa8627050a17dc2ec85ef0cc2028405d83e70172) (ReplayFast.packedGroup 5 0xebc3a1828b061a162c311803f00de17ec3f5803108ae008a014cd8900d60ea4015802f00521cac0c440058e62075c0024021830e0ccc010401f8b76007a031c063003d007600e801e801f003c00f404b8096007a01bc037003d01fe057801e80fb11dc00f40018002053203bc0c5003d01d6000819e80e7021400f40718002155a001c003003d01b600082a680d30004218406780020faa032c0010aa9001e003801e80c3000467b405b8002339a02cc21f003d0146112801e809b140400f4043847a007a020c001174100f60008ba4806300045cc402f80022d8a015c001177900a60008bc0804700045dc402180020c7a005c0dd00c10026000826302160834010400583aa007c002824104f6002408d81cb0532053c0688d390bd2164c17786630c7e0b342e8800b00fe023c13c83f1022e1fac020400b805a08040ee80228013090413d8299052e016430a85e9005a00c409983ed10b1001600f8119053200140fc8009000200a4005836907d500260a7800100b21b4c39983eb074611b41b48bbe800b046400f829904f6001410081dd001201cc01686631a7217a416680239a620fc2004c20103ba00b4147829904f6008c0a74005803e0464016828f0532072c068827b046a090c0f982d5000a0024000817b067e00045608a9f15862ac45578ab3017a133451582030c2e02b40154009800200140168059007a002401780ab0c9d00f602c809705c22044010885f1072218c4268843031a12b42cd826104be0402017c00106ca0faa014c001067205ea011c00105c2016401186d30e6613b436b84b9095a34c4667884f106618342b0850b0439008e02c88091a62203a005c0010c762af2004c0010011001600080051525002655f8533158500160008b23166a2cac4db8b308003008c0008005001600240ed8053005d00260048001000a019a004c029001200140008042801300f40168005000200a4006811103e6007c16a81cf071e1174162810b00160024197874700fa03ac1de804d006a143414a8065075900f60148011039e002c30c800d0282319c2f785fb06c600040058009065e00145628ad5035a2bea014c03d0016153c011c3c70051002600080050012008c021c15d00d9008e000800b03b600140298023078a00be005854e80470024000800500d9002601780230012010a011c335000200bc00480510046050463385f50c4e00140e7805a80a30024017805080cf00340fc811080b730345fa8bd100ce3152028c00b07e900f600280010016014c0ed400980120004002803d0792044201ec1f9003e0024123802f058a008c4e885f50c4e17dc2e4800103e6)) (q (ReplayFast.packedGroup 4 0x36003819d025a0b140058003005a00140098997001a073c02d806100360e9c1c2803505ca17541c78019076d004e00180668017000c019801100c20db4001800b006600440308005001a025408880cd00b60e9c1c0800701be11c403e80270402009403c8275003a01dc00980171afa025408880cd004e055401d8335036d002e0968027001607cc002808100060004008800d00c2151c1d385db008e005400c83bd09cd00560e7800d00220014025810a8003076c3bc80008017000c00280df03b615240008067077e1c2a001c0210016001c0ec8057000a0054024800300e20f1c00f400b804204b40f981f9058a073400381d900ae009c0168005002a012401a80730015000e011800300c9008e1a88036804307640194007828e001a00dc32f066a0102007c1db00a60002003c0070132003c0028007012a0034087802d0042017402f8057003601ec028808f0619006e013820100c6222439a80ff0811003e002813c800f00140038113027a076402a4007800a07e40fd812d027a07640e6800700860f1466c805d00be015c2d68065002a003c038806b007209fc08e400f809a07e40fd838306a60eec0074015807a0ccc00d40078236042c034806d000e005403f86ca802b00a40854007821604f402f8057023600540148253000e) (q (ReplayFast.packedGroup 1 0xb4003800500ce11ac030801b0722003428280b50bd20364402400d800e002c2ea85928013002c0018007000a04b40068011001e010c00c806d0011) (ReplayFast.packedGroup 0 0x2c001802d000e0014004800d002201140008059009e01d2006c00b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19487 : (runProg 6 (evenMask 217) (s19487,get4 s19487 0) p19487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h82 h84 h86 h88 h102 h106 h108 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19487 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4903 u72 72) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z6254,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7642,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3506⟩,⟨⟨Z249,(R (R (R Z5114 u26 26) u78 78) u126 126),Z249,Z249⟩,⟨Z1404,Z6664,Z1404,Z1404⟩,(R u49 Z2719 49),Z3794⟩,⟨⟨(R u15 Z524 15),(R Z5606 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1712,Z6845,Z1712,Z1712⟩,(R u106 Z3011 106),(R (R Z4130 u78 78) u87 87)⟩,⟨⟨(R u79 Z751 79),Z6019,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2004,Z7129,Z2004,Z2004⟩,(R u127 Z3250 127),(R Z4674 u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4964 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1264,Z6451,Z1264,Z1264⟩,⟨(R u113 Z2530 113),Z7686,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3578⟩,⟨⟨(R u79 Z341 79),(R (R Z5418 u26 26) u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,Z6736,Z1447,Z1447⟩,(R (R Z2779 u22 22) u38 38),Z3849⟩,⟨⟨(R u44 Z569 44),(R (R Z5731 u96 96) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6883,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u127 Z3061 127),(R (R Z4350 u87 87) u109 109)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6071,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z2048 36),(R Z7228 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u63 Z3269 63),(R Z4745 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4999 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1326,Z6558,Z1326,Z1326⟩,⟨(R u49 Z2550 49),Z7740,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3619⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5502 u87 87) u109 109) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1496,(R Z6762 u82 82),Z1496,Z1496⟩,(R Z2884 u24 24),(R Z3915 u87 87)⟩,⟨⟨(R Z617 u108 108),(R (R Z5857 u112 112) u120 120),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1871,Z6981,Z1871,Z1871⟩,Z3112,(R (R Z4406 u26 26) u112 112)⟩,⟨⟨(R Z940 u20 20),Z6139,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2171 106),(R Z7277 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3352,(R (R (R Z4810 u72 72) u87 87) u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z5055 u120 120) u126 126),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1356,Z6607,Z1356,Z1356⟩,⟨(R u113 Z2633 113),Z7832,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3703⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z5540 u26 26) u96 96),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6818,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2955 113),(R Z4042 u72 72)⟩,⟨⟨Z692,(R Z5963 u82 82),Z692,Z692⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z7043 u82 82),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,Z3186,(R Z4494 u109 109)⟩,⟨⟨Z1038,(R Z6202 u82 82),Z1038,Z1038⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7454,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3458,(R (R (R Z4855 u72 72) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4910 u78 78) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1153 u24 24),Z6262,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2510 49),Z7646,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3525⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5134 u78 78) u112 112),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1417 u26 26),Z6706,(R Z1417 u26 26),(R Z1417 u26 26)⟩,(R u113 Z2739 113),Z3817⟩,⟨⟨(R u79 Z539 79),(R Z5648 u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1785,Z6853,Z1785,Z1785⟩,(R u63 Z3024 63),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R u15 Z759 15),Z6026,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2025,Z7136,Z2025,Z2025⟩,(R u127 Z3254 127),(R (R Z4698 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4973 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1274,Z6494,Z1274,Z1274⟩,⟨(R u113 Z2534 113),Z7691,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3589⟩,⟨⟨Z364,(R (R (R Z5430 u26 26) u87 87) u126 126),Z364,Z364⟩,⟨Z1455,Z6741,Z1455,Z1455⟩,(R u63 Z2811 63),Z3868⟩,⟨⟨(R u44 Z580 44),(R (R Z5748 u96 96) u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6894,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z3071,(R Z4362 u87 87)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6090,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2104 u42 42),(R Z7238 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3273 63),(R (R Z4750 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5008 u96 96) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1335 u82 82),Z6563,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u113 Z2570 113),Z7748,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3639⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5507 u87 87) u120 120) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,Z6783,Z1504,Z1504⟩,(R u49 Z2917 49),(R Z3963 u120 120)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5863 u109 109) u112 112) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1894 u38 38),Z6994,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z3121 u108 108),(R (R Z4417 u26 26) u126 126)⟩,⟨⟨(R Z969 u87 87),Z6159,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z7297,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,Z3378,(R (R (R Z4815 u26 26) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5091 u78 78) u87 87) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1369,Z6623,Z1369,Z1369⟩,Z2645,Z3739⟩,⟨⟨(R u106 Z489 106),(R (R (R Z5577 u26 26) u109 109) u112 112),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1628 u24 24),Z6823,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2965,(R Z4077 u96 96)⟩,⟨⟨(R u15 Z728 15),Z5983,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1963 102),Z7058,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3195,(R Z4510 u126 126)⟩,⟨⟨(R u86 Z1057 86),(R Z6210 u82 82),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7578,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3464,(R Z4877 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4919 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1248,Z6290,Z1248,Z1248⟩,⟨(R u49 Z2515 49),Z7653,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3543⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R (R Z5145 u78 78) u96 96) u120 120),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u84 Z1428 84),Z6713,(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2750,Z3829⟩,⟨⟨(R u79 Z550 79),(R (R Z5659 u96 96) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1810,Z6863,Z1810,Z1810⟩,(R u63 Z3036 63),(R (R Z4178 u78 78) u120 120)⟩,⟨⟨(R u15 Z763 15),(R Z6034 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2030,Z7157,Z2030,Z2030⟩,(R u127 Z3260 127),(R Z4714 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4979,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1286,Z6538,Z1286,Z1286⟩,⟨(R u49 Z2542 49),Z7702,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3596⟩,⟨⟨(R Z377 u24 24),(R (R Z5450 u87 87) u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1470,(R Z6749 u82 82),Z1470,Z1470⟩,(R u63 Z2826 63),Z3879⟩,⟨⟨Z593,(R (R Z5752 u96 96) u126 126),Z593,Z593⟩,⟨(R u36 Z1831 36),(R Z6914 u82 82),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z3084,(R Z4374 u26 26)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z6099,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u106 Z2112 106),(R Z7250 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3320,(R (R (R Z4757 u72 72) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5043 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1340 u82 82),Z6576,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u49 Z2598 49),Z7766,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3666⟩,⟨⟨(R u65 Z449 65),(R (R Z5517 u26 26) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6792,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,(R u49 Z2929 49),(R (R Z3994 u26 26) u72 72)⟩,⟨⟨(R u15 Z634 15),(R (R Z5872 u120 120) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1951 102),Z7002,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u63 Z3127 63),(R Z4426 u96 96)⟩,⟨⟨(R u84 Z1005 84),(R Z6174 u82 82),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u44 Z2191 44),Z7360,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3397,(R (R (R Z4825 u26 26) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5100 u78 78) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1388,Z6642,Z1388,Z1388⟩,(R u84 Z2682 84),Z3761⟩,⟨⟨(R u106 Z501 106),(R (R Z5584 u26 26) u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6829,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2990 u26 26) u42 42),Z4100⟩,⟨⟨(R u15 Z741 15),Z5994,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z7111,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,(R u63 Z3234 63),(R (R Z4538 u96 96) u112 112)⟩,⟨⟨(R Z1075 u87 87),(R Z6226 u82 82),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u44 Z2261 44),Z7590,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3489,(R (R Z4890 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4958 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1259 u26 26),Z6347,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2525 113),Z7670,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3559⟩,⟨⟨(R u15 Z309 15),(R (R Z5188 u78 78) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u84 Z1435 84),Z6724,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2775 u22 22),Z3842⟩,⟨⟨(R u79 Z557 79),(R (R Z5698 u109 109) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1815 u100 100),Z6871,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z3050 127),(R Z4322 u87 87)⟩,⟨⟨(R u15 Z767 15),Z6062,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2038,(R Z7181 u82 82),Z2038,Z2038⟩,(R u63 Z3265 63),(R (R Z4733 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4989,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1318,Z6543,Z1318,Z1318⟩,⟨(R u49 Z2546 49),Z7731,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3615⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1490,(R Z6754 u82 82),Z1490,Z1490⟩,Z2870,Z3885⟩,⟨⟨(R Z613 u108 108),(R (R Z5832 u112 112) u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6960,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u44 Z3091 44),(R Z4390 u26 26)⟩,⟨⟨Z917,Z6130,Z917,Z917⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z7258 u82 82),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3326,(R (R (R Z4799 u26 26) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5051 u112 112) u120 120),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1349,Z6595,Z1349,Z1349⟩,⟨(R u113 Z2621 113),Z7780,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3686⟩,⟨⟨Z460,(R (R Z5529 u26 26) u120 120),Z460,Z460⟩,⟨Z1553,Z6812,Z1553,Z1553⟩,(R u113 Z2946 113),(R Z4018 u72 72)⟩,⟨⟨Z676,Z5955,Z676,Z676⟩,⟨(R u110 (R u102 Z1955 102) 110),Z7021,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,(R u127 Z3163 127),(R Z4466 u126 126)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R Z6194 u82 82),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2237 u108 108),Z7444,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3418,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5104 u26 26) u78 78) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1393,Z6648,Z1393,Z1393⟩,(R u49 Z2706 49),Z3765⟩,⟨⟨(R u15 Z513 15),Z5596,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6838,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u106 Z3001 106),(R Z4110 u120 120)⟩,⟨⟨(R u79 Z745 79),Z6002,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1977,Z7121,Z1977,Z1977⟩,(R u63 Z3244 63),(R (R Z4551 u96 96) u126 126)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z6242,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2319 u46 46),Z7615,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3496,(R (R (R Z4898 u72 72) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4906 u78 78) u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1141,Z6255,Z1141,Z1141⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7643,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3517⟩,⟨⟨Z258,(R Z5115 u78 78),Z258,Z258⟩,⟨Z1413,Z6670,Z1413,Z1413⟩,(R u113 Z2731 113),Z3810⟩,⟨⟨(R u15 Z529 15),(R (R Z5607 u96 96) u126 126),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6846,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R Z3013 u126 126),(R (R Z4134 u26 26) u78 78)⟩,⟨⟨(R u79 Z752 79),Z6020,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2009,Z7130,Z2009,Z2009⟩,(R u127 Z3251 127),(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4965 u87 87) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1265,Z6453,Z1265,Z1265⟩,⟨(R u113 Z2531 113),Z7687,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3581⟩,⟨⟨(R u79 Z344 79),(R (R Z5419 u26 26) u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1452,Z6737,Z1452,Z1452⟩,(R u102 (R u86 Z2789 86) 102),Z3854⟩,⟨⟨Z573,(R (R Z5739 u96 96) u112 112),Z573,Z573⟩,⟨(R u36 Z1824 36),(R Z6884 u82 82),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u127 Z3062 127),(R (R Z4357 u87 87) u120 120)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6075,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z2049 36),(R Z7231 u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u63 Z3270 63),(R (R Z4747 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5000,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1327,Z6559,Z1327,Z1327⟩,⟨(R u49 Z2551 49),Z7741,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3620⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5503 u87 87) u112 112) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1497,(R Z6763 u82 82),Z1497,Z1497⟩,(R Z2885 u24 24),(R Z3931 u96 96)⟩,⟨⟨Z618,(R Z5858 u112 112),Z618,Z618⟩,⟨Z1886,Z6982,Z1886,Z1886⟩,(R Z3118 u108 108),(R (R Z4408 u26 26) u112 112)⟩,⟨⟨(R Z941 u20 20),Z6143,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2172 106),(R Z7290 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3357,(R (R (R Z4812 u72 72) u87 87) u126 126)⟩⟩,⟨⟨⟨Z194,(R Z5056 u126 126),Z194,Z194⟩,⟨Z1357,Z6618,Z1357,Z1357⟩,⟨(R u113 Z2634 113),Z7842,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3704⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R (R Z5541 u26 26) u96 96) u126 126),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6819,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2956 113),(R (R Z4046 u72 72) u126 126)⟩,⟨⟨(R Z694 u46 46),Z5966,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u102 Z1960 102),(R Z7046 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3188,(R Z4498 u112 112)⟩,⟨⟨(R Z1044 u22 22),(R Z6203 u82 82),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 Z2248 44),Z7458,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3460,(R (R (R Z4856 u72 72) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4915 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1154 u24 24),Z6270,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2511 49),Z7649,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3536⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5135 u78 78) u120 120),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1418 u20 20) u26 26),Z6707,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,(R u113 Z2743 113),Z3823⟩,⟨⟨(R u79 Z543 79),(R Z5650 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1791,Z6854,Z1791,Z1791⟩,(R u63 Z3025 63),(R Z4166 u78 78)⟩,⟨⟨(R u15 Z760 15),Z6027,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2027,Z7138,Z2027,Z2027⟩,(R u127 Z3257 127),(R Z4702 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4975 u26 26) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1282,Z6522,Z1282,Z1282⟩,⟨(R u113 Z2535 113),Z7694,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3591⟩,⟨⟨Z366,(R (R Z5432 u87 87) u96 96),Z366,Z366⟩,⟨Z1456,Z6745,Z1456,Z1456⟩,(R u63 Z2814 63),Z3873⟩,⟨⟨(R u44 Z581 44),(R (R (R Z5749 u96 96) u112 112) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u36 Z1828 36),(R Z6904 u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z3075,(R (R Z4366 u87 87) u126 126)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6091,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2105 u42 42),(R Z7241 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3274 63),(R (R (R Z4753 u72 72) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5009 u96 96) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1336 u82 82),Z6566,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u113 Z2572 113),Z7751,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3641⟩,⟨⟨(R u65 Z437 65),(R (R Z5508 u87 87) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,Z6784,Z1510,Z1510⟩,(R u49 Z2920 49),(R Z3971 u126 126)⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5865 u109 109) u112 112) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1900 102),Z6998,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z3122 u108 108),(R (R Z4418 u26 26) u126 126)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z6160,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u106 Z2182 106),Z7333,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3392,(R (R (R Z4822 u26 26) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5097 u78 78) u87 87) u109 109),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1371,Z6627,Z1371,Z1371⟩,Z2647,Z3756⟩,⟨⟨(R u106 Z495 106),(R (R (R Z5581 u26 26) u112 112) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1629,Z6826,Z1629,Z1629⟩,(R Z2987 u26 26),(R Z4078 u96 96)⟩,⟨⟨(R u15 Z731 15),Z5990,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z7072,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,Z3199,(R Z4522 u96 96)⟩,⟨⟨(R u86 Z1058 86),(R Z6211 u82 82),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2252 44),Z7585,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3465,(R (R Z4879 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4920 u78 78) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1254,Z6310,Z1254,Z1254⟩,⟨(R u49 Z2518 49),Z7657,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3553⟩,⟨⟨Z300,(R (R Z5146 u78 78) u96 96),Z300,Z300⟩,⟨(R u84 Z1429 84),(R Z6714 u82 82),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2753,Z3830⟩,⟨⟨(R u79 Z551 79),(R (R Z5660 u96 96) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1812 u100 100),Z6866,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z3037 63),(R (R Z4186 u78 78) u126 126)⟩,⟨⟨(R u15 Z764 15),(R Z6035 u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z2035 36),Z7170,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u127 Z3261 127),(R Z4716 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4980 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1287,Z6539,Z1287,Z1287⟩,⟨(R u49 Z2543 49),Z7711,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3602⟩,⟨⟨(R Z378 u24 24),(R (R Z5451 u87 87) u120 120),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1471,(R Z6751 u82 82),Z1471,Z1471⟩,(R u127 Z2846 127),Z3880⟩,⟨⟨Z602,(R Z5824 u112 112),Z602,Z602⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z6915 u82 82),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,(R u44 Z3085 44),(R Z4375 u26 26)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z6102 u82 82),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u106 Z2113 106),(R Z7254 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3323,(R (R (R Z4764 u72 72) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5044 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,Z6590,Z1341,Z1341⟩,⟨(R u49 Z2608 49),Z7767,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3668⟩,⟨⟨(R u65 Z452 65),(R (R Z5518 u26 26) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6807,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u49 Z2932 49),(R Z3998 u72 72)⟩,⟨⟨(R u79 Z656 79),Z5891,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z7006,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,(R u63 Z3128 63),Z4438⟩,⟨⟨(R u84 Z1006 84),(R Z6182 u82 82),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2229,Z7413,Z2229,Z2229⟩,Z3399,(R (R Z4827 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z5101 u78 78) u87 87) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1389,Z6643,Z1389,Z1389⟩,(R u84 Z2688 84),Z3762⟩,⟨⟨(R u106 Z505 106),(R (R (R Z5585 u26 26) u120 120) u126 126),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6832,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2991 u26 26) u42 42),(R Z4102 u109 109)⟩,⟨⟨(R u79 Z742 79),Z5995,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z7115,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R u63 Z3235 63),(R (R Z4542 u96 96) u120 120)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z6230 u82 82),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z7594,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3491,(R (R Z4891 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4960 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1260 u26 26),Z6407,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2526 113),Z7671,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3560⟩,⟨⟨(R u15 Z314 15),(R (R (R Z5189 u78 78) u112 112) u126 126),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1436,Z6728,Z1436,Z1436⟩,(R (R Z2776 u22 22) u38 38),Z3845⟩,⟨⟨Z565,(R (R Z5704 u112 112) u126 126),Z565,Z565⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6873,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R u127 Z3051 127),(R (R Z4325 u87 87) u96 96)⟩,⟨⟨(R u15 Z768 15),Z6063,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2039,(R Z7191 u82 82),Z2039,Z2039⟩,(R u63 Z3266 63),(R (R Z4737 u26 26) u72 72)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4990 u126 126),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1320,Z6544,Z1320,Z1320⟩,⟨(R u49 Z2547 49),Z7732,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3616⟩,⟨⟨(R u1 Z411 1),(R (R Z5462 u87 87) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1491,(R Z6755 u82 82),Z1491,Z1491⟩,Z2871,Z3886⟩,⟨⟨(R Z614 u108 108),(R Z5833 u112 112),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6961,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z3099,(R Z4398 u26 26)⟩,⟨⟨Z934,Z6131,Z934,Z934⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z7262 u82 82),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,Z3327,(R (R Z4801 u72 72) u87 87)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5052 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1350,Z6599,Z1350,Z1350⟩,⟨(R u113 Z2622 113),Z7781,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3688⟩,⟨⟨Z470,(R (R Z5531 u26 26) u126 126),Z470,Z470⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6815,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2947 113),(R Z4026 u72 72)⟩,⟨⟨Z682,Z5958,Z682,Z682⟩,⟨(R u102 Z1956 102),Z7035,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z3165 127),(R Z4470 u96 96)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),(R Z6195 u82 82),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2238 u108 108),Z7446,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3420,(R (R Z4838 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z5111 u26 26) u78 78) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1394,Z6651,Z1394,Z1394⟩,(R u49 Z2707 49),Z3769⟩,⟨⟨(R u15 Z517 15),(R Z5597 u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6839,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u106 Z3005 106),Z4114⟩,⟨⟨(R u79 Z746 79),Z6004,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1978,Z7125,Z1978,Z1978⟩,(R u63 Z3247 63),(R Z4634 u112 112)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z6246,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7630,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3498,(R (R Z4899 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4908 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1142,Z6256,Z1142,Z1142⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7644,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3521⟩,⟨⟨(R Z268 u22 22),(R (R Z5116 u78 78) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1415 u20 20) u26 26),Z6702,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,(R u113 Z2733 113),Z3813⟩,⟨⟨(R u15 Z530 15),(R Z5639 u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6847,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z3018,(R Z4138 u78 78)⟩,⟨⟨(R u79 Z753 79),Z6022,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2010,Z7134,Z2010,Z2010⟩,(R u127 Z3252 127),(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4966 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1267,Z6454,Z1267,Z1267⟩,⟨(R u113 Z2532 113),Z7688,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3582⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z5420 u26 26) u87 87) u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1453,Z6738,Z1453,Z1453⟩,(R u102 (R u86 Z2798 86) 102),Z3861⟩,⟨⟨Z577,(R Z5741 u96 96),Z577,Z577⟩,⟨(R u36 Z1825 36),Z6890,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u127 Z3063 127),(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6076,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2050,(R Z7235 u82 82),Z2050,Z2050⟩,(R u63 Z3271 63),(R (R Z4748 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5001 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,Z6560,Z1330,Z1330⟩,⟨(R u113 Z2568 113),Z7745,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3632⟩,⟨⟨(R u1 Z424 1),(R (R Z5504 u87 87) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1500,Z6769,Z1500,Z1500⟩,Z2912,Z3943⟩,⟨⟨(R u15 Z619 15),(R (R Z5859 u112 112) u126 126),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1892 u38 38),Z6992,(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3119,(R (R Z4410 u26 26) u120 120)⟩,⟨⟨(R u84 Z951 84),Z6144,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z7291 u82 82),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,Z3372,(R (R Z4813 u26 26) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5088 u26 26) u78 78) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1361,Z6619,Z1361,Z1361⟩,⟨(R u113 Z2635 113),Z7852,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3706⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z5560 u26 26),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6820,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2958 113),(R Z4062 u87 87)⟩,⟨⟨(R Z695 u46 46),Z5970,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z7050 u82 82),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,Z3190,(R Z4502 u120 120)⟩,⟨⟨(R Z1046 u22 22),(R Z6206 u82 82),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2249 44),Z7567,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3462,(R (R Z4857 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4917 u78 78) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1235,Z6282,Z1235,Z1235⟩,⟨(R u49 Z2512 49),Z7650,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3540⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5136 u78 78),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1420 u20 20) u26 26),Z6708,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,(R u113 Z2744 113),Z3826⟩,⟨⟨(R u79 Z544 79),(R Z5652 u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1808,Z6856,Z1808,Z1808⟩,(R u63 Z3030 63),(R (R Z4170 u78 78) u109 109)⟩,⟨⟨(R u15 Z761 15),Z6028,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2028,Z7142,Z2028,Z2028⟩,(R u127 Z3258 127),(R (R Z4706 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4976 u26 26) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1283,Z6534,Z1283,Z1283⟩,⟨(R u113 Z2537 113),Z7695,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3594⟩,⟨⟨(R Z374 u24 24),(R (R Z5439 u87 87) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1464,Z6747,Z1464,Z1464⟩,(R u63 Z2815 63),Z3874⟩,⟨⟨Z582,(R (R Z5750 u96 96) u120 120),Z582,Z582⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z6907 u82 82),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,Z3080,(R Z4370 u26 26)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6095,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2107 u42 42),(R Z7245 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R (R (R Z4754 u26 26) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5010 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1338 u82 82),Z6567,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2593 u82 82),Z7752,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3644⟩,⟨⟨(R u65 Z440 65),(R Z5509 u26 26),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1516,Z6786,Z1516,Z1516⟩,(R u49 Z2921 49),(R Z3974 u72 72)⟩,⟨⟨(R u15 Z630 15),(R (R Z5869 u112 112) u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u102 Z1901 102),Z6999,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R Z3123 u108 108),(R (R Z4419 u26 26) u126 126)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z6163,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z7343,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3393,(R (R (R Z4823 u26 26) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z5098 u78 78) u87 87) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1381,Z6631,Z1381,Z1381⟩,(R u36 Z2664 36),Z3758⟩,⟨⟨Z499,(R (R Z5582 u26 26) u112 112),Z499,Z499⟩,⟨(R Z1630 u24 24),Z6827,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R Z2988 u26 26) u42 42),(R Z4079 u96 96)⟩,⟨⟨(R u15 Z732 15),Z5991,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z7097,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,(R Z3200 u46 46),(R Z4530 u96 96)⟩,⟨⟨(R u86 Z1059 86),(R Z6222 u82 82),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7586,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3467,(R (R Z4880 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4952 u26 26) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1256 u26 26),Z6312,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2521 49),Z7664,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3555⟩,⟨⟨(R u15 Z305 15),(R (R Z5179 u78 78) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1430,Z6721,Z1430,Z1430⟩,Z2755,Z3831⟩,⟨⟨(R u79 Z555 79),(R Z5661 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1813 u100 100),Z6867,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z3045 127),(R (R Z4314 u26 26) u87 87)⟩,⟨⟨(R u15 Z765 15),Z6038,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z2036 36),Z7171,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u127 Z3263 127),(R (R Z4726 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4987 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1315,Z6540,Z1315,Z1315⟩,⟨(R u49 Z2544 49),Z7715,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3613⟩,⟨⟨(R Z379 u24 24),(R (R Z5453 u87 87) u126 126),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1479,(R Z6752 u82 82),Z1479,Z1479⟩,(R u127 Z2849 127),Z3881⟩,⟨⟨Z605,(R Z5825 u120 120),Z605,Z605⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6916 u82 82),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,Z3086,(R (R Z4378 u26 26) u96 96)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z6103 u82 82),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u106 Z2119 106),(R Z7255 u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3324,(R (R Z4766 u72 72) u78 78)⟩⟩,⟨⟨⟨Z139,Z5045,Z139,Z139⟩,⟨Z1343,Z6591,Z1343,Z1343⟩,⟨(R u49 Z2609 49),Z7768,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3670⟩,⟨⟨Z455,(R Z5519 u26 26),Z455,Z455⟩,⟨(R u86 Z1531 86),Z6808,(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u113 Z2940 113),(R Z4002 u72 72)⟩,⟨⟨(R u79 Z658 79),Z5915,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1953 102),Z7016,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u63 Z3137 63),(R Z4450 u109 109)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R Z6186 u82 82),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2235,Z7424,Z2235,Z2235⟩,Z3412,(R (R Z4834 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5102 u26 26) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1390,Z6644,Z1390,Z1390⟩,(R (R Z2694 u100 100) u120 120),Z3763⟩,⟨⟨(R Z506 u78 78),(R (R Z5586 u26 26) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6833,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u106 Z2994 106),(R Z4106 u112 112)⟩,⟨⟨(R u79 Z743 79),Z5996,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1969 102),Z7118,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u63 Z3239 63),(R Z4546 u96 96)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z6231 u82 82),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u44 (R Z2265 u42 42) 44),Z7595,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,Z3493,(R Z4892 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4962 u87 87) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1261,Z6410,Z1261,Z1261⟩,⟨(R u113 Z2527 113),Z7672,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3561⟩,⟨⟨(R u15 Z317 15),(R (R (R Z5191 u78 78) u120 120) u126 126),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u84 Z1440 84),Z6729,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R Z2777 u22 22) u38 38),Z3847⟩,⟨⟨Z567,(R (R Z5706 u120 120) u126 126),Z567,Z567⟩,⟨(R u36 Z1821 36),Z6881,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u127 Z3056 127),(R (R Z4326 u87 87) u96 96)⟩,⟨⟨(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),Z6064,(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112)⟩,⟨Z2040,(R Z7216 u82 82),Z2040,Z2040⟩,(R u63 Z3267 63),(R Z4738 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z4991 u96 96),Z88,Z88⟩,⟨Z1321,Z6546,Z1321,Z1321⟩,⟨(R u49 Z2548 49),Z7734,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3617⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5463 u87 87) u96 96) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1494,(R Z6757 u82 82),Z1494,Z1494⟩,(R Z2882 u24 24),(R Z3895 u72 72)⟩,⟨⟨(R Z615 u108 108),(R (R Z5834 u112 112) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u36 Z1837 36),Z6972,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z3108,(R Z4400 u26 26)⟩,⟨⟨Z936,Z6132,Z936,Z936⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z7272 u82 82),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,Z3328,(R (R (R Z4802 u72 72) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5053 u112 112) u126 126),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1351,Z6600,Z1351,Z1351⟩,⟨(R u113 Z2623 113),Z7800,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3697⟩,⟨⟨(R Z480 u26 26),(R (R (R Z5538 u26 26) u96 96) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6816,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2952 113),(R (R Z4034 u72 72) u112 112)⟩,⟨⟨Z685,Z5959,Z685,Z685⟩,⟨(R u102 Z1957 102),(R Z7041 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z3175 u109 109) u126 126),Z4482⟩,⟨⟨Z1023,(R Z6196 u82 82),Z1023,Z1023⟩,⟨(R Z2240 u108 108),Z7450,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3452,(R (R Z4846 u72 72) u120 120)⟩⟩,⟨⟨⟨Z244,(R (R (R Z5112 u26 26) u78 78) u120 120),Z244,Z244⟩,⟨Z1400,Z6652,Z1400,Z1400⟩,(R u49 Z2713 49),Z3773⟩,⟨⟨(R u15 Z518 15),(R (R Z5604 u96 96) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6840,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3006,Z4116⟩,⟨⟨(R u79 Z747 79),Z6006,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2001,Z7126,Z2001,Z2001⟩,(R u127 Z3248 127),(R Z4638 u120 120)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z6250,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7633,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3500,(R (R (R Z4900 u72 72) u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4909 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1151 u24 24),Z6258,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2478 u46 46),Z7645,(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3524⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5125 u78 78),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1416 u20 20) u26 26),Z6703,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,(R u113 Z2738 113),Z3814⟩,⟨⟨(R u15 Z531 15),(R (R Z5647 u112 112) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6849,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u63 Z3023 63),(R Z4142 u78 78)⟩,⟨⟨(R u79 Z757 79),Z6023,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2024,Z7135,Z2024,Z2024⟩,(R u127 Z3253 127),Z4688⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4968 u26 26) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1268,Z6456,Z1268,Z1268⟩,⟨(R u113 Z2533 113),Z7690,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3585⟩,⟨⟨Z354,(R (R (R Z5427 u26 26) u87 87) u112 112),Z354,Z354⟩,⟨Z1454,Z6739,Z1454,Z1454⟩,(R u63 Z2808 63),Z3866⟩,⟨⟨Z579,(R (R (R Z5747 u96 96) u112 112) u120 120),Z579,Z579⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6891,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,Z3068,(R (R Z4359 u87 87) u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6079,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120),(R Z7237 u82 82),(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120)⟩,(R u63 Z3272 63),(R Z4749 u72 72)⟩⟩,⟨⟨⟨Z113,(R Z5006 u96 96),Z113,Z113⟩,⟨Z1333,Z6562,Z1333,Z1333⟩,⟨(R u113 Z2569 113),Z7747,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3637⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5505 u87 87) u112 112) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,Z6782,Z1503,Z1503⟩,(R u49 Z2914 49),(R Z3955 u109 109)⟩,⟨⟨(R u15 Z620 15),(R Z5860 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1893 u38 38),Z6993,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z3120 u108 108),(R (R Z4411 u26 26) u120 120)⟩,⟨⟨(R u84 Z952 84),Z6158,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z7292 u82 82),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3375,(R (R Z4814 u26 26) u72 72)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5090 u78 78) u87 87),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1366,Z6620,Z1366,Z1366⟩,(R u113 Z2636 113),Z3732⟩,⟨⟨Z488,(R (R Z5573 u26 26) u112 112),Z488,Z488⟩,⟨Z1619,Z6822,Z1619,Z1619⟩,Z2961,Z4074⟩,⟨⟨(R u15 Z726 15),Z5978,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1962 102),(R Z7051 u82 82),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z3192,Z4506⟩,⟨⟨(R Z1048 u22 22),(R Z6207 u82 82),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7568,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3463,(R (R (R Z4858 u72 72) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4918 u78 78) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1247,Z6286,Z1247,Z1247⟩,⟨(R u49 Z2514 49),Z7651,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3542⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R (R Z5144 u78 78) u96 96) u112 112),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u84 Z1422 84),Z6711,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u113 Z2745 113),Z3827⟩,⟨⟨(R u79 Z545 79),(R (R Z5658 u96 96) u109 109),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1809,Z6860,Z1809,Z1809⟩,(R u63 Z3031 63),(R (R Z4174 u78 78) u112 112)⟩,⟨⟨(R u15 Z762 15),Z6031,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,Z7155,Z2029,Z2029⟩,(R u127 Z3259 127),(R (R Z4710 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4977 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1285,Z6536,Z1285,Z1285⟩,⟨(R u113 Z2540 113),Z7696,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3595⟩,⟨⟨(R Z376 u24 24),(R (R Z5443 u87 87) u96 96),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1465,(R Z6748 u82 82),Z1465,Z1465⟩,(R u63 Z2824 63),Z3875⟩,⟨⟨(R u44 Z585 44),(R (R (R Z5751 u96 96) u120 120) u126 126),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u36 Z1830 36),(R Z6910 u82 82),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z3082,(R Z4371 u26 26)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z6098,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2108 u42 42),(R Z7248 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3317,(R (R Z4756 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5011 u96 96) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1339 u82 82),Z6574,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2594,Z7753,Z2594,Z2594⟩,Z3661⟩,⟨⟨(R u65 Z446 65),(R (R Z5510 u26 26) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1521 u22 22) u26 26),Z6790,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,(R u49 Z2927 49),(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R u15 Z632 15),(R (R Z5871 u112 112) u126 126),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1923 u109 109),Z7000,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3124,Z4422⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z6170 u82 82),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2189,Z7355,Z2189,Z2189⟩,Z3395,(R (R Z4824 u26 26) u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5099 u78 78) u87 87) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1382,Z6632,Z1382,Z1382⟩,(R Z2669 u20 20),Z3759⟩,⟨⟨(R u106 Z500 106),(R (R (R Z5583 u26 26) u112 112) u126 126),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1631 u24 24),Z6828,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R (R Z2989 u26 26) u42 42),Z4098⟩,⟨⟨(R u15 Z734 15),Z5992,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1966 102),Z7108,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R Z3201 u46 46),(R (R Z4534 u96 96) u109 109)⟩,⟨⟨Z1069,(R Z6224 u82 82),Z1069,Z1069⟩,⟨(R u44 (R u36 Z2260 36) 44),Z7588,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3488,(R (R Z4882 u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4955 u87 87) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1257 u26 26),Z6338,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u49 Z2524 49),Z7667,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3557⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5183 u78 78) u109 109) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u84 Z1434 84),Z6722,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2764,Z3832⟩,⟨⟨(R u79 Z556 79),(R (R Z5662 u96 96) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1814 u100 100),Z6868,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z3049 127),(R Z4318 u87 87)⟩,⟨⟨(R u15 Z766 15),Z6054,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z2037 36),(R Z7175 u82 82),(R u36 Z2037 36),(R u36 Z2037 36)⟩,Z3264,(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4988 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1317,Z6541,Z1317,Z1317⟩,⟨(R u49 Z2545 49),Z7720,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3614⟩,⟨⟨Z406,(R (R (R Z5460 u87 87) u96 96) u112 112),Z406,Z406⟩,⟨Z1480,(R Z6753 u82 82),Z1480,Z1480⟩,(R (R Z2855 u87 87) u120 120),Z3884⟩,⟨⟨Z612,Z5826,Z612,Z612⟩,⟨(R u36 Z1834 36),Z6922,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u44 Z3087 44),(R (R Z4379 u26 26) u96 96)⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6106,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2135 u109 109),(R Z7256 u82 82),(R Z2135 u109 109),(R Z2135 u109 109)⟩,Z3325,(R (R (R Z4767 u72 72) u78 78) u126 126)⟩⟩,⟨⟨⟨Z141,(R Z5046 u126 126),Z141,Z141⟩,⟨Z1345,Z6592,Z1345,Z1345⟩,⟨(R u49 Z2610 49),Z7779,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3680⟩,⟨⟨Z459,(R (R Z5521 u26 26) u96 96),Z459,Z459⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z6809,(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,(R u113 Z2943 113),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R (R Z669 u78 78) u109 109),Z5954,(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨(R u102 Z1954 102),Z7019,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u63 Z3140 63),(R Z4458 u120 120)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z6190 u82 82),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2236 u108 108),Z7434,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3417,(R (R Z4835 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5103 u26 26) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1392,Z6647,Z1392,Z1392⟩,Z2700,Z3764⟩,⟨⟨Z512,(R Z5587 u96 96),Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6836,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2995,(R Z4108 u112 112)⟩,⟨⟨(R u79 Z744 79),Z5998,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1973 102),Z7120,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u63 Z3241 63),(R (R Z4550 u96 96) u126 126)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z6234,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2318 u46 46),Z7602,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3495,(R (R (R Z4894 u72 72) u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4963 u87 87) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1262,Z6412,Z1262,Z1262⟩,⟨(R u113 Z2528 113),Z7685,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3575⟩,⟨⟨(R u15 Z320 15),(R (R Z5192 u78 78) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1443 u96 96),(R Z6731 u82 82),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R (R Z2778 u22 22) u38 38),Z3848⟩,⟨⟨Z568,(R Z5707 u126 126),Z568,Z568⟩,⟨(R u36 Z1822 36),Z6882,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u127 Z3057 127),(R (R Z4327 u87 87) u96 96)⟩,⟨⟨Z811,Z6067,Z811,Z811⟩,⟨(R u36 Z2047 36),(R Z7227 u82 82),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u63 Z3268 63),(R (R Z4740 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4998 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1324,Z6548,Z1324,Z1324⟩,⟨(R u49 Z2549 49),Z7738,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3618⟩,⟨⟨(R u1 Z415 1),(R (R Z5495 u87 87) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1495,(R Z6761 u82 82),Z1495,Z1495⟩,(R Z2883 u24 24),(R Z3903 u78 78)⟩,⟨⟨(R Z616 u108 108),(R Z5835 u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6979,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,Z3110,(R (R Z4402 u26 26) u109 109)⟩,⟨⟨Z937,Z6135,Z937,Z937⟩,⟨(R u106 Z2170 106),(R Z7275 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3342,(R (R (R Z4809 u72 72) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5054 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1355,Z6603,Z1355,Z1355⟩,⟨(R u113 Z2632 113),Z7831,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3699⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R (R Z5539 u26 26) u96 96) u120 120),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6817,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2953 113),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨Z688,(R Z5962 u82 82),Z688,Z688⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z7042 u82 82),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,Z3182,Z4490⟩,⟨⟨Z1037,(R Z6198 u82 82),Z1037,Z1037⟩,⟨Z2241,Z7452,Z2241,Z2241⟩,Z3456,(R (R Z4848 u72 72) u126 126)⟩⟩,⟨⟨⟨Z247,(R (R Z5113 u26 26) u78 78),Z247,Z247⟩,⟨Z1401,Z6662,Z1401,Z1401⟩,(R u49 Z2718 49),Z3774⟩,⟨⟨(R u15 Z519 15),(R (R Z5605 u96 96) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6841,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u106 Z3007 106),(R Z4118 u126 126)⟩,⟨⟨(R u79 Z748 79),Z6018,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2002,Z7128,Z2002,Z2002⟩,(R u127 Z3249 127),(R Z4646 u126 126)⟩,⟨⟨(R u86 Z1122 86),Z6251,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7640,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3501,(R (R Z4901 u72 72) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19487 ok19487)
