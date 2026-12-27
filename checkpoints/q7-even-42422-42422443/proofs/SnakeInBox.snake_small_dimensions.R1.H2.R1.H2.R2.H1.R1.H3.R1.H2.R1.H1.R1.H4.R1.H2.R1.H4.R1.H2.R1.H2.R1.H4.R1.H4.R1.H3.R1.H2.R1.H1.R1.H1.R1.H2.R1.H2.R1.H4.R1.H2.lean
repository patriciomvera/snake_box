import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s19353 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954855485616750616) (lf 90117) (lf 90117)) (node (lf 57728186064937) (lf 9150666042126304673878) (lf 57728186064937) (lf 57728186064937)) (lf 999917328870719638) (lf 68727329235005)) (node (node (lf 7453250302387237781643) (lf 1117024657037197336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133053390676114) (lf 909834886264209420) (lf 133053390676114) (lf 133053390676114)) (lf 1990885) (lf 3440927)) (node (node (lf 7748434236364146507923) (lf 963862685005971496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548475) (lf 120959433146416) (lf 1548475) (lf 1548475)) (lf 1941613) (lf 3449251)) (node (node (lf 121506572181645) (lf 963886874261880884) (lf 121506572181645) (lf 121506572181645)) (node (lf 12322920481182758518798) (lf 9003074071839315427408) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 136905641320661) (lf 6862945479326081286160))) (node (node (node (lf 1409359877) (lf 5100699672) (lf 1409359877) (lf 1409359877)) (node (lf 58827831894059) (lf 882782501905465352) (lf 58827831894059) (lf 58827831894059)) (lf 696345) (lf 9335178535360133824700)) (node (node (lf 5301739535) (lf 819740899189112860) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 7674692292762348781588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15906676933) (lf 3244337)) (node (node (lf 954848892909928580) (lf 819750793317351470) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17181376672) (lf 1098986073164251186) (lf 17181376672) (lf 17181376672)) (lf 16175194347) (lf 4496719896)) (node (node (lf 1826977) (lf 102259682246714) (lf 1826977) (lf 1826977)) (lf 62127843434513) (lf 7986667575) (lf 819734301850910736))) (node (node (node (lf 11208302727) (lf 927843783054671896) (lf 11208302727) (lf 11208302727)) (node (lf 1941693) (lf 6936777487219280986120) (lf 1941693) (lf 1941693)) (lf 9224371956933029675162) (lf 8658067569)) (node (node (lf 44533509398541) (lf 1134992876326453276) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772715033) (lf 828753594659766310) (lf 31339772715033) (lf 31339772715033)) (lf 16577781927) (lf 3506491)) (node (node (lf 1269787) (lf 963865983540854830) (lf 1269787) (lf 1269787)) (node (lf 1035941177349128326) (lf 8117504244514963456060) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507192107241) (lf 136352529055816)) (node (node (lf 1319057) (lf 119852807848008) (lf 1319057) (lf 1319057)) (lf 133605092925651) (lf 136905775554793) (lf 1134986279256653840))) (node (node (node (lf 92918464454791) (lf 136347495530520) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695639569) (lf 8117504215927661133832) (lf 62125695639569) (lf 62125695639569)) (lf 139103053766869) (lf 3293449)) (node (node (lf 936836693155233928) (lf 92363808997416) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 94905178124558541550600218) (lf 8117504234619358806058) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9150666052579048063144) (lf 3162467)) (node (node (lf 51129237020685) (lf 100060390408244) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053962173398212802) (lf 1044949475913433168) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16846332147) (lf 1080943082922508304)) (node (node (lf 100617059360903) (lf 1117005965339246668) (lf 100617059360903) (lf 100617059360903)) (lf 6241820693) (lf 8389615707) (lf 783712100156669976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134999473395925016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766217) (lf 1004417075508805644) (lf 11342766217) (lf 11342766217)) (lf 712789) (lf 139105067245805)) (node (node (lf 9887797105876965343236) (lf 756690504405811228) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987412501) (lf 1062957273595084812) (lf 64324987412501) (lf 64324987412501)) (lf 1892547) (lf 3211559)) (node (node (lf 29139004497941) (lf 927833887450169384) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 1044943972181000240) (lf 16980091067) (lf 16980091067)) (lf 16175177963) (lf 3391869)) (node (node (lf 8117414157133615939732) (lf 837769591349788726) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 131405532684431) (lf 136905641205973) (lf 7822176171160722800656))) (node (node (node (lf 13221568645) (lf 131948911951896) (lf 13221568645) (lf 13221568645)) (node (lf 11745452171) (lf 8117233999950018412552) (lf 11745452171) (lf 11745452171)) (lf 991305) (lf 974959)) (node (node (lf 11745239183) (lf 9150422815860589019164) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 945863683820109844) (lf 101717107859607) (lf 101717107859607)) (lf 1876165) (lf 3309875)) (node (node (lf 3691175943) (lf 954858784151732270) (lf 3691175943) (lf 3691175943)) (node (lf 1630403) (lf 936856486981271608) (lf 1630403) (lf 1630403)) (lf 16040943823) (lf 5100560408)) (node (node (lf 1237135) (lf 1135009369000837178) (lf 1237135) (lf 1237135)) (lf 62127843418129) (lf 16712130743) (lf 837748700360425488))) (node (node (node (lf 11208417415) (lf 1116994970222805016) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 8560117987306438590472) (lf 1433647) (lf 1433647)) (lf 6241869909) (lf 1056881)) (node (node (lf 82209907429036952849072140) (lf 8855392004271011168284) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 66524279119913) (lf 8560118003799113007142) (lf 66524279119913) (lf 66524279119913)) (lf 66528037642313) (lf 3547567)) (node (node (lf 10537361555) (lf 954858784151928878) (lf 10537361555) (lf 10537361555)) (node (lf 57729796874311) (lf 8560280145480326545468) (lf 57729796874311) (lf 57729796874311)) (lf 132507057856721) (lf 702640708586242064)) (node (node (lf 1384581) (lf 1080977167783411784) (lf 1384581) (lf 1384581)) (lf 133605092909203) (lf 141303956283577) (lf 1116971880478769168))) (node (node (node (lf 756683911430455428) (lf 1117005965339246616) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1369155862660448272) (lf 8707908112678497615880) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 1135028616763703452) (lf 3457297)) (node (node (lf 3422724115) (lf 1134999473396023336) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 1044936275599491120) (lf 138001260109995) (lf 138001260109995)) (lf 1117024664621449384) (lf 3309929)) (node (node (lf 85837127537679366701088780) (lf 102259413696564) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8634058124478159274122) (lf 1044950575425060946) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577880243) (lf 702640710196887568)) (node (node (lf 1035927981531660455) (lf 1135023662652096588) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 134704470319253) (lf 16980599019) (lf 954848888546885656)))) (node (node (node (node (lf 1138823) (lf 95662612267032) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 122610312052828) (lf 128104447402121) (lf 128104447402121)) (lf 712777) (lf 141304224719069)) (node (node (lf 9731940491) (lf 783712102170083356) (lf 9731940491) (lf 9731940491)) (node (lf 64325524299797) (lf 882796796362145812) (lf 64325524299797) (lf 64325524299797)) (lf 1089999768121016514) (lf 3244331)) (node (node (lf 46732801187861) (lf 1080956277062467624) (lf 46732801187861) (lf 46732801187861)) (node (lf 516155) (lf 1099005860212703280) (lf 516155) (lf 516155)) (lf 16980517101) (lf 3539325)) (node (node (lf 270359) (lf 1080963973643829302) (lf 270359) (lf 270359)) (lf 8781650092566125265038) (lf 1117027414004498644) (lf 783705504831881232))) (node (node (node (lf 1220741) (lf 100060390408216) (lf 1220741) (lf 1220741)) (node (lf 1053944579064422538) (lf 828737101985349640) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 121510733439179) (lf 2105583)) (node (node (lf 13892706439) (lf 963856087936204828) (lf 13892706439) (lf 13892706439)) (node (lf 1107986675685277862) (lf 1098986071150985236) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 6912794663) (lf 3408183)) (node (node (lf 12282159239) (lf 7822239238048180518958) (lf 12282159239) (lf 12282159239)) (node (lf 116561454579844) (lf 8560226100085774745656) (lf 116561454579844) (lf 116561454579844)) (lf 16040714415) (lf 116561319460888)) (node (node (lf 2214830105) (lf 9150539925943575281722) (lf 2214830105) (lf 2214830105)) (lf 132505178595473) (lf 16577781943) (lf 8855274904083629555728))) (node (node (node (lf 1122313) (lf 131948912115736) (lf 1122313) (lf 1122313)) (node (lf 91277957943849737030778894) (lf 891820487486259208) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 6241820749) (lf 17249018097)) (node (node (lf 114908697059469) (lf 9150566931048665137180) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622839) (lf 1044942876830400550) (lf 16711622839) (lf 16711622839)) (lf 108807456308923179341512744) (lf 3318163)) (node (node (lf 12550627475) (lf 9150512897748741242926) (lf 12550627475) (lf 12550627475)) (node (lf 57729259986953) (lf 936857587298205766) (lf 57729259986953) (lf 57729259986953)) (lf 1085498367919587536) (lf 819734300642705424)) (node (node (lf 30239724216359) (lf 1117009263874179144) (lf 30239724216359) (lf 30239724216359)) (lf 8929206034056095482002) (lf 9445854497302812360888) (lf 9150539902853831098384))) (node (node (node (lf 2885787659) (lf 1080980466318344216) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 882796795825274892) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1827031) (lf 3293461)) (node (node (lf 10403094675) (lf 9150404808059149271080) (lf 10403094675) (lf 10403094675)) (node (lf 1126003273486385306) (lf 990895278289027120) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 16846266603) (lf 3457393)) (node (node (lf 86322065875085) (lf 113254932742196) (lf 86322065875085) (lf 86322065875085)) (node (lf 59929625469003) (lf 1062970471492714588) (lf 59929625469003) (lf 59929625469003)) (lf 9224480056519836713138) (lf 702640711807500304)) (node (node (lf 1384489) (lf 1117024657037197388) (lf 1384489) (lf 1384489)) (lf 990909030104334484) (lf 16846315707) (lf 1116978477548142616)))) (node (node (node (node (lf 1597587) (lf 1135002771930857496) (lf 1597587) (lf 1597587)) (node (lf 128105521160329) (lf 1062972121162809418) (lf 128105521160329) (lf 128105521160329)) (lf 5839069209) (lf 9445872513900345131228)) (node (node (lf 10537246853) (lf 85767007666204) (lf 10537246853) (lf 10537246853)) (node (lf 31339772796967) (lf 882803393432010772) (lf 31339772796967) (lf 31339772796967)) (lf 16443580645) (lf 3457327)) (node (node (lf 117108525670533) (lf 9298113868637915480104) (lf 117108525670533) (lf 117108525670533)) (node (lf 12617973920) (lf 891820490304831538) (lf 12617973920) (lf 12617973920)) (lf 7584211023) (lf 3539327)) (node (node (lf 10551816850932691550222) (lf 1116992771199696950) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 44535523155985) (lf 8121147479) (lf 79169669464080))) (node (node (node (lf 4764803079) (lf 1080963973643681816) (lf 4764803079) (lf 4764803079)) (node (lf 12684976269) (lf 936823494652854280) (lf 12684976269) (lf 12684976269)) (lf 121510733373595) (lf 2023663)) (node (node (lf 26939175854093) (lf 954848888547278876) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515577) (lf 9002947938064399990804) (lf 1515577) (lf 1515577)) (lf 15638257831) (lf 3359035)) (node (node (lf 31337759285257) (lf 7822257252446690033710) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217821732469624815622) (lf 990899682778251324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129722499121) (lf 4832264227)) (node (node (lf 270361) (lf 9298276008120105762874) (lf 270361) (lf 270361)) (lf 131955422773392) (lf 66528306077753) (lf 954842291477479440))) (node (node (node (lf 40134926082057) (lf 116553870311448) (lf 40134926082057) (lf 40134926082057)) (node (lf 130853629116558) (lf 990899679288590344) (lf 130853629116558) (lf 130853629116558)) (lf 6241755165) (lf 3187075)) (node (node (lf 114909770817677) (lf 783718698971414568) (lf 114909770817677) (lf 114909770817677)) (node (lf 1531963) (lf 882808892466626602) (lf 1531963) (lf 1531963)) (lf 132506789388457) (lf 3473761)) (node (node (lf 14698373275) (lf 9150548926545760272430) (lf 14698373275) (lf 14698373275)) (node (lf 7047028745) (lf 1044946177378549834) (lf 7047028745) (lf 7047028745)) (lf 7852679251) (lf 927820693310210064)) (node (node (lf 100617059377319) (lf 1135039055815114824) (lf 100617059377319) (lf 100617059377319)) (lf 5704933397) (lf 1153058410180968632) (lf 9150666003643397701648))) (node (node (node (lf 13624254603) (lf 1117010363385823256) (lf 13624254603) (lf 13624254603)) (node (lf 133603213598867) (lf 882806691430072332) (lf 133603213598867) (lf 133603213598867)) (lf 876647) (lf 3440925)) (node (node (lf 14161207443) (lf 8855274917277769089064) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860085) (lf 108864805060656) (lf 68723570860085) (lf 68723570860085)) (lf 16846250187) (lf 3178869)) (node (node (lf 88521223348365) (lf 138546787188788) (lf 88521223348365) (lf 88521223348365)) (node (lf 51132727140365) (lf 1099008064604766316) (lf 51132727140365) (lf 51132727140365)) (lf 68727329169461) (lf 9150287701274697891856)) (node (node (lf 31338833174537) (lf 8855401042256591503444) (lf 31338833174537) (lf 31338833174537)) (lf 1098999269653250196) (lf 9298289549712696230074) (lf 819747494782369816))))) (node (node (node (node (node (lf 90119) (lf 963862685005709336) (lf 90119) (lf 90119)) (node (lf 57727649128457) (lf 9298276023513268551766) (lf 57727649128457) (lf 57727649128457)) (lf 1108007568553951382) (lf 114852675792889672658288700)) (node (node (lf 1155085) (lf 1135043453861691416) (lf 1155085) (lf 1155085)) (node (lf 33538930286643) (lf 936856484028481548) (lf 33538930286643) (lf 33538930286643)) (lf 1876163) (lf 3490079)) (node (node (lf 15944596496403) (lf 1080956277062434856) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685107357) (lf 127556503011376) (lf 12685107357) (lf 12685107357)) (lf 68727060930637) (lf 3187075)) (node (node (lf 121508719730837) (lf 1080980466318344244) (lf 121508719730837) (lf 121508719730837)) (node (lf 114912858300615) (lf 9003002015344788996178) (lf 114912858300615) (lf 114912858300615)) (lf 139104664576213) (lf 756683907067609104))) (node (node (node (lf 9463472261) (lf 113254932578328) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 666607514862911496) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 8120868937) (lf 9445872510601273245884)) (node (node (lf 5301985295) (lf 9150404801462079504412) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 891820488291565588) (lf 101717107957927) (lf 101717107957927)) (lf 1941733) (lf 3326257)) (node (node (lf 116558702747780) (lf 837765192095268910) (lf 116558702747780) (lf 116558702747780)) (node (lf 581699) (lf 8117504239017405317170) (lf 581699) (lf 581699)) (lf 16175194343) (lf 4832124952)) (node (node (lf 1269911) (lf 954865381221662778) (lf 1269911) (lf 1269911)) (lf 5436448841) (lf 16712130803) (lf 819734302119346192))) (node (node (node (lf 13355786375) (lf 954865381221548056) (lf 13355786375) (lf 13355786375)) (node (lf 1941645) (lf 882803392626704392) (lf 1941645) (lf 1941645)) (lf 9224371956933029609626) (lf 1056893)) (node (node (lf 26940249612297) (lf 9150512887853136592924) (lf 26940249612297) (lf 26940249612297)) (node (lf 66524279136297) (lf 107763279986726) (lf 66524279136297) (lf 66524279136297)) (lf 15503777959) (lf 3522875)) (node (node (lf 3959660571) (lf 1080959575597318190) (lf 3959660571) (lf 3959660571)) (node (lf 1035945575395639430) (lf 8560226102284798001212) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192107217) (lf 136347495530531)) (node (node (lf 319523) (lf 131948912148552) (lf 319523) (lf 319523)) (lf 118211795902611) (lf 136905775554745) (lf 927820693310636048))) (node (node (node (lf 92918464454789) (lf 138546787221528) (lf 92918464454789) (lf 92918464454789)) (node (lf 1369121227842846736) (lf 8560226073697495678984) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 121510733455517) (lf 3178765)) (node (node (lf 936836693155217544) (lf 92364077432872) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103916399648939) (lf 828760191729549360) (lf 103916399648939) (lf 103916399648939)) (lf 1080992019110461608) (lf 3228003)) (node (node (lf 51131384569877) (lf 954863182198259764) (lf 51131384569877) (lf 51131384569877)) (node (lf 981897982089117834) (lf 1062963874422947920) (lf 981897982089117834) (lf 981897982089117834)) (lf 16443662547) (lf 1116971880478343184)) (node (node (lf 127005875364007) (lf 1135020364117164108) (lf 127005875364007) (lf 127005875364007)) (lf 7852433429) (lf 8389615675) (lf 85766739034136)))) (node (node (node (node (lf 1106053) (lf 95661001654296) (lf 1106053) (lf 1106053)) (node (lf 15637749927) (lf 1062972117002059788) (lf 15637749927) (lf 15637749927)) (lf 5839167561) (lf 139105067245789)) (node (node (lf 9887797112474236461066) (lf 7822176177757792567324) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 33538930286613) (lf 1098986070614114316) (lf 33538930286613) (lf 33538930286613)) (lf 1990891) (lf 3227943)) (node (node (lf 46731190542357) (lf 954855485617045544) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548445) (lf 990906273405468720) (lf 1548445) (lf 1548445)) (lf 16980484331) (lf 3416479)) (node (node (lf 8117414157133615939724) (lf 7822257256844736544822) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8781650092566125297862) (lf 139104664461525) (lf 9150341744470226436112))) (node (node (node (lf 10000375941) (lf 136347495333912) (lf 10000375941) (lf 10000375941)) (node (lf 15772016811) (lf 6789149491433807593480) (lf 15772016811) (lf 15772016811)) (lf 598041) (lf 14093889000144529899582)) (node (node (lf 13892722831) (lf 85767007830044) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669479) (lf 990899680093896724) (lf 135802102669479) (lf 135802102669479)) (lf 7047274567) (lf 3375413)) (node (node (lf 5838921751) (lf 963865983540690990) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 1044942878038360120) (lf 1663171) (lf 1663171)) (lf 16040943791) (lf 5100822552)) (node (node (lf 1826959) (lf 1080966172667117626) (lf 1826959) (lf 1826959)) (lf 7583965257) (lf 16577880279) (lf 837748700628860944))) (node (node (node (lf 13355901063) (lf 5100863512) (lf 13355901063) (lf 13355901063)) (node (lf 26941189349415) (lf 882808890184925192) (lf 26941189349415) (lf 26941189349415)) (lf 6241869901) (lf 17249050873)) (node (node (lf 82209907429036952849072136) (lf 9150539909450900865052) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 66524279119897) (lf 882808892198191142) (lf 66524279119897) (lf 66524279119897)) (lf 66528037642281) (lf 3162439)) (node (node (lf 10537361547) (lf 1080959575597350958) (lf 10537361547) (lf 10537361547)) (node (lf 44535120453641) (lf 8707908141265799938108) (lf 44535120453641) (lf 44535120453641)) (lf 141303419347153) (lf 756683904919994384)) (node (node (lf 1876137) (lf 963886874261880904) (lf 1876137) (lf 1876137)) (lf 133605361344659) (lf 136905641238713) (lf 1134986279256686608))) (node (node (node (lf 92368171745412) (lf 1135020364117164056) (lf 92368171745412) (lf 92368171745412)) (node (lf 1466419) (lf 882786900220477452) (lf 1466419) (lf 1466419)) (lf 138553297944732) (lf 3490065)) (node (node (lf 5570207763) (lf 819747495990444072) (lf 5570207763) (lf 5570207763)) (node (lf 846779546229620890) (lf 1098979471933243440) (lf 846779546229620890) (lf 846779546229620890)) (lf 7315742763) (lf 3342697)) (node (node (lf 85837127663781805736280084) (lf 102259682132020) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 51132727140427) (lf 1062964973934575698) (lf 51132727140427) (lf 51132727140427)) (lf 16846315731) (lf 6715317483540607893520)) (node (node (lf 1035923583082487942) (lf 1117010363385823308) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 134705007206597) (lf 16980599003) (lf 963856087935844376)))) (node (node (node (node (lf 1204359) (lf 954858784151683096) (lf 1204359) (lf 1204359)) (node (lf 12416524425) (lf 127556503011391) (lf 12416524425) (lf 12416524425)) (lf 991319) (lf 141304224719037)) (node (node (lf 10537246859) (lf 7822203199355556839452) (lf 10537246859) (lf 10537246859)) (node (lf 11363716799950966136882) (lf 828743699055116308) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 7315726437) (lf 3309867)) (node (node (lf 83418980840614172431630340) (lf 1116985074618302504) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516151) (lf 7674674294856513683506) (lf 516151) (lf 516151)) (lf 16980484325) (lf 3359103)) (node (node (lf 221207) (lf 1116992771199664182) (lf 221207) (lf 221207)) (lf 8781650092016033906830) (lf 1135041812513980628) (lf 783705505100316688))) (node (node (node (lf 13221666949) (lf 100060658843672) (lf 13221666949) (lf 13221666949)) (node (lf 1548459) (lf 846751500763267080) (lf 1548459) (lf 1548459)) (lf 138003542139091) (lf 2105567)) (node (node (lf 13892968591) (lf 1080949679992668188) (lf 13892968591) (lf 13892968591)) (node (lf 1107986675685277846) (lf 8117504222524730900500) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 16040927463) (lf 3424567)) (node (node (lf 14429642887) (lf 9150404811357684154414) (lf 14429642887) (lf 14429642887)) (node (lf 125357547602052) (lf 8707800052675719594040) (lf 125357547602052) (lf 125357547602052)) (lf 1974385) (lf 117660831105048)) (node (node (lf 2214830097) (lf 9298113878533520130106) (lf 2214830097) (lf 2214830097)) (lf 16107839694) (lf 16577650871) (lf 9150422809263519252496))) (node (node (node (lf 22541666230281) (lf 136347495497752) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218677297294) (lf 909834885995773960) (lf 96218677297294) (lf 96218677297294)) (lf 8389369941) (lf 2105593)) (node (node (lf 114908697059465) (lf 9298140883638609985564) (lf 114908697059465) (lf 114908697059465)) (node (lf 136901614297257) (lf 1062957275339915302) (lf 136901614297257) (lf 136901614297257)) (lf 136905372803303) (lf 3375457)) (node (node (lf 14698111123) (lf 7896161322331974303790) (lf 14698111123) (lf 14698111123)) (node (lf 7047094345) (lf 1044943978355294278) (lf 7047094345) (lf 7047094345)) (lf 1153054011731837136) (lf 837748699420622864)) (node (node (lf 88858040197222780681601030) (lf 1135023662652096584) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1744981) (lf 1153058410315284664) (lf 9298113855443775946768))) (node (node (node (lf 5033271307) (lf 1117009263874179096) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 7674611223571009454092) (lf 102816619585683) (lf 102816619585683)) (lf 1827023) (lf 3424537)) (node (node (lf 12013707411) (lf 837761894499958824) (lf 12013707411) (lf 12013707411)) (node (lf 1126002723126591642) (lf 1044938474622779440) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15906726091) (lf 3482023)) (node (node (lf 103914386186389) (lf 116553870278708) (lf 103914386186389) (lf 103914386186389)) (node (lf 51132458688525) (lf 1098999268511744092) (lf 51132458688525) (lf 51132458688525)) (lf 68727597867093) (lf 7822122127965194256400)) (node (node (lf 31339370061863) (lf 1135039055815114828) (lf 31339370061863) (lf 31339370061863)) (lf 1098999269653364884) (lf 16846250203) (lf 1134992876326060056)))) (node (node (node (node (lf 873778601320824964) (lf 100059182432280) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1044936279962468488) (lf 1062972121565462608) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 8120885273) (lf 9445872513900345131196)) (node (node (lf 702640716170477700) (lf 1080949679992504348) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93694038668630720082395158) (lf 7674647256766074994708) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15638241477) (lf 3506479)) (node (node (lf 85771907383428) (lf 9150548923247225389096) (lf 85771907383428) (lf 85771907383428)) (node (lf 17181409464) (lf 936856486578618418) (lf 17181409464) (lf 17181409464)) (lf 7584210991) (lf 79168327147536)) (node (node (lf 1319067) (lf 7896161326730020814902) (lf 1319067) (lf 1319067)) (lf 5436465225) (lf 8121147447) (lf 79169937899536))) (node (node (node (lf 4765048839) (lf 1116992771199516696) (lf 4765048839) (lf 4765048839)) (node (lf 15906349227) (lf 990866690986606600) (lf 15906349227) (lf 15906349227)) (lf 138003407855819) (lf 1958111)) (node (node (lf 26939175854089) (lf 981870486714155036) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772813353) (lf 8117513229723985657876) (lf 31339772813353) (lf 31339772813353)) (lf 16040911047) (lf 3391803)) (node (node (lf 1677893641) (lf 9150422825756193669166) (lf 1677893641) (lf 1677893641)) (node (lf 127008023109831) (lf 1044942878306795580) (lf 127008023109831) (lf 127008023109831)) (lf 62129454063665) (lf 4832387124)) (node (node (lf 270353) (lf 113254932774984) (lf 270353) (lf 270353)) (lf 131955422773392) (lf 8121131065) (lf 963849490866438160))) (node (node (node (lf 79790579942186610048679940) (lf 117653516156952) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941189333009) (lf 1044942874817134600) (lf 26941189333009) (lf 26941189333009)) (lf 8389369885) (lf 3293443)) (node (node (lf 114909770817673) (lf 783718699239850024) (lf 114909770817673) (lf 114909770817673)) (node (lf 33539064487979) (lf 936856486041747498) (lf 33539064487979) (lf 33539064487979)) (lf 136904835899561) (lf 3490145)) (node (node (lf 8043618171440365453450) (lf 9298122879135705120814) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663051) (lf 1062960575888064586) (lf 1663051) (lf 1663051)) (lf 7852679219) (lf 954842291477086224)) (node (node (lf 127005338443943) (lf 1135043453861691464) (lf 127005338443943) (lf 127005338443943)) (lf 64327672045651) (lf 2056315) (lf 9298239956233342550032))) (node (node (node (lf 11476885643) (lf 1135024762163740696) (lf 11476885643) (lf 11476885643)) (node (lf 102266796662930) (lf 7674674273965792755724) (lf 102266796662930) (lf 102266796662930)) (lf 106994141370981130044981282) (lf 3490077)) (node (node (lf 12013756563) (lf 92364077596712) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 111063828348976) (lf 68723570860061) (lf 68723570860061)) (lf 16846250155) (lf 3309941)) (node (node (lf 103914654638229) (lf 116553870311476) (lf 103914654638229) (lf 103914654638229)) (node (lf 59928820162573) (lf 8707854109065387671632) (lf 59928820162573) (lf 59928820162573)) (lf 112434528969722038816768052) (lf 9297861653864642740240)) (node (node (lf 57728185999399) (lf 9150548947436481200212) (lf 57728185999399) (lf 57728185999399)) (lf 1761367) (lf 2072701) (lf 837761893560287256))))) (node (node (node (node (node (lf 286727) (lf 1080956277062172696) (lf 286727) (lf 286727)) (node (lf 57728185999369) (lf 122608700981260) (lf 57728185999369) (lf 57728185999369)) (lf 1108007568553853078) (lf 114852675792889672121417788)) (node (node (lf 42333143965709) (lf 756690502795198492) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834773) (lf 990899679557025804) (lf 33538661834773) (lf 33538661834773)) (lf 1925351) (lf 3522847)) (node (node (lf 29138736029715) (lf 1116985074618269736) (lf 29138736029715) (lf 29138736029715)) (node (lf 16980091067) (lf 129755526299696) (lf 16980091067) (lf 16980091067)) (lf 13429734148749317144652) (lf 3219847)) (node (node (lf 6936696433977169445004) (lf 1135023662652096564) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 131405666967755) (lf 139104933028069) (lf 756683907336044560))) (node (node (node (lf 10000343173) (lf 116553870114840) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 882786899952041992) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 5704851481) (lf 1056887)) (node (node (lf 9731956875) (lf 837755297430192156) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 909834886801080340) (lf 101717107957911) (lf 101717107957911)) (lf 16443547845) (lf 3162419)) (node (node (lf 3691192343) (lf 95662343880750) (lf 3691192343) (lf 3691192343)) (node (lf 614467) (lf 9002947954557074407474) (lf 614467) (lf 614467)) (lf 16175194319) (lf 4832387096)) (node (node (lf 1269903) (lf 1080966172667084858) (lf 1269903) (lf 1269903)) (lf 7583965261) (lf 16712130791) (lf 7822239221555506102288))) (node (node (node (lf 11208351879) (lf 963872580610506776) (lf 11208351879) (lf 11208351879)) (node (lf 15906349197) (lf 882806691161636872) (lf 15906349197) (lf 15906349197)) (lf 9224371956382669815962) (lf 8658034801)) (node (node (lf 44533509398537) (lf 7896161312436369653788) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524279136281) (lf 6789203551122010554406) (lf 66524279136281) (lf 66524279136281)) (lf 9076870068535266164902) (lf 3178813)) (node (node (lf 6107144219) (lf 1116988373153153070) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 8707800054874742849596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192074449) (lf 136347495530563)) (node (node (lf 352291) (lf 136347495530568) (lf 352291) (lf 352291)) (lf 133605361361107) (lf 136905775456441) (lf 954842291477512208))) (node (node (node (lf 756683911430455428) (lf 954876376337989656) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1369155862660497448) (lf 8707800026287440527368) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 138553297944788) (lf 3293453)) (node (node (lf 1543675923) (lf 954855485616848936) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 990889780730806320) (lf 103916399648923) (lf 103916399648923)) (lf 1117020816129425576) (lf 3342691)) (node (node (lf 51131384569869) (lf 963870381587218484) (lf 51131384569869) (lf 51131384569869)) (node (lf 1053955576127045770) (lf 1098992671441977424) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16443662515) (lf 1134986279256260624)) (node (node (lf 127005875298439) (lf 1080980466318344268) (lf 127005875298439) (lf 127005875298439)) (lf 134705007206611) (lf 8255135803) (lf 85767007469592)))) (node (node (node (node (lf 1138821) (lf 819750793317302296) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 122609104093258) (lf 101716168335497) (lf 101716168335497)) (lf 8120885333) (lf 139105067245757)) (node (node (lf 9887797112474236461060) (lf 783712100559470620) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 64325524332597) (lf 8117504218126684389388) (lf 64325524332597) (lf 64325524332597)) (lf 1925315) (lf 3162411)) (node (node (lf 46732801155093) (lf 963862685006004264) (lf 46732801155093) (lf 46732801155093)) (node (lf 2072765) (lf 1098992666072973360) (lf 2072765) (lf 2072765)) (lf 139104396091621) (lf 3441021)) (node (node (lf 8117414155484147122316) (lf 100060658991158) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8191291231262545068174) (lf 1135043461982863588) (lf 9297915697060171284496))) (node (node (node (lf 1155205) (lf 138546787024920) (lf 1155205) (lf 1155205)) (node (lf 12550758539) (lf 882796795556839432) (lf 12550758539) (lf 12550758539)) (lf 991257) (lf 2105595)) (node (node (lf 11745222795) (lf 927827290380369948) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 1044942875622440980) (lf 135801968418983) (lf 135801968418983)) (lf 7047274535) (lf 3424565)) (node (node (lf 12282159251) (lf 1080959575597154350) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 1062957276547874872) (lf 1728707) (lf 1728707)) (lf 16040911055) (lf 116553869975576)) (node (node (lf 999887088542466190) (lf 1116994970222952506) (lf 999887088542466190) (lf 999887088542466190)) (lf 5436416017) (lf 16577880247) (lf 7822257235954015617040))) (node (node (node (lf 13356032135) (lf 116553870278680) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 7674692286165279014920) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 8389369947) (lf 17249050865)) (node (node (lf 82209907429036952849055752) (lf 9298113862040845713436) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 66524279021593) (lf 909834888009039910) (lf 66524279021593) (lf 66524279021593)) (lf 62129453998121) (lf 3359055)) (node (node (lf 12550643867) (lf 1116988373153185838) (lf 12550643867) (lf 12550643867)) (node (lf 7047028807) (lf 9003056046445689634876) (lf 7047028807) (lf 7047028807)) (lf 141303419314385) (lf 783705503086870544)) (node (node (lf 15302197380) (lf 981901273039798344) (lf 15302197380) (lf 15302197380)) (lf 8929188018558074372242) (lf 141303956185273) (lf 9150512881256066826256))) (node (node (node (lf 92368641532038) (lf 963886874261880856) (lf 92368641532038) (lf 92368641532038)) (node (lf 32439284441139) (lf 7674512144379207122956) (lf 32439284441139) (lf 32439284441139)) (lf 138553297895580) (lf 3522833)) (node (node (lf 5570453523) (lf 819747496258879528) (lf 5570453523) (lf 5570453523)) (node (lf 1126003273486450858) (lf 107764756480048) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 7181262891) (lf 3178861)) (node (node (lf 85837127663781805736280076) (lf 954865381221548084) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59928820162635) (lf 1098993770953605202) (lf 59928820162635) (lf 59928820162635)) (lf 16846315699) (lf 6862891436130552741904)) (node (node (lf 1035927981128999046) (lf 1080983764853276748) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 134705007206549) (lf 16980598971) (lf 981870486713761816)))) (node (node (node (node (lf 1204363) (lf 1080959575597105176) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 129757338959980) (lf 15637881001) (lf 15637881001)) (lf 712729) (lf 139104664527037)) (node (node (lf 9731940485) (lf 9150368772665060474908) (lf 9731940485) (lf 9731940485)) (node (lf 93091568025198314593337364) (lf 107762072027156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7852630117) (lf 3326251)) (node (node (lf 83418980840616371454885892) (lf 1134999473396219944) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516143) (lf 7674692309255023198258) (lf 516143) (lf 516143)) (lf 1135039063399416036) (lf 3383707)) (node (node (lf 221199) (lf 1135007169977581622) (lf 221199) (lf 221199)) (lf 1712209) (lf 1135043461982748884) (lf 9150368766067990708240))) (node (node (node (lf 1613957) (lf 954863182198259736) (lf 1613957) (lf 1613957)) (node (lf 1400973) (lf 107761266720776) (lf 1400973) (lf 1400973)) (lf 121510733439131) (lf 2056439)) (node (node (lf 7600842263877932630150) (lf 1116978477548503068) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1107986675685179542) (lf 8560226080294565445652) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16577798375) (lf 3506487)) (node (node (lf 14429905047) (lf 837765193034842158) (lf 14429905047) (lf 14429905047)) (node (lf 1026937276495052932) (lf 909834889485434940) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129722695761) (lf 136352529055768)) (node (node (lf 270365) (lf 9150548933142830039098) (lf 270365) (lf 270365)) (lf 14027440272) (lf 2039929) (lf 79169938063376))) (node (node (node (lf 40133852274697) (lf 138546787188760) (lf 40133852274697) (lf 40133852274697)) (node (lf 130853629149350) (lf 936856483760046088) (lf 130853629149350) (lf 130853629149350)) (lf 6241820701) (lf 2105585)) (node (node (lf 88520417976457) (lf 9298275991627431346204) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711622825) (lf 8117504232420335550502) (lf 16711622825) (lf 16711622825)) (lf 132506789404841) (lf 3408225)) (node (node (lf 12550627467) (lf 9150539919346505515054) (lf 12550627467) (lf 12550627467)) (node (lf 5436416009) (lf 936859786321461322) (lf 5436416009) (lf 5436416009)) (lf 1153054011731804368) (lf 79169669234704)) (node (node (lf 88859811084653856798556166) (lf 1117010363385823304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6241820755) (lf 1121531563521933496) (lf 9150548910053085855760))) (node (node (node (lf 5033517067) (lf 1135023662652096536) (lf 5033517067) (lf 5033517067)) (node (lf 133603213631667) (lf 846753699786522636) (lf 133603213631667) (lf 133603213631667)) (lf 1056861) (lf 3375389)) (node (node (lf 14161191059) (lf 837761894768394280) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 1062952873400696880) (lf 1548349) (lf 1548349)) (lf 16040943819) (lf 3506545)) (node (node (lf 121506572230805) (lf 131948912115764) (lf 121506572230805) (lf 121506572230805)) (node (lf 59928551710733) (lf 1062977068562481256) (lf 59928551710733) (lf 59928551710733)) (lf 68727597867061) (lf 7895909104260166680592)) (node (node (lf 26940786663433) (lf 1135043453861691468) (lf 26940786663433) (lf 26940786663433)) (lf 1098995421161226388) (lf 16846250171) (lf 783718697226534936)))) (node (node (node (node (lf 1089541) (lf 102258474123288) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 630578717843881992) (lf 1400875) (lf 1400875)) (lf 696393) (lf 9445872513900345000124)) (node (node (lf 1140973575) (lf 1134992876326256668) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855654) (lf 882806691966943252) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1908965) (lf 3178801)) (node (node (lf 116558702747794) (lf 9298140890235679752232) (lf 116558702747794) (lf 116558702747794)) (node (lf 140750106329248) (lf 1044942877635706930) (lf 140750106329248) (lf 140750106329248)) (lf 7449927727) (lf 1116999919636250640)) (node (node (lf 1319063) (lf 9150666024534118629430) (lf 1319063) (lf 1319063)) (lf 7583965263) (lf 7986896951) (lf 954842291477315600))) (node (node (node (lf 9597689991) (lf 102259413696536) (lf 9597689991) (lf 9597689991)) (node (lf 15906201741) (lf 1044909887320358920) (lf 15906201741) (lf 15906201741)) (lf 138003407855771) (lf 1153058960071049438)) (node (node (lf 26939175837705) (lf 1080949679992700956) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772813337) (lf 8560280123490093989908) (lf 31339772813337) (lf 31339772813337)) (lf 16040911015) (lf 3440955)) (node (node (lf 3825410057) (lf 95662612480046) (lf 3825410057) (lf 3825410057)) (node (lf 1035945575865442498) (lf 1062957276816310332) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 111225898279995991998988336) (lf 116553870237748)) (node (node (lf 10805813393) (lf 116553870311496) (lf 10805813393) (lf 10805813393)) (lf 16107839632) (lf 8121032761) (lf 1080943082922901520))) (node (node (node (lf 79791760605864921497911300) (lf 119852807847960) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695688745) (lf 1062957273326649352) (lf 62125695688745) (lf 62125695688745)) (lf 68725718556749) (lf 3326211)) (node (node (lf 720655664502898824) (lf 9150368779262130241576) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 94905178124558541550665770) (lf 1044942877098836010) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 136905372803241) (lf 3514795)) (node (node (lf 1286173) (lf 9150666020136072118318) (lf 1286173) (lf 1286173)) (node (lf 50033081294923) (lf 1098989372907094090) (lf 50033081294923) (lf 50033081294923)) (lf 7718199347) (lf 963849490866044944)) (node (node (lf 100616656707719) (lf 954876376337989708) (lf 100616656707719) (lf 100616656707719)) (lf 64327135158293) (lf 8389615731) (lf 9298275985030361579536))) (node (node (node (lf 13624369291) (lf 1117012562409111576) (lf 13624369291) (lf 13624369291)) (node (lf 133053390700723) (lf 8117396131735627300876) (lf 133053390700723) (lf 133053390700723)) (lf 1892581) (lf 3522845)) (node (node (lf 14161240211) (lf 927833887450136616) (lf 14161240211) (lf 14161240211)) (node (lf 68723570810909) (lf 114362363281456) (lf 68723570810909) (lf 68723570810909)) (lf 15772246187) (lf 3252619)) (node (node (lf 121506840682637) (lf 131948912148532) (lf 121506840682637) (lf 121506840682637)) (node (lf 59929625468941) (lf 9003002014245277368400) (lf 59929625468941) (lf 59929625468941)) (lf 112434676543674628493180980) (lf 6420223621556246741008)) (node (node (lf 57727112241161) (lf 9298140914424935563348) (lf 57727112241161) (lf 57727112241161)) (lf 135804116164807) (lf 68727732019293) (lf 92363808899096))))) (node (node (node (node (node (lf 155659) (lf 1116985074618007576) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 1004413776973873164) (lf 12416524455) (lf 12416524455)) (lf 9076798001593970114710) (lf 114852675792886373586534460)) (node (node (lf 9887580933094851559428) (lf 756690504137375772) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325524299827) (lf 1044942875085570060) (lf 64325524299827) (lf 64325524299827)) (lf 1990887) (lf 3162407)) (node (node (lf 15944596496389) (lf 1134999473396187176) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685107357) (lf 134153572876336) (lf 12685107357) (lf 12685107357)) (lf 139104396091627) (lf 3375485)) (node (node (lf 8117288054694580748428) (lf 837769591081353270) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 131405666967751) (lf 139104933028053) (lf 7600815242275805528080))) (node (node (node (lf 1122437) (lf 117653515960344) (lf 1122437) (lf 1122437)) (node (lf 12550791339) (lf 7674512142180183867400) (lf 12550791339) (lf 12550791339)) (lf 8120868889) (lf 1007735)) (node (node (lf 9731956871) (lf 837755297698627612) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 936856484565352468) (lf 135802102669491) (lf 135802102669491)) (lf 2007269) (lf 3227955)) (node (node (lf 3691175955) (lf 95662612316206) (lf 3691175955) (lf 3691175955)) (node (lf 1614019) (lf 909834889216999480) (lf 1614019) (lf 1614019)) (lf 16175194287) (lf 13086818328)) (node (node (lf 1826971) (lf 1116994970222919738) (lf 1826971) (lf 1826971)) (lf 5436448785) (lf 16712130775) (lf 9150404794865009737744))) (node (node (node (lf 13355835527) (lf 981886979388424216) (lf 13355835527) (lf 13355835527)) (node (lf 129754989936780) (lf 7674674271766769500168) (lf 129754989936780) (lf 129754989936780)) (lf 1810525) (lf 1056889)) (node (node (lf 82209907356971112272592904) (lf 8043735265026314502172) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339638497305) (lf 882806693174902822) (lf 31339638497305) (lf 31339638497305)) (lf 1908841) (lf 3350935)) (node (node (lf 6107389979) (lf 1135002771931070510) (lf 6107389979) (lf 6107389979)) (node (lf 5436416071) (lf 9002947960054632546364) (lf 5436416071) (lf 5436416071)) (lf 141303419347177) (lf 1117010368419266646)) (node (node (lf 417827) (lf 138546787221576) (lf 417827) (lf 417827)) (lf 120410819158163) (lf 141303956283625) (lf 1080943082922934288))) (node (node (node (lf 79174032212100) (lf 981897974504865816) (lf 79174032212100) (lf 79174032212100)) (node (lf 11216124826914795094032) (lf 9002947931467330224136) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 121510666338460) (lf 3375377)) (node (node (lf 1812111379) (lf 1080956277062271016) (lf 1812111379) (lf 1812111379)) (node (lf 138001394393267) (lf 107764488011824) (lf 138001394393267) (lf 138001394393267)) (lf 1117024664621465768) (lf 3178857)) (node (node (lf 85835946946058649289785356) (lf 1080963973643681844) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1053962173196812426) (lf 990907379896516690) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577880275) (lf 6198808649475800924176)) (node (node (lf 819750800968704134) (lf 1117009263874179148) (lf 819750800968704134) (lf 819750800968704134)) (lf 121510330785941) (lf 16980599027) (lf 927827290380009496)))) (node (node (node (node (lf 1204357) (lf 95662343831576) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 122609506746448) (lf 128105521160359) (lf 128105521160359)) (lf 5839167513) (lf 139105067180253)) (node (node (lf 86321394720907) (lf 783712101901647900) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864341) (lf 747678905225494548) (lf 64325255864341) (lf 64325255864341)) (lf 1990851) (lf 3195179)) (node (node (lf 29139004465157) (lf 981877083783921704) (lf 29139004465157) (lf 29139004465157)) (node (lf 16980091037) (lf 1098999263142838320) (lf 16980091037) (lf 16980091037)) (lf 16175177957) (lf 3506557)) (node (node (lf 8117414157133615890572) (lf 954863182198407222) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8781650092566125297806) (lf 1135043461982863572) (lf 783705503489703952))) (node (node (node (lf 13221601413) (lf 837769590141796376) (lf 13221601413) (lf 13221601413)) (node (lf 15772115115) (lf 882798994580127752) (lf 15772115115) (lf 15772115115)) (lf 8120770585) (lf 2105591)) (node (node (lf 11745222791) (lf 954848888547246108) (lf 11745222791) (lf 11745222791)) (node (lf 828762948696850582) (lf 1062957274131955732) (lf 828762948696850582) (lf 828762948696850582)) (lf 7986798631) (lf 3359031)) (node (node (lf 14429642899) (lf 819750794793762862) (lf 14429642899) (lf 14429642899)) (node (lf 125358554259650) (lf 7674737348549831868472) (lf 125358554259650) (lf 125358554259650)) (lf 16040911023) (lf 116553870237720)) (node (node (lf 1318945) (lf 1135009369000869946) (lf 1318945) (lf 1318945)) (lf 7583965201) (lf 16577781975) (lf 7896044212248988041232))) (node (node (node (lf 7305658333200028598407) (lf 117653516124184) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122137102) (lf 8117414143935113560072) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6241869853) (lf 2105597)) (node (node (lf 79724190736521) (lf 9150548916650155622428) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 936856485773312038) (lf 12416639145) (lf 12416639145)) (lf 66527500509225) (lf 3457359)) (node (node (lf 14698127515) (lf 1135002771931103278) (lf 14698127515) (lf 14698127515)) (node (lf 4899528713) (lf 909835989533933638) (lf 4899528713) (lf 4899528713)) (lf 1153054011731837160) (lf 79168327057424)) (node (node (lf 1368103) (lf 1080980466318344264) (lf 1368103) (lf 1368103)) (lf 8929206032956583854226) (lf 1153058410315284712) (lf 7896161305839299887120))) (node (node (node (lf 92368641532036) (lf 981901273039798296) (lf 92368641532036) (lf 92368641532036)) (node (lf 92487031301390908245950482) (lf 8117234002149041668108) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1827035) (lf 3178773)) (node (node (lf 10134659219) (lf 7822239234749645635624) (lf 10134659219) (lf 10134659219)) (node (lf 1126003273486450842) (lf 936852081955274800) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16040960235) (lf 3375473)) (node (node (lf 85837127663781805736230924) (lf 5100863540) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 44535388921869) (lf 1044956072983199836) (lf 44535388921869) (lf 44535388921869)) (lf 16309182643) (lf 702640711539064848)) (node (node (lf 1035927981531652230) (lf 1135026961187029068) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1098999269653364932) (lf 16846315739) (lf 1080949679992307736)))) (node (node (node (node (lf 1597579) (lf 1116988373152940056) (lf 1597579) (lf 1597579)) (node (lf 15637749897) (lf 1004417079669555274) (lf 15637749897) (lf 15637749897)) (lf 8120885321) (lf 139104664395965)) (node (node (lf 10537279629) (lf 85766739230748) (lf 10537279629) (lf 10537279629)) (node (lf 1499191) (lf 990873288056373268) (lf 1499191) (lf 1499191)) (lf 15906709733) (lf 3359023)) (node (node (lf 117108525670547) (lf 7896161319033439420456) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685090977) (lf 8560136024794692288562) (lf 12685090977) (lf 12685090977)) (lf 1957999) (lf 3473791)) (node (node (lf 188431) (lf 1080963973643862070) (lf 188431) (lf 188431)) (lf 5436465229) (lf 2023543) (lf 819734300642934800))) (node (node (node (lf 2617319431) (lf 963870381587218456) (lf 2617319431) (lf 2617319431)) (node (lf 1941675) (lf 891787497708060680) (lf 1941675) (lf 1941675)) (lf 138003542139083) (lf 2056431)) (node (node (lf 1187857) (lf 1134992876326420508) (lf 1187857) (lf 1187857)) (node (lf 1107986125593821334) (lf 8707800032884510294036) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15638257863) (lf 3522871)) (node (node (lf 963870385950048390) (lf 837765193303277614) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630279) (lf 936856487249707068) (lf 1630279) (lf 1630279)) (lf 62129722695729) (lf 1116999920441557020)) (node (node (lf 2214797329) (lf 9150566947541339553850) (lf 2214797329) (lf 2214797329)) (lf 131955422773392) (lf 8121131113) (lf 927820693310603280))) (node (node (node (lf 40134926016521) (lf 113254932774936) (lf 40134926016521) (lf 40134926016521)) (node (lf 130853629149326) (lf 945863683014803464) (lf 130853629149326) (lf 130853629149326)) (lf 8389369933) (lf 3162371)) (node (node (lf 114908697043081) (lf 783718697629237288) (lf 114908697043081) (lf 114908697043081)) (node (lf 136351858475176) (lf 6789203553321033809962) (lf 136351858475176) (lf 136351858475176)) (lf 136905372803301) (lf 3440993)) (node (node (lf 14698111115) (lf 9298113871936450363438) (lf 14698111115) (lf 14698111115)) (node (lf 57729796874249) (lf 990902981850005578) (lf 57729796874249) (lf 57729796874249)) (lf 1153054011597586640) (lf 79169937670160)) (node (node (lf 88859811120682653817520134) (lf 1117024657037197384) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7852433491) (lf 1153058410315186360) (lf 9150566924451595370512))) (node (node (node (lf 10403029131) (lf 1080981565829988376) (lf 10403029131) (lf 10403029131)) (node (lf 133602945163411) (lf 107761535156236) (lf 133602945163411) (lf 133602945163411)) (lf 1585337443753263136) (lf 3391773)) (node (node (lf 12013723795) (lf 7822257249148155150376) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504349) (lf 1098981670956531760) (lf 33539064504349) (lf 33539064504349)) (lf 16040943787) (lf 3539313)) (node (node (lf 121506572230797) (lf 136347495497780) (lf 121506572230797) (lf 121506572230797)) (node (lf 59929625501773) (lf 1099005865581510760) (lf 59929625501773) (lf 59929625501773)) (lf 66528305913909) (lf 8855139796094808195088)) (node (node (lf 57727649128487) (lf 9298276019115222040654) (lf 57727649128487) (lf 57727649128487)) (lf 9003002017000365523092) (lf 16846119099) (lf 92362466721816)))) (node (node (node (node (lf 872488965) (lf 4832264216) (lf 872488965) (lf 872488965)) (node (lf 32438747488267) (lf 6936606350433440595976) (lf 32438747488267) (lf 32438747488267)) (lf 991317) (lf 9445872513899808129212)) (node (node (lf 3154255887) (lf 819740898920677404) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 882808890990231572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16443613413) (lf 3211569)) (node (node (lf 116558232961156) (lf 9150666016837537234984) (lf 116558232961156) (lf 116558232961156)) (node (lf 17181409440) (lf 1062957276145221682) (lf 17181409440) (lf 17181409440)) (lf 7449731119) (lf 3489947672)) (node (node (lf 1319055) (lf 9298276005921082507318) (lf 1319055) (lf 1319055)) (lf 5436465169) (lf 7986798647) (lf 1080943082922737680))) (node (node (node (lf 10134560903) (lf 102259682131992) (lf 10134560903) (lf 10134560903)) (node (lf 1548429) (lf 1062924286098276360) (lf 1548429) (lf 1548429)) (lf 8191345281055680184474) (lf 8658067577)) (node (node (lf 44531361882121) (lf 1116978477548535836) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136309) (lf 8707908119275567382548) (lf 66524279136309) (lf 66524279136309)) (lf 16577781959) (lf 3473723)) (node (node (lf 84626873552489231146975240) (lf 954858784151896110) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 963883583311200390) (lf 1098986073835339836) (lf 963883583311200390) (lf 963883583311200390)) (lf 111225898279995991730552880) (lf 117660831105096)) (node (node (lf 1319069) (lf 117653516157000) (lf 1319069) (lf 1319069)) (lf 120410953392339) (lf 113643749955258445950943288) (lf 1116971880478736400))) (node (node (node (lf 79791760605869319544422404) (lf 131948912148504) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 62125695688721) (lf 1098986070345678856) (lf 62125695688721) (lf 62125695688721)) (lf 68725718491165) (lf 3178761)) (node (node (lf 936836693155233932) (lf 837761893560385576) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 94905178124558541550665754) (lf 1062957275608350762) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1117024664621465828) (lf 3539297)) (node (node (lf 33537050976269) (lf 9298276001523035996206) (lf 33537050976269) (lf 33537050976269)) (node (lf 129207314800843) (lf 990906280384888912) (lf 129207314800843) (lf 129207314800843)) (lf 16577896691) (lf 981863889643962384)) (node (node (lf 127005875314855) (lf 1080977167783411788) (lf 127005875314855) (lf 127005875314855)) (lf 7852499029) (lf 8389615723) (lf 756690501989793816))) (node (node (node (lf 13624500363) (lf 1135026961187029016) (lf 13624500363) (lf 13624500363)) (node (lf 133053122240658) (lf 7674692288364302270476) (lf 133053122240658) (lf 133053122240658)) (lf 1925349) (lf 3359007)) (node (node (lf 14161436819) (lf 954855485617012776) (lf 14161436819) (lf 14161436819)) (node (lf 1423205656064114740) (lf 115461874925616) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 9224444023324234301610) (lf 3424633)) (node (node (lf 103914386137229) (lf 138546787221556) (lf 103914386137229) (lf 103914386137229)) (node (lf 12322920481182758551566) (lf 9003056057440805912656) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 139104933028083) (lf 756683905725431824)) (node (node (lf 31339370061833) (lf 9298276022413756923988) (lf 31339370061833) (lf 31339370061833)) (lf 1108007568553951430) (lf 68727329366077) (lf 92364077334552))))))
set_option maxRecDepth 524288 in
private def p19353 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x71434a4113838e044a0b4c1b502d11b466238c2e8d9300845fa46c797a22d7a2f4c37518110cce2f48332849f0c5412744ed89da2fca19cc6550aa50cae1958bd8844b07141124223838a088a150c3230671075618982a08387070c0ea41d38386074a14ec31305390a6e189829a85bb0c4416e4251862a0942138c1c704e11a0636486808d871b2436146b78d921ada336c6c90cd9066636e81988cf71b7433d466b8dba19aa004c6c700111a8e36386a28cb71b4432d46658da21992378c6f30de11b3e37986ce8d331bcc34c46ad8e021ab2372c70b0e111aee38586ba8d0b1c54342465d8e2a1972366c7150d991ae638a86b88d5f1c5435746a18dfa1a8234fc7050d3d11ee381847a8caf1c0c32b462b8e2e18aa370c7190c551a16389862a88f71b8423d46838dca11ea0ccc68303311a0634281988cff1a040cc465d8cfe0662004c65d0011196e32d80088caf195c0044677836a11dc36a870b0cee050c0b587090bc6180c36987150d720a2416fc31105bd0b8618882e0823b11bc08e4bfd83762ff25f4c4ed18092f761958be8828f0c440a3432786562f72019c32700652ece1938bb2872711cc1c94331864e0cc219ac32706690cbe193832e86d30cac1b4436386560d8a1b0c32b06c10e36239838c871711cc1c5439188e60e421e8c32d07a10d0e1948342880f11c4203440588e21012201c47108050d16194834486830ca41a0433d86520cf219fc329067d0d96195836486cf0cac1b343cf865a0f3a1ffc47107fd10062388400888b11bc222444188de110221fc46f087d110e237844298930ca46244c01894e2fc25dbc1bf18012e962388bb68cdf00bc5d2411581d209bc337811498a3038402281ea8ce71c043394c4f89321384626c4870b191ace38086b29897149c2a746fb83ce07a4005847d039919c633886fa989301342618344815b02bc056801a988f0f5c1f18aa8988b02a40914c43828605aa620c1b50dbe05ac33ec6c90cf930fe25c84e4987b148c290849098771b5c37fc7010dfd30e604b818c986f12e42704c35892213845f08332985f2ac41ec8b6c82970104617801b037a02940a581ac98671934288861a986321840428762985f009c02080648d2b13ac038847b04461b943638694985b30a4615c04103d930a626084bd0c7909be0e3826e984f17b417743338c9a0cca612c64f06390f3619683cc98471ba4330c6d10cc1308625c81e8849f027c1274c1f8bda0bc260ec63f0aea180a60bc1bf0631198e3318c169837095460cc52f0a56124260bc1c500e2089260aca8515120dc45404c1386f20dbc5ab46638d1a198a608c0310235303e31a862d0bad27b64f6844d13e53036320860298172b0c0fe8b0298130dcc5b84c078ac215941764c05838a01d41124c038b1e158c1f84b93895200d40e646e3894e1632338c6d10ce11a5e2618b928d23125c25c8be08cd3193c30f41d7875e06ec324851b062a027c16c86d30db21c54379867f0d2e1c4c33486f1049a093c06480cb0a7a14fc10e84ad006e01c400f84eb0926089434986910da21bf432d86e30d16002423d81d7024e16740cc862b0282176c178424d8a360c5412f809f049930061878bff8c9e0c7a5fec649075e11da5fdc1c1063d188e04b80930c46011400d41138ab60f8c074811304de19be352866e97f32f84325863c97ef17142e6863c97eb04ec1f1811297e701d411146a58e061a925f8c03103990a7e189829e97df007c5414bed8652011c059834497d7006c5ca827705652fa603c836297cf1c5434b416988ee05a45f2c6d517c71c2c33b4be18bd2179c2484bdf838202a40704bdd80f20d925edc65305a20c825eacb6317aa2d525ecc4f906c217bc2484bd78932172c27040e38382038a5eac37515052f4e28d825d0a7d0e3e23980b3071d2f465b1837d15051b6e36e86da979f07040704bcd8ca6179c2bf85e5861a186a0a3c5e5028e0b7a5e5c5f50667148431e403380660cca5e4c1cd006a00c41fc4bc78ade03fc13f4bc58152063e0e080dc831b06340cd818e9787149c2a945d98056046a2eac5d90c5e17525e0c5ff0af92efe2d9813505652ef600b800d06652eee2a385410c792ee62b685f705012ede2d9813508052ed62e085c70c792ece0178332976314942a94baf833e067412c86390569048e2938258823b17ac220406f8246003c08e406d80de002c0364bab86562eaa5d6c4b9041e0aa402481ec8aaf2ea408d45518aa218c42ab4bab89fa01fc1b24ba981e203bc0d6468797521a1a1c7c531071d2e1e23985310725188e0b88179012606b40778b868c4318843168622970f026c00d817102f22e1a365c473071d196632c86ca97531c0c373468d8e061a325d3c32709520cca344c7050d112e96193849b06652e8e193833297431a24382868e973f1c0c34346a78d4e2e7637e8690819b03345cdc6d917331bcc3344b97825e04cc00d4b95826204b400d4b93809a07b25c8c1bf063d165635c87150e0d163e2ca84810b1d2d2e079856504fd2cb60ce81a3031527ae430841513d52c9e593837516592bd6243827503dd2bce316814d05dd14d657a85390a6a2bca57acaf50a762d2a5c6cb8d074a0eac5c7c3af0f692e365c687c7075a270a5c6c3a317170e9c3de4b89808a2e1e02481ac970b18cc31681590881) (ReplayFast.packedGroup 6 0x3546209842d104d353e2508bb2819b06ec0664d4d848628120e3c24b038d342e1258d0a9a97005408d4d4981e6046a6a3c3b3141d12a6254832e9a8b12b401b81fd0385350e020806a9a83159469fc0f3050134f61098c049a7712946764d39882a272a27ec07f09fa0da269bc565050134d631981a1063d06260c3823f031114fe29f8476835706ac0d084a119da2ecc06e46f58c920ebc5fe853f8dea14fa699c24b038534c62518bf09a5f03cc6084d2d89463012695c46f08e634a62798360918f233422688c69a4f17dc0ac82f0988f01346234d258ca2175a691c2030d9134862168cfe9a3f00ec0e14d1d897234525e0c5490a2a121427884ef17ee2f0268dc4b70681346627983649a2f13f41b3446588ca053c2364d15854607b2689c2a304fd344628189ce999316cc6644d0f845a05541754d0b8386099c350868a800f001c1384c23801e005404d4bc1892e342a2acc3dd0ab22f02132c24b04c9017602e8c2309a1343625584d09a17152426f4d09890a14522dcc5b90a39341e245858c9a0b002c009811e811301c40444d0389fa01fc11846c98a6e13421fdc4a90d9103f61fd80fd10b527ae1038bf087f70fec20989ea9a0312141b246c9806a2e8a338c6710d9133fe3ea84150ec5017e09d805e99fb130c02681ee99f7004404d4cf989e6145267bc49b19d933d62b2827c99e70fb40c0806e99e316ec28e4cef81ea047a676c029174515ee2ad857a99d7009c674c4a70399339e02081e69953146c65446fd87621bf2188c3110bc61a12672c89712f20bec4b443c9890e0d041e484068adb194426e854e8ad315b42b44ce38bc61812670c5830b16306266fc25704b208ac0ed84908a3f028c28f4cdd8c5e18e42a746b7889a178432181b518d20bf435b4cdb82b217dc2204cd9814a029c00d4cd78286178c16f4cd58612307a669c643089a11da668c30b063d333e0e08cc785aa331a666c45b02d9332e35986bc8e0b220c38888488c0f1c143034cc78ca60c82388c2fb0e2132f65cb8404883b32f4439841d10a53316663842b1989332609a8406998f331c4ea842d109d331e209841510a53316214841110f12d5e60a85e916ad03f621689ea81f303f407c81ac9987115c22c844b11a533061df83fe8fe71fcc22b845b0fc91fce43184590fe532fe215842113a132f6214841f109932ee22b845908a2233265cc3a7072e1f3265bc14d05e1328e3ee839f13ed2e6e29880b3072104ae0958ca28f6f0e5c1d383a30f6d2e165c287d9074a1f225c2c3a7075e27c2274c5650b21139e273847d09d119fe04281b3074e19fa35ac0a103660e7c33fcc6901932e6c06446798d6a0a7a0f0c0af03c2096233ac62d1709059e1df84028173050c18881b30cea059c05c80bd0cfe19cc09f46758cf219d4339865d017604fa65ac49f0b1932962988ca4996708dc38a4cb182d632be0c9813e995b04240d8816a995706d41d28c689953097c29e4c9f993e05aa653c45b08ae22fa033c02500cd1b3e36786d8828f09b40a34c7184be31c22d0c12b0b411b8609a84048d6f1c1430145a186221684136829f0d6e1b824a8c0a1013e2542384c6430e11329605982589947168414f4ca18026046a630c2cf064218bc3188c60993f19ec36047118286178c388816c8cef116c33b4c6183b209640d482b4970b05646308b84993b0efc5d24c658602319264dc2270e2b02cc38a4c998bea08bc1784c97804a00f400d4c95834a0382198c0290661324e079811e992305641774c8f88fe122c2c84c89845a3222646c14d043a0bc21f4c3e90239322e10b855098cf19342888bc298cb319c113831f0336067c6324c8984e6006a643c49d09c9321632a8bfa85c3050c17d82e097ff07045ff418b829e062a641c62f0c6a187a640c0b3076931fe1058c0098fb16ac31e435d86ba147e28f837e98f717c417785698ad218f263cc1bf18ef195418f4c7589f608c2639c5f505e131c628d86d30db22f9c378824d0a7a087428082468def027c28d86f698df089c62c81a5183d31b60d98c690a0b0bec2824c6b978e1112634c45b0c8611da633c2270c5a18c417881a518b12f4e36c86f117321b4c5f38261013e146c5e9824f03fa032a0ebc25f03ad319662c863705e10b862f182e098c71114630cbc705dd317e32a8554805f00bc198466797ce199a62ec09501c525de5ca82b49057143c24846ed812a024400d451d905610ac4bb45058bc6050c188845b0c8606d436986d50d722f8c37282e105be05ac0b686050c061a5403884eb0ab603a404285050dda1a34352847b044609bc2cf851d0d090bce2f8815104f20bca62dc0a918b3089c12b47118c0a19f633e871098af01040f547098e1211da62ac4b903d5314e250832e988f130c1a14bf5836a2fd2617c639080930ae170821d04ad30260548256980b009c0e64bf597fa2f940b64bf381521c5a5ecc16d17ca11da5e8c0270e0101a601e80688e33009c03546f58db61bd238bc52704ad1c5629882568e2712e4615466d819619b429f470b893a30fa384c6050e0b1b9436a470380621c0624e81cc807b00f401f81ac819b0ebc0668bfc8def032429e866d8cda1bda37ec5250721019600880648de7149c12a46c38d861b7a36ec0ff0ade0a0234ac603092a18120a5c2090295188e0158622838f)) (q (ReplayFast.packedGroup 6 0x1f6432487790a3a042404186310c7210843e88e2f061a0c7c0ce8b850f92116467f816902ce05143eb4e2f8ef206e428e87dd170a360a716c631042a38ae11f831a9c5310ac4a24e1d885a3872713ce1b08561efa611cc230bb138963db87c30f69388e18686689c43005c04d494593ae097c4a245e58c6e18c42f24cff9a4233fc209875c9c3b38743b14e1f8852386270ec4290ea9386e440881704be1d8a70cc75510a2097c4074e1787ea0fe41df846a92b310b420a89589c2b0be44524e13833a0ad267dc00b19f538463ee845b0ef138161368c9e964f18c466842e58c7618e415b81ad164e0b92700c26d08b638026f4c49f0a292c9e31d80f7164d0e1e1c38631042602325a2c21304120ad203dc07b1c152806500842d1bd121162098d5110f6211433b87ea968710544678d83140529a625d834494cb2d1429b8b4288c318dc318861b08c216421e3c3c70889298e281870890f321e429d853714c921e6531853914d10f1e22183c708d9109e2558d22870f18c41c38e0501c50e1e3188e05070d109659d83591495108e213841b13951036426884f081a214a205c40b083210bc21289fa8817108c439840b10f1382e27b82309bff359c1d943879c1637fc1c34e0f837a025c06e4e0d8dc23312705c6391b2e37f2704c4bb0679365e0ce8d96809f029c098804e8aef15dc6e688749c0f18dc31885830c3537fe3188dff1c0b08fc5fd4e03997a33125f5c35717d532f61968cbc84ef124413b86ec9bc306746f04e018212327a6ffc639038203740d485250a4637dc6fec405198937c62b28df088c318dc31884610c3d25062148413128137ee12382ef046105be0da816e936f05140a189b69ac7162c6b14df989ea0d924c1c5650dc51e1e4c18787072e1e126fbc0470681246e208891a9beb166c1884c95833632526f9c3f107f2158c2c64df198c20fd26efc19d1bbd37be31b8631060a186c63b85650336309a6f6c59519c5248616289209bd7042c4724de9882621da6f3c3c50889379630a85928cfb19f460e4de385660ac409881ea9bc306a40704ddf8352037a05cc2f7017137761e084029bb7066c18f4dd98dba2e92188c3110bc60bec3838602993f335c17d8143193d10e629684389baf0f046eac40307fe04cc1a0432d865a0ca41ff4c61865a15bc2484baf859e31840ec8bae9ba7008c0354dd193ea15dc4bf4dcf821a222a6e6c5730aea20926e5c67d02d537262bc851c9b8f10ac49e4dc588522182628cc5718a132e665c87c89b8710b43ab4dc182121dba6dfc3b50aa1360e0848d82816b005400980b49b7b04d415b4d8385fa05ba4c1c3a71b05232632385750c0f116c63482fd0c0d226e4c188c91135260e084810b1305232608688c89883310423b4dbb85a217426dcc421119536de19b86e09b6b04cc0f749f9882a27e209bcba9026d2c9e07d81ac94f32c9c53c4db3826a0ad268fc4b11a3d36c607d82e4987715d46348c3b0b7d32c60d9845b18d205bc36b86d5017a19cc5f18cb082df116c6348be502dd3126321867697db31245f6825295930d04057825294931a1c02685311ae128064408415140126764ce8a490e9e0afc3a84a49858a0b2c3cb499d8f4e147415e8762907320e428e8967058a20a241cc99d05960afc41c499d933a0af44404a2b959229240fb8a2a9593080c0fa8ac88847105c211886c9b5f1b7415b4d458ffa04244434cbf85121472343c04d03d513462568d450d0e1342172c2e50501107665f841c8ec310b43b04dad93ae10b44284dab8f7a10a43ec4da9885a147255bc53716c52ad655b8ab49b4f203c2168944957f10b440f4ab78a7614e455f4ab5956e14dc55a4da58c6218e42eb4da384d60a4a6d0c00d002201aa6cfc041007e0ada6cec6610d25366e16b82a9035936665d081c29b2f06a406e408d83820c82045c6310c72173a000c08d0002022a6cac0431a350e1e1c383b29b2702a41294d918336069406e4d8f837a06126c6c385064d362e02183409b132f1c2014d87837a0372137c0e904dd337e60c8cde8def097c37b4beb891e2faa2acc2910ab1348e2498d22999b06d4666467785f219da089c28902250d2e1d6834a819306ec0644d5d889e357265fc42d197d0d76051835c9b0b1954190435782620d5a66bc2fb19ad31a60da8c688dfb02ac37e4d83873e24226c0c07109d6088a6bfc43106cd04865d481208dc316cc3704d7d896612d431e4cd1837e33426bdc4631af50a7e2cd829e8d9f127410d438188ee1b3c1c04d7b877e35da6bcc6490a06181c6554d77829e11021e4c013025e0f226bac4f506d135ce10c806c9ae312ec1a04d6f808e06b23e1c3a3075a0e6c3e14d6d875a0eac1d187c686af077415a434b874e0ebc4e1434986ae0d241a8834a86930d5c52a834914b50d5e528834b06ae2d421a5c34b16c135ae25681c286970d5c1a58b5297a3085c5e84d698ad20a026b3c473015606b2399c7330921359659c837116690a5613682948a530c345ff44398a521242064c25f013e0ebc0648bfc80fb01f421c83669ac718c431b86189ac3192c2e74d5f837e0c72615c141034a30aa6aec1451ab706d40b6426f8ab609ba6acc5650b19355e2538207039916e6109806a87d712941f58334851f0a3c2dc4d55841233aa6a9c415130113b60e2824b09d9) (q (ReplayFast.packedGroup 6 0x1a1c6d748778c5a18d42e7486b8a6a2bba433c8470a9d215e31b862d0aa5211e26b84d317c1210626a84d917c120be3288554903312dc271405d807214dc249820309560d4402e453f8c9206d429f446588ca363c2364329865220622acc4950ab1208e2d58ddc879316ac1e4481d8b6636ca343c4c30d0d052e013814a9037125c5e044bd897a29222efc5df0bd1206625d84908fcf1cdc4f845bd97aa1f9c1bd836d150116ee2dd85bd16211fce06b85508fdb003c009806a8fd710d40ad47e795120dbc5ad47e192060e9447d47d796a20d345b0439b87560e8c1cd89de8f9b128467645dd8082197228fc51f0bb91d7e2a180e28eb302a406e4747897a07a2390c72110e2102443b4721884227e238fc0e31b22365c6ff46cd94622ba40fe8ac08d8712cc24e84e288f711ec4e146ad87b20f845c1467787c60f7c1eb8aba8cbb12f40f54659960e0f8c54a462795fa0d5451a4605892e138a2f4c905082624022efc42912350e5e1cb89c888eb11d44e245dd920a10b43fe451f885210ac40344cd899e13344f8442396060d3457c440d96060d6451a440b88161032207c3a510b11036206842313a2103c4ea447b873a26ea23ac42d1095118621687e2878f2ce41b58b34860f089c0a6830705e10f162f18143070f372c302437f98d21b0c170435d82ce11aa1adc153078d0a8623583f8853f0f142364295893e356205cc6ad052901ee14f819305bd01de36080c10cf6356a00cc1bb054100163188cd10009005e60a8b570bd20df45ad400590fa001403b8511061a091c0e586371c461494291852117560064705807b002e119c7038490803318c4186831f03360c6c16785111bde02e4613801904fd0a86042845917b102e628885230a4218dc18481cb186602e4248407b80ee144431b81cb1866091c230807b0ac6111205cc6310c6e187c70385651922119a051c1250171001643e852508ea028c3a38387000a0e9c1cf8856800b190c0dd85250a6600143f387e1014214943f385170c72104c20f87eb0fd21fcc3f2847707021b4c19b86cd19820d743f640058c8606ec31881f10c6e145c31c845b18d21b5c36986ad0d9a147c2ba82fd0cee1adc32e80a107020dfc1ad800505720afc18d83210602066c0ce8847105e0acc36e8444800b0c8c22d82fd18d21b543728c1d0bbe177431388c90c86104c61d84290956124c68686e70cb211ec00282a08cbb18dc318884110ce0c040ac831b05de0ae46d1451f98d21b5c359845b0c8606ec31886370a2e18e4411871f0e4214140508381103a0cdc180831b063e0ae4167819b033a206c177826b178e04ac2038826870f21f429283870cba1fc440b88691862147a3a3c0a3037621f4292888310321f3404f86470a4a21ac28b86390826107c43d88750fe6218c1c08477066e1b4c66086cd06ba21fa051c87d0a4a0e1c3a4874d0e9e1d8c3b287590aea191c05187470c621d3c31b851718d219dc35b86d30ea61d7c366830102b20dfc18d82ef06b60b3c6354475885a11d23e6c3a7073e278a23ac7cd10fa149428e895108ea19743eb88950a4a230c32181b90a2e18e420a8db9119e329c45f847707021b4c19b86cd19820d7446847d782120bf422d8643037218c431c867718d232c436a82b917c60c6c1908415084205ac180819d136a26c40b389b688eb14944a886310a3a01dc1c38639194611d415c82bd06360c844cf8301033a0acc36e8415174a280a23ac8d50fae10542108475140627fc4fa808519fe0b3c64e846b14f91f5e28e88d50a4a27dc0dc851713ea021422c8cff070236dc5a147cd885a1f323e8c6dd19911f3643e83870ef21e543ee8e110a4a1f3405186430372145c31c84210fa234843e48cb918d20e0436983370d9a33041ae87d693c3042405c48cb8a06338a451cded05c121f643e8387085a387a43ec3871c3638a47134737885a217a38ec02301351c4628087108aef06c40848e04828313bc28a407782821cdc292871d00ee0e9c1cf842d10ad01de3188e2b0c62334439b85230a4205043238e2d070e18dc28b8639059e090c11f81cb046a154418f807703360674178842d083e211419684030fe612441e08835104a15dc43a88431bea1fa23a3c3970ead01de0e48e2100ed1cde39b8141070e387a39bc42d02811c761c38e1d028105a628188c8828b144c24840778a42363428886370c6208fc0e481cb1866187c04d8c3d00ee05a20a0ce2d01060e1c0a087631c36205c292865d10d2147c0a288828a3f18c466887f10a3a18dc32182fd0cee31a442486d30daa0c043668be306360c7c28f8d5d059e066c1ad8c6310f905063188cd1028105162888dbe828318c438e814502820ae471541699c0e158c2228466828b18c4186831f033a14442f28639082a10840a2832d0806072c2b18c3c828b1d1c4fd8e0702d105060a2871d0a4a19743188141059e38aa32ec3a7073e27820a0c52512a214840dc80830c6e0c9c67f88c30e6e225446a88a3117e0c543218ca7024a11dc21086d311961b3432e81cb06ba050461e8de711a133fe0dc851d0c6e18c431c81091b06267c09280b913722d0c180831f033606746c482ee8e3b38a40a2c63119a2020c1c381450a4a14743bc871d037218dc3188cb91b0610843ee87d10a220c34703861b02d3162c61e4145870e) (ReplayFast.packedGroup 6 0x8840cb8825030a01bc3f4808500f620040e885cb1ae6213402b8a67149a0a4451341d1824e21c403d8801032221cc32980090eb606143f485550aa2149c29285111026219443a825b0d6901ee0c888730ca600243ad82d5063601ec1104127830a1fa4004875b03660ebc324822103a2087c23b808318e2204c4128c65108606143f482f70c92049a110c1850fd20c341808875104a3124421421f80121d6c1d781850fd206cc0e8847701921b544098be318ca210c0a18d5b05ee20920e8c1851ac1065e32a831a832316d420e41298bda19a200cc3a70031049e0c287e9028600243ad83af00322162087c30d0f6d01ee1d38858801306143f481c1001221cc29488751b1201ec18c8d8505ea21c46e68d7910b101ee087852910ea002443981850fd20b3c412883505fa01ec421830104a23214438410f821e0024439852910ea18fc6c48801025221c432a8c85011a0bd418082b9104a373416b88430bc6307438686ff099e049c2df41299002043c409800910e6132c12e810f1026146c29488751b1206143f4840f0a7d049e2cb8599026a21b2087c00910e614a443a863f1b12065c10e81850fd202a438a8d9304ae31944128dcd0a2e210c17e807b062220d42cc886d16ae1b82004c503104a333c4008653032e08740e081850fd21cbc3968d8905fa2fec1808bdb0642210c41a82b90286178c13682df0d7a1ae4359870710b2166c4388bf31026087c0e88221053a0a6c312859d0b3e064409481270d2a1a0c64f810f0011166e32088ca8a7b195404641978a7a0bd429488751b12065c0e081850fd20c045ed8843104a27fc439453d8a7a204c2948875032e07040c287e9190a21c45ed831910e60b3c412858f1b9a200417e825d15ed14f629488751b12065c0e081850fd220945ed82fd10e637345018c651085133e267884c832f065c281c52910e9065e0e081850fd2065c438850305ea0bec18f88430ca60942281c19710e214f46c486410b36194c5fd83010a05166e0cb88710a7a362432082510a07210c671850310b1094643981850fd2166c36982508b370c0463288130a36070418f88350b3619042fd8313030a1a142f0886f08da19d229ec1850fd21c3c36d8251995621620cbc655011a0ae464282f5106a06143f4830110862094170807b04da1af435f88730d661a646678801032e204c29e83951891065e0e8829b053a065c31482508a7b149c05482590caa15543898bde830b061443982738ca63342126c47d090e164a0c2c1bf06162edc43a824d0eb62fec04b831904e60b3c4128835062a210c0a68af3030a03cc0e4811e84e706fc1858c7710e209343ad853d10260c645fd8bb71002097404b85b510ea20942c78dcd05ae2bdc17c8843029a2bcc0c282730062047a29ec1bf06160c645fd8631012e31dc43885b5176e21d4054875918ca0964412858f1b9a210c10682f91002139c2658b4c849b06fc1858c7710e216d45db8875049a3194421853d10020984412858f1b9a0be457b453d975e20d4412831585f201ea126ccd10c5a06fc185831918ee21c42da8bb710ea204c18a851b04be1bd416788250b1e373441a8af70b360be429e8843191a093237ac1bf061631dc438881304be146c5db88751002132c37a8d8988ae216261dc653187535863f4845910b1199e13081d1013e146c12786670195357e31b863b0c6235f45eb4d5d85a216a42eb4d4b890a122c1408de2951f2a3c55d8dd09a430de41bb8a8889e713cc1b34137826e06b2203c635080d1386242847f09c1345e242847f09bd344637086871039343626e865105a6175a67fc5a9056533b661e854e93d322e422d89e894230fec5084657838a01c432b4cb9817a0172355c7510ea609b43a742939b32088a03dc2bf04da178c2ba807b0d560a4a357c6550a9d01ee35786b900f502e61368cd7022202e435e4cb18b4e0ffa651c5890b02124264ec52f0c79324661e8554974f12dc19e415782ae2e9a635c30b18ed318e245859298af070418c4c3b85a2357a60ac19f1b092f9e0ac85f705dd0cbe252832e97b3274c68889bc974f054c00d49bb801a352a2f7c5ef0be61242415c4b50b5612421f9c02d039900ce01983f28b73009c2dc402980522e9a3dbc64f063511de32484768ddf301423e8c56873f38943db839f137518ae2d4863c83ab165c31c81d5039e09622fec509105514f632483af0d362f9c34c86db0dde18ac5fe85fd0a792f5603f8d1696af01345ab4b8989ae134c24841ef971207ba5e0c77f00aa1fda5c1c81f00a61e625abc4c306812d0e02c80570e9d2ce62d78404966b121423f84e4962315a413e4ac1910e014c3f14abb8ae637222b3c56b0ace18f254ac5ab0c7a15ac2034a8f93d225ec2ba89e694fb12e40f64a49836206cc3ab4a038c7e178c17085950c0527fe2f182e10b2a30724fdc7b511f6014c42549f98ac2157c31e49f7841e30fa4f1c4a70b25277e3288bc293ab16942d18490828b142c0a249d18b6604d24e4c5a70b9d26de329808c936b074454748678c6e193c28888669363192c30c499f8afe35824a8c5a70809246e19e8e09097f12fc31e48d19afa137a467cc4704b214c470448c9803602b402082589187121c6fb40478686011c365487f86162fea43ec6370c5a153a43dcdd9177d04d609a86e1174a)))) (q (q (ReplayFast.packedGroup 6 0x11c44fc439f8f860e7a55bc5a3156d1f4632987d0933f19545e146ef84121bba422c5a3133d02b619680ac8c8f191c42243c585f60f12593c1b518812bde2438df095e716b45f54ab7890e375a554c1b11b05181e32186068d5b0f8c3564a8b8e2a2fb2534c19d056d0abe15882af0c5e067418e4a6785aa21ca0c5c1bf031521960db8053027d0bb6175819b10ca0bb24e6c10b021a22624e5c2d500d9268e2a1854b13f1263e2d284c4825727344d189d3139604ac4c745f5865a17c42fa8b8894cb2994528834714a929961a7835516a10f5e1eb8b6687ab0f7c1ea8b6c944f1494417416194fe2d040b08aa09407111421f85eb08d927fe24b851492670cb42c0858919bd237616a810e9197194462548a38c6e18723acc5a905691d062f6830918651cfe5bc8b5d06ea2a2a39acd6516791c9e292854e8abb193c04641bd837a025c3ac448f858e0b3428e448d85f6310a0a5c64f02950f6655583d916cd120e1ea8aa8865b120c246832d091e1c9a076c55d01d91cce1a98b52891f10b43a0448d88560cb421487348913014c33344838906105420887268907123c241848d09121ccc215873e8193021406448838b52174a0d3c1a70c791a9e2d482b081db03b4138c2db04e21a9c5f44881829a0baa43ac65317f5075e0eb83af17a521ce329831a90e3082c0f6486f87ea185c1f8486d8b523432434c6350c5a174a336c6350c35052617d81488c8b334432982d68743191405083a10a320984265866c90cf06fc663430f837e0c3c61248658c5a0c7a424c19f0e2d210e29383b5067114166348c490a0920d632783051bb6309a412c2fb19c50cb62d3832c8feb14941c547f181662e1a3f7cd370dba03ec08e47d185a20c6a3c8c2d10b520acc0ce8bda8f1711f424384d319d91cc634b8ca48e5f35b43f0472d8fee10ac470471990e210ac4e747138a3a10a455f435d86ba11b2387c2fb11451c360e08bda8e1309743c843cf8ace0f3a383c90304be2362382c887189223ca37fc0ab0762037a37ac45b036a1c2236dc43b07ed1b06021871889df13bc278863c8d7f237421687f48d7b1fd412f874a8b2f165c18f46b588fa342234fc89b0fde044441443c7878e2cda34cc6090c1e0fe233dcca51bf219ea342c47f1a0d1a0e07f8ba48d03067c31882568cf72eac12a457f8afe161424846758616305a31fc3a70f3d14ee31f853b156d18fe5b0853916e918a61d78c488c4b194c6ae4603857a24ca2f0c69704b1176e54f83e3167d14d629a8a648b7f237412f878a8b672ac41ef8aaa8007092c2758d6b0006088a2cfc4ed15b516761098cea8b331944648435b86b611aa0a3c48b028d165e0cf82588a7f149c00242258c5e18e42aa400785b6001c11245038a4a29a2267c0a904b11296055852507621b2a207c5b31b79051e1158c1a82570be41368147199604aa128c3e504a10e760c8824b04cf1a3c34f8266862707dc29b81910d1e1a7c13243118412009c6a1401f803e32e2183c4f9086e0d9a16fc4d713a90b765ea871506c50aae243848109bd0aa60f68c21008a095a14ec4a5174509462b18431079d05b60a182fb02d9087e3e88bbe841b11fc63141d1980616320c8c24b1b01052e186831e80ef06440a5888100ee1d8c5db8c650fe2212428e88611862050c17b845917e906462948076830b11c463e414b80ee0c340a581a118ed052e0c2814b00ee19342888c4b03221cd4186810f18ee0b5c0cf825909720aac24e8c34830b052c03b864d0a22312c0b5c487090213920a5c0770c9a1444625819102960964107810e829701dc63380a919010526170814306fe1b041ca867b01be020c666407780ee1d8c0b58883032202a412b821d0a3a09640e08c5b10920be40a487f108b631a41708143072a1b0406f867b0106356a0a4c1c10e6a0c2c43f8e0f063218cc10682d7055206b40a4814a82d701dc3b1851d032202a412c81c111061b4c35c816b0fe2061462d830b10fe383c42483190c660be4615820d1b3506162ed85e3043d05ae36986b9032201dc3b180a904ae087444182e103a101de44186430376319442485e300ee1b4c36a86b917c61b940c287f108b60bec0a18cd702d632fc301418598ca21242f18191024e0c2c60b88810572147413082f9100e2ebc41d826d04a101de6328191030a1fc409388810a3a098403b8807175e20ea0c2c1bb1106190c22d8c6917fa0e5406088810672140438240779106319442482f904da01dc3f88127110206145fe407788b631a40a1807719ad094636b86d30d661ae416f82dd0326087414d81cf04a908862408514843f0c1c4244191843e220c0c88bb710c211643f8421f964e1fc429388810a6221a41ce8c651092312428e41d198ca21220c8c191176e1fc20c8c527110214a43b18c65109214740a182f718622fd20c2c45710c1049e0df8c6a818f0fe46bf83f480f70c4c09286808013049c438807b1002064443981850fd200243ad81b30e62216404283a708b2088463b8197034220940e8821f04a221d4236864318d21b6417e8af1169200645cc8203032a031a128c65310ce14445e68c330b0a33b210fc19110e620940c287e910b2116403d8801024e21c4004875b0e62171426b84d30a8a01b44268bf900ae21d423682fd149d07460c88873024e21c4004875b074e) (ReplayFast.packedGroup 6 0x6a43654bad8b620aca490c1a9175a0962401cc7b10051d9e3b38055110d180e2d882b6859706fc6c242bf92420afc1658602857f0afc40b44018786100214fc29f08d52f5e5ca8bd69ad7070438f4d69893227e42c64d6587ea1b440044c7d8ac631f26b0c6390c62174a66cc4b71671282e5058cd892bf13fc415493b948a0d54594480d93aa173a15fc2bf1019225644a895f06fe24ea6aec81d1989356e25385d49ab319342a749a3893e268c2c94d5193f232d26a7c4210e952bde3168af697bb194c5ee4d4d8092079a0f7ca1703dd351e5e680169a6b036406881ac9a5716c431e4d1d808a07b2464c011119134363fe842111fd34263ff88890212238a683c35b0035130631e82590b6213040f64ced8a4e19444ea863c99c722241bf88f499c3285c0f645ab978e16aa66fc4f119b317c42484ccd87de1072464c00b1191332e66589da830b06142d78490999710b442a4cc3882a002265fc83d062a20c265ccc090c620232657c0f907990f8e1f183e116e50d0625f83408b6316c42d68490995b14bc2958c19011513e627c863c957f2afc28e489b8b86172431e469f91361a7c0044cab9bee096230fc8410c3d2eae6c88d8e94ff2eac2de4a4d949a29fa60ecc1d0ad9293606080bd1499280e23e81ec855b15a415684ef0921119e501846699472db40d648c9802623221fbc3f7083909e613c84909943193c2cb4c9d8f7e10b43aa4c97801e31c2648c1c101bd1d6e69285d5093e2752331c6630eb61d3c08887488eb7042c08687688cc71d6c3ce81090ee502263318088991b17bc21e49218a3a2484405444182ae1102644c62f0c72154a640cb67080131f62d38dd4941330645044c7b882210543fe4c718ad209fa21ec4f906d1069e21e81a698df17d431e4c6b8caa2e520aac155185b054400d4c2b94ee2bf41b78afa9853194426e8c4a8adf125c40c42e385c61b72024c049008a06b207fc0ff0ade344a137c28904dd306e201812f023d2fde2f683050c392f762d48dba979b0d941b184f908811a4634889fe97970b540cb4bbd8f2218ac2b48c1a834306846154bb583422ed225fc1a1097d061e0d08186934706844d14b3f83422cfa588c1a1162113be0d084ee879f06841e74137834204da5ddc1a119392a560d08a94975306846b448d1834223422b3c1a10acd27e60d089f89237068448d41ef834207ba034c1a100d118ae0d0862a824306840904b95834235f240dc1a1103515a60d0856881f3068407c4a1b83422f3250cc1a118f500f60d0803c866706841994a17834230a250ac1a11859188e0d08622942306845fb4a0f83422e52506c1a11775282e0d08bca8aaf06842ab480183422ea231ec1a10c7906b60d081ac881310242108415122d10264008409100528264ea85d2940f06840b88556909f0684615834086c3330c1b040418082084462a4633890e1204271446f8812108442741a19a6a0684508863308de3344186846a841f083c68e4a058cde27be00581cc9177002c65043ed80620fb46494871893a082c5f8466f897221c231dc025023511ce25c84e286fb0a8c16b41ab867e13120d0c63303420c7c668830d03550dde48a844d121d06ae0d5846f06c30d84460844d11750d86227845b13dd06ae1b081ab08e60df41b58d4706ee0d841be81ab08e60ecc1b9836b14310dde1b081ab08e60ecc1bb436188de11cc6958a0506c10df650681ab08e60ecc1bb8a171a9e0de450341ab8c7618cc1be854f06fa18ec3198555141211cc2378a0b06c206ac506437d941211cc2378a0b06c20df43378a0c86fb0df4503854906f2285a504c47308de282c1b0836b06e60dc45048a0f0a920df43378a14941f18ec3198a0f0aa528261b9836b0c7618cc2a78d4d08e6353c0d58a08941f283c50ccd4f1411282e5058485091617f20d5c1ab0769282e3198a0506fa282c50a837114190dde50c837706e2285a50cca1906d6286a505c47f091619bc601437d86fa282c1b98a1886fb0df41b88a06940b11fc237847317ba0d8c5de8a1506fa2812633c5a50b4618e42fe856c8db710dc36d4065801a0192613c1b90212116c6578cac8d4b1a1c370457d893a309a003c55b092a17fc275857d0df21a3435280068b5716ac097840098c712642e58d5898b70df45824c438b4e174a620c1b11c01032622c80c8987b0efc2004c35893e3792618c4990b2530ae0258d6e830f2f340c34c27842a2fc22d5c3ff0dc216ac13f426784ce360260ec6390c6217425dac4b90932171c5da89f9183713ec24845998aca129c69b827d001e07640e6405f8042017a25fc4bb097d0cb619685988aff0cb42bf4145865a05123c5c32d0f150b7e19682de828f0cb40a34c19865a328a2f7c32d0bdd20ae196882a98070cb46764157865a055a5fcc32d1921232619688c890830cb44204847865a211a4eac32d13a925de196897697130cb45c445fd865a17f25fac32d191109de196827688730cb421c4bed865a33825f5c32d19b12f861968c18979b0cb464b46ed865a1bb25ccc32d18792e5e1968c1a8c470cb43114691865a1a425cac32d17f12e1e1968be096db0cb45ca4b67865a2e5a00dc32d00351246196849096bb354428e4b4d8ad610cc1e84b3f865a2ed427d8ca295ef18dc2aa43df89022bda1ebc3df07ad1f0e1848c6e88e3)) (q (ReplayFast.packedGroup 6 0x270a1b7c5b112ed0886245822086d7104c2ba895a867b170c2778c1885cb19446374007850e001a05cc579017104d61ca8134856b13c4348414788fe051a152c48b07bd029e01880a684f3193c5fb4277885a191a05cc2fb017107f60fe84d084eb36bc16b4239959e2b341b78a7082a3054413c422587c616ca0f1c3f507f2118c1e84167808201b2080c5650201013e6cf849e80830104386816680973154005870080833214020804f0096059c11c8bf30d4a3312096cb6d056501060b38041009e04b407141e1898a25ba020c04f02ce04b40258041009e059c6ef8225056e129462f413586d61772020c04101c60ec40b3804f1b25010602083b11b2a38340b34041808204d42a38cd0808304d428785091bbe013c0b381e10082180a0f0c1350a8e012c2a0850f0a12144467b816703c2311405481e3098212442b0856b0bde11ac66641358096059c6ef804f19120adc2528338809f059c0278c35026a012c32885a904ee09d46cc8c0284ef16a413b800f187109de2d48d370b9d04d609a8167009e16a4328804b0a8a31bc1724135986a012c2a8870117a23172053cd3f09020732027c04f0a4a30d41d88338809f029c0b3804f0679029e0b382a5012202545b6804f186a337415a404f809e059c1528091012a2db402580a7026a34d2053c65517f60c0436e804f0a52318c0e082a5012e02546a4856d02ce024461a885701c20ce463580a717d614846fc827706b6126c1fb456d82ce024404a8b6d0096035406781ad026b05ac6d88c84809f0a9461a87f302ce0a8c1538091012a154406880d9093e013c43e8c45009619545fd891b060204d2152c167054a15b46ae42a5986a012c32a8bfb06021bf4152854505cb2ea40078700854b30d40b382a3009619540e08bfb0dfa0a942a7852305ca36444278e0c85cb034c1728c048dfb038c5e885508ddb19442a08d6e856b15b415a4683949e2bc41018b488ba311b4235843507e9012e0b382cf00950ab65d28cc4825b0ec46c9404b82ce012c284850f025a02540488af30bfa16c40ef8976825b059c02582ad041204b22b6cb571c1904b62878509055a16c403182b5056225dc11b81a3033a06a40968ddf01021bfc2a585431a5218f42fb8ba8855b143c28480e31b2e1d7c2d8854b175a0ad40ef82ac8097059c2b680950122012c06b8d7d191225da025c56d02ce174426e804a8ba302540488b6d0aa2086c66e8d3503ba0acc07d86ec8097059c2b6809501222db426a8d8907621bf4644804b06ae0acc62386830dd915b60b3886d0ada059c6d98cc50dde20722b6c1671b2e35cc26e8cff183a15b429085d09ae7038c1d88d971b1a086c66e8d729b1b038c1d88d8982ce0cf619e8e0c90df0c2436e886e9acb276c6a6cdc508e9351e2b38402906720cc4304c1d89ba144460e453d89ba319c692416782ce14f213cc27905e1338e67189148f1719442e945d199ba19443c585d1183215944f14c97992e073269ec6510ba1342e284875a8d9b1b3428f4a2b806e12b468546cd94561b3265dc06b0086368a4c6c96f138a26844e38315131925ce44b897311690f2613d83c904f915c62f78570986b09046424c338b162e6213cc22f04f20bba4f4cb670805276e216842b1389059e642823f02ce085412089db1866059c32a81c113d23312619c2d502cd27a607183b101ba07240e58beb0792300a4edc21302cd275642385cb1865059e2948166937f19343c5854f0a42361a4b9c8a5116e0c5444f485b916a276c62489a6898b271c4d08c4911550f3e45f89f5189226b20d5ccbb03550cbe6c483f882cf0b5c4df8127065e135c32881670f16151450885ef08d60ec45fd83010b8a172c15c870307f607345e4800f079e37543688d65085604ae0958972865f19440b3854f0a4233743c584c5024e26fc1d885cf065e30642368d8d19d2278c6c8800d0ac637546a3885a848b03e41e74167898a059c5f980a9047a063a0d5c1ab13d1059e0b38c848357114c22a88c082cf26fc2a18549098a0ec41228d911b2e063c0e08301014e3534284850f13aa194431e85cf13f230d42fe85f902ce06aa262cbd10ca2131466e8027187336640e644c58ca22fec4df823b17e6150c32885090a1e275467385cf13f217f436084c488cb119461c49bf937e363407149bf937e135c69e49bf8aa2143c69e485b937e1044215885a937f26fc4254841908218f26d9c1d9188930763268cdd0f163074199857e867b2d5c25b881d0679304e06d80d3035906160c2863c952b211c5084a818ca21e2a080c563020128de4ea880d0c1218f24afc04903d5234e31a895e8faf15945cc4733942e07a2197cc19065d1a96352840e8bbb2d7c6098a84893f2db400d81ad01f60ada196c651044a0cb424f85d086f30d6451b436b86f20dac54043478fae0d1c39945af952a2ce424844018b5e13121e5c12f080104761e5811c894b149c2ee44498afe186a03cc44911a5012e40e82b512ee012c03c84a506890b9624082e49b5f1b8407e4da39b42380a4dfc415137d366e1b285bc9b33129c2e749018ffa10544804d93998a38345ab840e9b1b08fc6424d89969a0fd26c3c57f0115118623088b49067218c41f83151065360e5f58d869aff10b44c94d7d84221fca6bcc42d104135ce5ab8dfc9adf15a45c44c7b9baa) (q (ReplayFast.packedGroup 6 0x2a0415481f286c723a4442837f11bd07e647188f51112312448a41f386c60b2432884710a8a07e45c981f283f321a42e9862b0b4e0aec1e0836b06e507ce164836308e215141ca85c105ca07cc1e0881d09920aea0f9c36303f207cc0ff8a2c83f328d40fc8ac288e30b2426b8a810ca232242a98bb10ba614842418a091c1211bc5c98a6486c70b2454084710553122c2a282a906c5122e26b8a810ca2277c64485531842378c3eb85d286c7194443485d30c560b7c24581e88553151402086510b822ed44fc82e505522e241b184bb8e2a0ed2238cb9308e1120e54086510aa62ec463e8b9888e30b2432884830782169c2e9881d0e5a135c54084bb072a151423882e5171209f40a384c10993043c33a8186898323ac46c88f304da2b8c562841904962b5a25dca810ca224ec2a98d0d0a422822241cb9309050b2625d82c9032d12ee3858b930906147a247c02d0e01122e11582a889072b9c52281f5158d11be23787e8808f011c5d3415b8026056a231c4fb0bf1110e02084e6886b0d64528442380820ed220ccb3f05c510461c883fd816231521f8cc3d08d50f865ca849087b323ec166c3a70f050b1616287fc85830b041668992858b23ac162890487a331cc248435d87ea0fe41fe835c855312e41544123982a048a1e0c9010856200a161c8310586214a1d8c01100261fac0d0415b8022056c02442b18b620ac21d0c053036e0e821b1cc550026352a171c5c70b82283c4fc8c3085770d8c1d882bb058e20c2099cd1103ce1a1c0f4813316710b26662851f0e26091424782bb059220ec7068bbf174a20745ab82e30e290ec63fe82bd11d50dce1b98411104d0dce20c82c112c90dae16382bb1062104441b436392c2207c16088e0866303ec140427599b62f1c5f34245998a147c3898d11091e0b24462417585ee0bf44dc407988aa114c03c416787b20f8424141358d8e34845b8837b1509043609a83730bb9035627789fe819b044408687e4808715ac25d849a804b010c0368025047e21d2021c06d004a03546e98043004636840668321023f18bc70140cd804a374c02181fa813711f4626407d8cea026a027c62f063500fe0b180cc807b224412e88bc804b2e4c01e8025098201b46d087ed1a86034c06d807d143618ec08f817502e6053418f862f0ca60b5c0278d4107e100f65c98ceb17a209d4122803d098201b406d80d3007e059c43b808b0ca6173c50a85a30b4e133c65786d108121c8412e8009082a254a13ac2450e1a01b2122c03d0839031e3508262807b33ac5e8803d018e17520f1c97912d20dfc44b4187885603e60c387de818f00f4329806d0e1a130406986c102ce36843f683b317a203e406385890b020d8c21c8392818f022c063839281f3169c65889c911ce0f042c48438807b33146d0803d00da1b040138cbd0c5e023201ec2d70982059c03680db01a600fc36083950dc2009c6968c050b3a14a424083f507f203e45a683d1086a10c40f18c13007a110c5b6821d045a08a416b86e116ba177c500827504ba1cfc1b5889483f7383416b41878fee1fec6248808830729ac5578375154902e64768915111202e447a403f9b4200fa03ec63b18ae060c0c3403f807e1fb431d84c100da036c012806b007a05cc18f862f0ca632ea01fcb9319d601f427c86591a5a00fc03e84c102ce194c00483b303f6132c1af85bf060e0e14508863d0846169c69c41fb885626f20d3c1a7048900fe5e88ceb0fda01f4260806d01b60fe41fa85d5180a16e42408043007e00f44a884f480fb07ec1988d2d0982059c273806d01b6009c602806b08fe01f401e41fb99d607ea07dc0fb01ee06b20fdcb9302ce139c2e182d707ea118c5e3851d0916009c4278d4303f6201a03ec3b1099601f41af43b196060ec426689110992244a2e1c4c100da036c06983f907ea03e40138c0500d61204021803d0dc213d621a83d087e31b741f743638b1216042e1836309ea10e460c889b131e339c3f882dd060e0fc2473c951198206a41c988d789ea0d9a462c2bb1075213e24782bd11e1122e5498aeb05122b8a1afca7718b62c02063c0c707ea122c1af83d08997132c57d46bd8d7a20120c3c63b037e061c60b48458aca164a27cc0270e02356c60244f589ea13e21f8c43b07e1061e0b981868fe71f841d589108fd334e442644fd9bf213f221ec43d1aea18aa044c4eb01111f664718795924e09744be437395060dcc5aa447b873611ea106c20d1bd11d7e3158ce0898301b401387ed09811cc639888e70efe097c46b47318e62096c130892c8e631e7c12e878e8dff13ec27b889a8dfb0b1c00446918eae0ebc42f45c992fa0ebc3cd433d8b920cf22d7cc2f0b5d191e22c88b68be713144ff45bf870634046c545bb8c9618722dbcb41151a057c55945b3973629fa2b6c67b04a1132e2658b048ad721140a2444382ae110c0408d0689fb0cac31e43639bf20d941b185f3113513463988b9a879b0f3436844cb86ea29da0fdcb0303f62b0a262c48508fe138a252c4a51a0509465ea8be71a0504be20283ff025e0942260cbeb192112965f384fc893f0cbc508449b8c9628da209c8c5082a1fa21fbc41307ed118e2dd8ae90b6e2baa209c41304ba09843ca441392ba096c3ec43f78b7e247a1f1c43907210f7e12d826112950ec647d89c50996) (ReplayFast.packedGroup 6 0x2d9c062439797460e5a150cd27012e0a821cbc0b7072d15a611f85cc87e315a41f8863c89df168c277429382be2a220c1c5af0276060a01dc24b00760a4a307cccf0839182631886370c3514d629a886a8b9f173c3f945f9815e17021cbcaed072e2cf22f8caaf05222de21cbcb3b14962b2c1cb8ad88bcf0884470449f8b96127a2ecc0410e3d174651e834f1611173e1d187e08b9b01046b545c9801a1c022ddc3b1068916de56f80711511001e5a08b7d16f62c8c0038ae08b5f2974529837514410f0e00a83c313d116ae37085aa83b3076465245ad952e2b941448b0e887f2f3421f450382e6046a207c7171a3a0952098c639081e0adc09885028b2b0c8c5a7451396162b842898ad48a2b329c28a89f48b03096c49345718b96313a2b7cb93008515b61758d0f18591456653845911a9144e125814089e729041018b168947045c311429f88d60a7c2b8439b8896115c4fe439783ea128a001c1f70005054e1cd8396823b054c08e433b8a5a0cea0ebc64903ad119604b846489e3194c5de44cf85fa309a251c53714550cb619685508913066c50344498c96112203cc079118d11166a7878888030c6c34083188347165466b4081834606a4040416182c216da15fc2bf10720f9e12f899c85c706e417143a5890e16b46f140ad815a2f8412b432993d22d9c194438f8ada2962090c031024103ee07d827a83cf1a5c3f881e681630e3c34380b086e72c343008b0a82c70fec021416182c6058210cc21900490d56007833f9a26121c68a42298f3225d412f892482af055c2224175845205d2194c62f06a9010e02180250426010e1218d6b00850bce414874f04be202a0b2ca35069e2be2021c04302ca0ef410a856e85db177427942798e2a09e2057c8cf015e02cc19f42b5972e0bcc0ba429585da0bc42f8827e84f3173c5ab847d159109de05e8a8282cb010c1de835281ab07d4512401b82f2006a021c165008603540b28279008505064ac8941102d03165ae8277028102fe06280be84f3345c4ff40d58b9a171406a41658c9e010c14a82b504f1058e0b1816514d90ad63048bd684f3010c186829506e60ad43278bff0802187413c85970bce139c168827d077a0ca4244857d02a10ad624b8c37056a172c2dd4373852a193c02184970c1e0d6a14ac04305aa0e94186864f063e067414a830d0c9e142c2c0837308390e96327860f092e23421adcb9509c50a5625b84b51bf9088638289068087090402141f3957e07cc216885a841b0bf45194175815a094a0a8c5c915422d1c1448b14828305d446a82f9115104362ec8a968087010c1218d6a8087010c106804304421ad419483bd021a1f443298cd102a216fc59b410d821a010c19483bd0486128c11b8cf902820b5c23a8e0d0a3e05142fc4141883a0b3c14a87130b922cda086c04304421ad40868d31059e0542086c3bd0086174420e86b5131a090c251851519f20504278810d07ce33141ad8cd10c5e31ec201435b86b63042194c4cf074a2e2a0a2c5cf0d0d010e327831f033a142c2898329008605142c385af1989010e2858513083a010c4a8846e8ba30b3c6984329976e142c289864f101a107418f819d0ba21a6419445d1901a17441f3835519890ca666288230b5e0ca40c245f9847230ac0fb8b608bbf253421688108b4f1e6c4be825f124d168e2d185a682a308dc2518cdf05da054413f45dd801a07322ecca29017a29ba2e8c3f907de171e07a8c1087b72bfc58383db1601170638a8bd50fe111ee6c885c71b1d0e5e23d83a5072d0e362e883f8871700ac2ec8d4901e20baa106c2210d6a170410640ef8bb2308c07780f11a6902c61c6838b016219722e7c71516ae2e5c46182528b93172454d82911649172614282871571171e08b81191b050a5614a8bc707e9170e1a78b1886a70d4c2e1835914a9170e1a98b608b830cf465a45bf99ca16fc70a88b68b7f0bf417b89a88b63222417e89148adf15bc53241e78d0e079c3a380450725169e46082f9114d168e17e82f7135d162622d87dc899f35b45c789c2880318c4451433b86761002244c925103e25d43cc896111c206dc2444355899e100a1a9c35506a6296a040c08116cd16062898b870c390f5e5b682b68027004c68a43d587aa0f5a2b6ca5707b6297a2b5c84d11fe014c3dc44f98c5e133a27ac697080a18bc2d743d787ae2dca277c97f11320bec4b541458b06182425f8144899f18d431c8184899b17241d2863e89930104260c4c10aa111162f7844489831c9c1da43d1875a1e121b3c00d03922cd41b342a994320aa41e8448b970e186a062ca4d0182031450f40bf94ea2bbc05f8a328907193430f43d194320f42238c0f31751118e5d38343002202c427986ca87e30ba423143cb84961e3a03fc07f0ad90d7612581fc8037045c0b881a100350b8e0dd81b50e910b2e68586510a82125c269850905be282417185d28247048c10dc241032d048e32a81230d9e010410d84dd083a33146c2819d10462e642a982cb032e0c341198d69076a0d7460883cb07860e0c469840286bb37cc1ae83f083e71f8c6658c491079048e0f98cdd1a4a048c6628133048b1954625412383e63374692847102460912238c1f319ba349436643738b06162c248436b8132024c4bb42c999b212444158d46855308bc24841f38592))))) (q (q (q (ReplayFast.packedGroup 6 0x8d456e802116560a2c01184a700ca17ec03a8b1d01da2da42b183e50b2501d6439898280cb08d456e802d00ca0b6416d8b1d1a6e005403e406597d215a417f402388960dd4543836d16c208fc59d80b700422cac1458b771656175467840218042296c10980650e3a05dc0be802280430ae411a8add00ea07140168a13064a008409d80eb1aae33a456881f1006e2c0c276824b0d261a3c330865b0d12016c07280e701d2070c0e980bb01860664257867881d72cec11a8add16ee041458e8b0301d62da407f8bc715a20a5c01b81f509da092c138cba103a5041614880e90ab609c205bc375150e0db45b0823f005a0c9405b80d701a2296c5818021046a025c56e81c500ea113462b8d5719d22b4412981f1006e13b412586930cc2196c02d8103020a2232226cb3b16ee17fc59d8b770522035c52d813b17fe20b2075c0eb052219c42ac444b87f62d62220c0470eb503860708c50860b011c24142a78c720a9a094c30502510de6287837888330c942ca41d78376075a0d3c19b034d0fa624c841887c7161c4d84195832a0062154c4d909aa0aa21eac555008e154a1e9c64d09910f362928210878721f432686190b06300a1cdc8e1124a096c3cc438f88be38121bec525061f01041cf427f808208ec25d41df95ea12440ef827e847b011c62f416186e609040b085110caa271c11e8395073e14940238554847b212c09388ab032e0ae463486d70daa19cc5f1896f099e11d453389fa82c30dcc3da82410a02270c0b18b8d077a06ec324837d02c2020c11e86f7080224f20b0c44702c20e3c455830f0316271c22689c0871f111c22a845b089e26f44e389c10c9e30942f5819b07d218721bec649037611dc36a86d90dca1bc4654893d18ca19d43db89a1115620944e34161831a05844554373848201040e08c5700860de41f18bb30bb10cee16782d513190bae0238bb085bb1d541d78850856f0f4c1e642a18f7a250c12d890283970fec5584181893a11ca0bcc3831b1505c619d8550825b115c323412b8542061208fc08b105d026612082370801024e0d482b31a39012662a81228057084c60b401b805608fc003804914ce026407a8c110126006c08f8b90814f0f0c31a863909fe13e204cc02b047e001c0248a671846024c00d84a0809f0b3c60b89bb1a5e0b3c027812c8093001c11f8a670396112c11a802b00de324c67781810cea02645c88bb700920ae42be8213059e18bc316858f1aee0ef460d835307aa04aa034c56d110222ea024c12105d5001e11f80071846191460b4007800e308c11a823f0056024c5c88b6d0c5e18b415b8cb7014d001e11f823507e611f428187d117261c0c600844b048600ac1be8c23030205c40bc809309462e445db804912be33bc31684410e2a0b745c683b9000e01a439a8a8f168d001e1dc8025000e0f6c1c78b6116be080c228891480d30ee41b9806915762d7c29b845d13d901a61dc800780d20e6c00345038cea0c6c2008d2f0c5e378a231c49d05da0fca225c23f18f2308a1ebc26d148105361eb82b7012a365a090c19b034a053409040e1815203821bbc44b06ed0f765b58b7907ba2aba078c0f10a050a4e1498aae87df055460f43c7878e373c44243c7821237aa153c62f054e31c21d3c65305a2220a195c7b9074e26f2023c2ed008d00ce01983ee85db0fec19d40478a92151c2a084970a1218fc31a832b096e17f42f7856705da011a195c4630a1218fc1fd82410a9214242a38541092e31dc0ce819f05920e446628041073e065c09386350a1214442a4849709a617d45c486ed0b960cac2df81e1053e0f1a231c3fb0a92010432c83fb0d82118a32cc06d14c918fe2a38497141a2e5416f84e4808f12dc0238c7b0591118e25b85490a8e150424b833b09ca18fc09182410a1231dc508819d0bde0b24231463f892e08dc0a24473841611ca273c5cb09cd18ee2738c3f0245012e105804a8c470fec091461f87f62c8230dc2150e0110c62188bd48a6f2dfc299853700862e02307c21301b116c62d888e28ba3012453e45a38bc60bec37a436b8b520dac59687588ad31a3436244898c1235621f0c62f0cd90cd6308860b13f20f8204cc0990669120652e81f515a50cee10a833a8847211c43e43a180aa1e12034c00913ca27744f387c50742242a011c02301ae01a2203c0310aad004e240847d0026344a108c4230765045e1088ca4811f0704185831f0ca600c408b8beb01c2023c20e411783820c2c18f8653022e1072070c02501c105fe0c080ee82330094071408f804a00c40e0808f022e0b5c5f5865301ba05fc18f408f822e04640e08beb01ba12240478ca287c71f3402141379002140c09b438d8082054a1c5c4b707c500ee258803a86070c346504275860609d219dc20b042e048a0f7c7f1072606940cf81a9080e07ba150c33b0bdd05fe0bf80ee81b3333c2e682a10afa0a8404b80d91bc2325411f804107f608d41c581c117fe359c0a9838d166d0366150802b01a203640778489035a023c5b38cc48943320466240c79a66092c063868a854308541504397883a385c66243798942010a178c5d1069a0de2150c5cd048615a42e682070c1e0704663802d012e072c11a82a1072e2e8c5ff81c1063e18b464a82f1071b0d4c2df42a197fe0e5c5d18091012e0a841c683951a6a) (ReplayFast.packedGroup 6 0x116c3f388750e1a0c044cb8577135505de0bb894e82ff1e5405c88e282ef27cc12e891482e310bc19d40b9999e3592047c0b902aa00f4294830b0cea023c2324155999e05545db858f0c1e19d20aacccf0fca22e445f8529118215cc037858f139a072a0a5c097007b00f444440b98a5202e443a814a829b217c408825d0ffd052e0ae806f019a052a05cc15d060201bc06680b91292279412e890b199e052e547814a817301bc0e0814d03962a3c66389b70e1a0ae43ec8579017227cc12e894e829b07042c7824d198e26dc3868571057207a403480b911c503360ae810b10b20334410410b8212042c4bd414b8b1e072a080c51119ba144432688410a9d01ae26a80470c9a0ccc03540858a1e14243288047101900be017808514720404020832a826b14941ea4101810a28e44e7824301c61ee41d489bc805f28fc0428a39137a0dec51a802f143902164de808513a6084422b8a3b08da040451f81350156383a09ac3bd0a963342080c12717b102160808a1d0b9a26f43dc8085176e22ba08aca95021d04060178a34815b07c415082610e11022624a855b038d01a60f8802500d207c4044820303ea2e4c568408980d207c404481f7172628b2044c1f11726296a034c1f100d22e4c605406983e22e4c51a405d840e004c0e6404f95fa013c2be814d0a66010c29d404f980200c4594805d046e08d41198a83166e052c080853b14aa038c63f80bd159e01a458d82830532013c3cb4069980200c425385651a7e029c5a5405d980207c456d806902962cdc11f824115062d8c0568a5517de02f41ce8267159e09244388b6100ba2d4402684c319fa04542b28d3f07da0b6409a8088822b2efc1a140ad842e35545b08313159d01a656d8b29180207c40348b37047e09045418b630a7631fc10b8acf14aa00dc1258115052e0a645a58b1a80d32b6c5948c0100620bd40568b1b05b60a0c079840100d2248c5338c5707cd03ce018804e815b300401884a70aca2d2c07983ed015a0554008835703ba0dbc2d486e30a16320a0aac3ed01e62d2c2b28d3f180200c4253815507de31cc4c181df06d634ba0a5cc01029a052a053cbf503ba029a0a6cc0103e200c42be859d1aae2d841a98a55159e12b40a6804316c6124c691835d0dd62b6c351823504ee09a20a6cacf006e15f45b084ad03e201040b8801b010f08dc541808715b5052e17a8b29032e00c40278a671071040657e823718020bd410b82131aaa322c29d8b29159e040458d829905060abc4b341019aaa30041098031094e159469f80a7169503862928b9b0821000e3468b9f000503661fd8a9e81a3089c15a40a7845e08b41b740a5833e029c01680a517d606a40d2810101a1033e16a80ce81a333a466780cf82961b8a053c23f014a033c06c8b93012e21d42948396814b00b45f580f3019e0344052819f02ee029c06c81cd047e11f4070887517f60b5c317814c814f00b40bb80a9046a2fac07a80ab01a202940cf81a50082355c60084a719e6025c5e6843f00de029c0a982d502960d842894177833e08fc18c40bf8b62238c0bb8915111201043c28655004a1ffc0bf81f9085a2aa4180891301060c6c2e282e5025202fa0bfc65500820e545d8878682ef24540bb83010aa20e5443e80410f0a236c04f888903661abc63b85170a4a1ffc0cd864308b6242420a82ef0702243419b85aa82ef15441ca81f882530f341de4111878e00243ef81110fed04561388d80822717241b2410583e2045207fc5110911039e29f86ae818f33a40078d36810f02f4063407397a2085430d8b93091e002c007801d03322974544807304662c142db80bd010e2c7c19f80fe810f08545c9808716f2123c5e88a5d00e6186c00e82330332002c082408782fa01ce10a8b93091e2a245e88a5d0332044c30d800f0afa127459e8073031a021c2e58b05017a04a458f8285110a1da42408041186d021e5b88b3d16f218842f88601113901ce10a8b93167a123c5e881990226186c007849d00e605dc0bf8b1f050a01045448a5d160a02f4093876880e708545c98b3d091e2a245e88a5d0332044c30d801d001615f45bc85f1160a02f40e18ad30cde083c14b8b1f04de039c35483dd0cca01cc043412982ee34dc0948c62838702f40fa888517561dfa0ccc215172615f4557417f893a08542e581c2822708542be811317262aba08ac9fb00ae01643ab41138c3600740058215091e2e4c2be8bd1022a05fc1498b3d04662974082c13b02260a5c53e810482ff05fc0cc41c3989e357c2708334833308542478b931512057c59e417f842a2e4c5bc817d861a172c24e821502d616320bbc2a70aca318c308860b0c7a2e645eb4115842a123c5c9857d052608545c98b3d042a2e4c58f821517a22e4c52e861b0016003c10a833f046600742478b9317a20416544810515be01c407f4105817a2c1207fc13b15be2c145698481006e092c02d865f0d1a2e7c11184791a6501ce2db807308622d6a076c781008223e2075c215190d039e2ad811481cb2a0c0af8b368187011c41740bb8f060e6447e40b795821dba03ecabd040628a203ac4b9172d01ae18284d9066a122a032c8c900d5008e0128a2280430084225837107f62dba010c44b06ea0db41fd8a8716c200840bf8aac8043112c1ba8a8706da2d8411f8b3b016e)) (q (ReplayFast.packedGroup 6 0x95a0a9c017000905361198252815310ac49f407d80fa00240548955085e24fa054c65310fe01f432981c117b60c7c498807d112601f44948009021206c4294830112ae24e41c7894880fb0704054841d199e194c012807d063d052e215800882931ab433b81ca827f042406c40498e022e4c005804880f301e4227845508b627f2032c02700c9047622d81b518d22f940b64115802a323c2c8811d06d1042e17b80d881df0d4c40c8a648183030430f8291153103061428287039502e631a8a0a807b0c3c0a9402b801a02e2002c03d000a2ebc63280ef0a52333c060802b0216045421689f4822b333c2948115018204fc21689ac827f333c2168999194e15da08ac8a1117e229c18a88c0805703bc01e815d00560552085c0ef000a31944b5852912fe2264085803d175e333c06081710a39042e0e08005015232e410e814881df0014632803d02160c3408a813f0296331c16a819f01de1c5c11d8c28829700f40028baf0a3a10bc4c6413f822a042c186830b000a319401e814b05aa04fa0a5c11502160c34185800518ca00f407785270caa0f5413f8c29027d0456085830d000a00f46328baf01820b5404780ee8217001401e8c65175e299c08580770182107c00481150852058208ac10f040e045209fc03d000a2ebc09f842d133104fe21689ad13ea22fc28a8576822b0c0c5f68608821700f453389da81df19d4077803d000a2ebc632810f018236a4085842d1709042e21683ce81df043c0028c65029603bc42f8863107e208431487e481df043c0028c6502960d2c087800518ca10ac0f040c384661c52060c833104102e600a817481472d5c0c0834880fb08fc06e403d807a16d46b2403d8172028c03e87cb122a098401e89f280fb030401ec07d01720014293803d09ae134c06183b50e2a329411584f10d2e33b42f785c08187149c06189de818301f405c80a3000a053463282730296098445e897d1356292409f40b9807a00145e8848f1789028e03e803d000a028c08785cb017214bc30285e48173028c0c083028147149c08a407d807a001403e8bb7017222fc29387c3135a01dc28e830d05ee042438180d880fb244c01e844313ea00143e4826113e2195463281270a2a26b445f82e30c8601f41ca80c10e222f0a03ec8bf135a27d43a28743079e31b201ec005007a01f448989f501461f2413089f10a4e317c1228c65024e0e5428089ad0b4622fa051c07d007a00140548077004a383c45f8bdf178a319428e84ef01de042411f80d880fb00f4051802502b205fc0bb816f00de11b408588b90356273403e410b88da042c0d5807c82df001443187e517be2f146328395019a13bc041816e82ff00940de800482ef028c0128005195a02a40c78005046a30220acc0a30ffe05dc0ac8421121505de48a8025000a02a4707888908b6010448886411812316410e88f519c614e43874159995a0012051c005014624540a68527105e0e54002827318ca07e20a6c785000a24441398c65111223d431488e281470014051827318ca052c13089f310be22f44d5897d036e04fe22d885f0212381464f813f132d052e3e587570ee21eac3cd8a490212116c7028c9f0f4604fe1358790814700144658527105e32cc1da403d807a028c32685110a9d028e01e80050172192c2948bb7004a1f0c186810f0fa20ae4588813f0f0a1ffc44488f511c6342405188ec827f04fc13088bd1356217c4be899700a60bdc1eb413f8f561e6c3b887a305ee09b427940bf8bf2084201ec0050a4e00f405cc9f11226098429487c8807b0014295852f1b0d001601e865501720014288830d021e02fc0a589d51502153c43e8521089102fe05c842d0299001605c8005007a01043e5894f04b6245205cc03d0caa05dc6b24005807a195405c80bf027e049c3f2808f000a21841ea8575072a1adc3038c4910ba140441f86af06020564154413f817e00f432a813f02ef0b5426e8c670bad04fe01e813f024e05da09fc0b9007a02fc0bf842d0212116c17e815d0372190c2fd818d18d205bc5938c490dae02f40c98673027e0ae415e819706020f3c4368988831b00f432a8041072a0f54292839e82ff0104216808f0f9102fe01e8041029a02fc21587b4817f053401e81270bf605fc05f842b02c105fe0a6825b1b8d05360bf87fe817302e40a6417f807a0104408825b0ead053601e80410f361604471414b807a01043e4891304b6253205ccd79007a1474047c2d50a7900f601e808f0f8e0f7c48880b913e6169c0a588bd04e61f9a0a5c1b308b61cdc4f88cc714ce0b5442f819d060204244d58c9f0aee09ac67f89968173023c01e87c707be24441868a670fcd023e01e808f0f26098446d814b129e0c3405c414b811e00f43c9826111b6169c0a5889104e6177a0a5c629126e0c0405cca670bbd023e01e825f01721dc404782f506020c343d585a70f9619040a185e3036a312422d8539070e04243ab408f807a097c12e878514ce023a05cc03d04e6023e6e187c8807b023c01e80b90057025c185802b029902e601e80b9029505de21688be8297333c45f842d0fc900f605c808f004a052c01e814d861611ea05cc0b9029a14a40bf817703320634216845b122621d4386830111da15dc47a418d84ba06320ccc42d08b6253443a870d060224bc2bb8936831b) (q (ReplayFast.packedGroup 6 0x178c33e848c81df1fdc3ff88090ff21f7c3fd845f04da068c2cd405198d21b545f186d70ce611d40778aa9099e020c02885d881df0104429816910a1037621689a6802b159400a859281ab0fec57e40c7892e0112061c2ab04f902fe0178c54815705cc0bd81ac814f27ec08283a10ffd028e242847f0089024e5ca804481132d0c5e04085822a01a203cc377121e115c48e406587460b32022c4e505da137a017c52705da019424e801707f618ea00bc5270ca2005c17684d309ae00bc03c8a09008a16a431582e50f1613ec38b86f30b32024a03cc01709a60bb42938a1105a2103c27d801709a6135c2938a110bde248402389df0ca20b2405f402f8a4e194400b8041010a284426982ed0112103c27d8b890ace17141728a9509ae17bc1f8821d0b96011c4ef8395004a09cc234807900de052400480a3000e28ec2d68b43005d028e47b891906c6222c2bb88ee811b056c0f6408985a2021600b84d7008e194429380450b520634315878b0ac2164a022c01709ae134c1768527081e0fa4434822b19d9005e3288527189602243288c4b0596005c3288c4b067a021200bc651189612142d28bbb08820114293882f024e010400b8625076a0b542358ca5086e079a022c6510082121423e8c4b0882049c293882f072a005c31283b518ca272c16a827f18ee32940ce84c309ea02341788045078102360b085bf0bce04b434140898a12005c41786510a1e05c2039c3fb15390166015867a80af366c002401782da26fa003c01703e2001c5ee87910fa20c040634007802e01a400381f100ae030c37d4057800e015c296801700d207c434b8653008a0c7c5fd819f077a0e4202bc04503e2005c034800703d21344329805717f60ef202bc1f1002e001c03480c303d1011602280170ca6001c292854f04821f42022c0170ca6001c292854f00d207c411b87150df5005e02b800703e2194c02c819f037e01cc1de812909ae134c2a481b7002e0b442e28317152a284417285ef162211ac02283831726054a022c3930b820944123401780e6015c1de854909a6135c094800703e200943298089002e188c61081eb0b520044022408983e200941fd814480e701640cf800703e2194c1758633093a0e2c271405980ae001c0f880250ca62f6c02c84d105d607c4056849d172603ba02cc6530642171418f800719a20c3440d80591502149426b81b7142217bc23583fb0c36054c00680f680b30ef402bc00703e2009405581c1091e0372009c3210636067c0a64007838e194c0f880071502004c034854f189607a42908bdd0f22129c2bf8c191089004e00381f1004a004c0248013000e071c00bca810ca60c840cf85270e2e0fa411582df0ba5004e00384d703e20b4450280070082071c421865319a2172c2e282d1000e135c02081c7150207c401280171726186c24780730016003468d808d0a8a28441728c97191a31d420c80a30026029c02b8a21145a294452f8a2f0962022202bc05900ae1aaa051c0d51521004e0f8839b0026096c6e08754811b07c42a98521022601f62de8004802f135c0f88bf08027203c44781091249001e04682d10ca633440f8801700d2001c4f588bb1405001e0f881c7011a005c0348653004a01f40038013061a0b4437d8c6516ae2e4c668817502aa0eec0518851116626944c8815198822762051c1f1004a21e41308ab5016e04243aa40139726194c12381d314fe0012003c1f1172608fc1f9800703a6129c0098b8d02a2028c0aac97504c21e6203ec2d110ea08fc0bf4017811a07c45c9865319a2009431985c50b96186c2be848f093a0604361863d0016003c68d81cb02aa365c4a8832f056e01f412e89cf0d3e005a0e5c2550466165a0aac1f1004a02b41db80ee811b07c40128653011a0c8418d81cb033e2e4c11981550c6612740c08b9701de02b20aac1f1004a01a405181550159074e18f81c10775071e0e3865303a6090418d41d383e215ba0e3c21103e2143c284823d0a4e1504034874705a2071a0e5c08d0775071e2d48d3d15ee0cb467685650749071617685111ab2358c1e141c385da15420dec8ab08561f920dbc23f1796090c328848f099106d61c987f107f9011602281e501ee0e4a0d9c2070d0d05163288123028a013431a875e83532adc5c4414589ae0bb432881230ba62ed40a24199998a38346da8dfc82cf010432a84c081ef18f42f788d6814f170c5214017944a0d3c55140158c2e183430a819907c6029c2548585047e159430981a90c5610e45cc85a906121b74140801502ce003c07b8153002e26f40e68b450766189a0ccc19903530c2467a4199835206642c5840a833306642b285910612350443741a9974a0c2436e40158c2e184c2b282810fde00520ccc56506120a04007829c832712641ad4115942e07aa00ac01506d210f423f811480d718241f0806b09110636211862a805f15ac01740df81be02ac1c6411f808e047a090c2a30e65029e6a085651696129c600803113c6048427482d3014e33520c2c383042104ae0c2812b086e17bc21984c30319063e24980690d91063666481ee804300845ba417f978a1bea0bbc005081905d60ba834f069a296a0bac43516a505c64d1880c82df1eb43d287d308b63812054c0a9102505b628685070935057629f83d482b3131c03441559b4a) (ReplayFast.packedGroup 6 0x24171871914ce02740548c6500f604c4011891880f701ec07f82fb12d90276004806f14ce0ebc324809d18d203fc5e988e4813b01bc0048131130a246402986fd0cce02e4039401981b209cc171830100de00640a588ae80331c6400482f500f6006418689b280331c6432482f50286006203dc3af0c9216d422d8c690dae1b4c36a86df0ce61ae45f186e5026a03ec0a185e30c5212341bf811d19ae1a54606873d12c6041c081857b00f61be404e865681f725b44c58109057a0494432807305aa23da06cc27305c61dcc07d87d300de198c3ce811f01b2330c3e7830102de04d6168887a81f704d42f682730ca601bc331879d11ba31943c480a9000e1bf407d82d10f4a1ccc4da413584e61eb43b9806f0cc61e7417b830d01b104c646681091309047e3b982fd0f39008e003802281730b4416a87a511de0984011c0530045006600c80f880a32d542cf8ace806700cc09381628067058c1bc85090a2202e417682d50caa04c40aa811f0062058c05c806f023603d416a8655026214940288379006504c6108803d02ba035208fc11f02c602e409580d502c602e4176837d18bd04ae1768160823f02e416a83fb02c6152c28885431aa20e5a08ac1db194902e62b78b930a220de4098811f046e09040e6800f024e31dc0cd814900d202e414a813e817309040938131026a0524034812b18ee06741bc8115039a003c5f8854b025214242888d2b05a2180c6a88bb907f20d8408880b8829304d410882370e2a1bec0d982d11c1904fe0c385e68257045409a854b042204a4284851106f204c4235812b078104d605d8131808e058a08fc115171a011c01e8115171a0e542928c5e822b01040b1410d82d201042e740ff85fa04fa07dc06f0cc601ca07cc9bd085600d205dc0ff0aa2143c62f86310a4e03e405d812701f503fe2a8850f01fe2e8c005814918bd03fe07f84bd18bd03fe03485510a1e144457b853301fe19445138bf912360d0455b8d0501c103fe2a880250246143c2848af705ae195462f8131097e14946b88e0918c2002c0088328817703fc1fd80bb0a4e317a05dc025024602ec0fd85510a1e289c2ee8d1881ff090c2a840bb8fea03e4012855100820fec1a388fb017623643c18237185608e452a824b017a29ca07dc52515ee01043438115001622ec5d1834711f602ec4708d45154d03e62a8850f15ee01a432a89ef022903b60d083890689038607080b50221038603c80b5004a06ac02081b708da043422240c5861a03fa05cc46d18a62aaa05ac12700f1022632884c880f32014215890280ab024c0a780790b96194408f8553062e0b4402a830104f6031407d407985da05ac0208655062e0bac02a8301066202d4140405585da015416b8655026a364a02ac2ed004a010429985cb0b8a194426b811f1762154c01e8b9901aa0014186830b0602001c0b885e701f201e453080550ece02243c68c4901d9028e176868701c1024e30d800d00160bb4247818b093a2e4c2be8bd10096171432884d3008e091c0a98231171205fc05c85450a4a35c4532831f033606746fd8405054a11ba025c18b00961274176816b1732011c19c404b81d612d4051861b001a0bb4247804b093a15242a68247012608c4174831f14d20b5a0c5c527002e053c2a6849d13ee165a0c4c9d505da05ac32685110c361274247800d1732024c4fb82470bda072c63a417f8b8a0b920a7c047133d02ae05588ba818f12dc063405d80ba002c1aa409785fa05fa03cc195176e06542238079029e06fc0c480970616062a0cac459110e10ac3ef417f8c86065433f4097812e006a0bdc351084d037e1ca80de81c30bb407040b98c5a02e20b9c1a5034d031602080c482e3121c14f416d84820c620b4c3d900ca0f4207ec6090b0630ca066c45714c501ae0448b8311c100d601a8169037a01ac431882101fa3124180883e806b00d4066885e81fb024407e416981fa0c2c04840fd82d21d5c0dd80350d2201ac431885f0e521cac63283011022075c6348cd317fa06f442e844708a609d42fb8859187635ec07e4169907e01ac4318821006a1a4462481bd04e63592066c3ab109501ae1868035000a2ffc34883bd01a900d60b4830d02d2208432a8c7718f2066c0de803505ee20fc64c85ed106a1d0428886690aca129c5cc8335180500d663c81690a2200140668aed172600d40e283eb00d505a66a6816900822f2c053806d000a218c410816d037e08340de416d98ee05a6431882100821d5c1858301037a20fc62483ad109505860e1850918be14fc16a844082b701ec36f4155998a14942358655025502fe05f812282a713dc27d8a10829b27643e0825f128d05262928d708203194c3e887910c560b9c23840f7870a03da066c1bd00de033406c40cf8c7a303c1f485d2818b149c29280b4812b1bfc2bf40918086315a028c65505da04046a8854e80870ae402081c107f614a402181130292020c11f8097012a08d40528875179e101c1ca8091018a33a406782cf180e332c4b9811d00a225a2062c3fb012e0e5a048c149038208fc02083fb0086029404b840710ea14a41cb8149047e044c02083fb008602945e783950382025c04a861b10ea08d40488529094e33a406786850ac6301c21283290189052608985cc828b16bc1ac80208227009403085b8820b)))) (q (q (ReplayFast.packedGroup 6 0xaf40ea80ce80732ff40968004806f26444d2842d13ae09cc46e8151116500a670c8029029a237401b40299c3200a416a8037885a00e2014c6431c3206e41148675006e0424216845b007221cc18080290aee312464f83c504d614e43c889908073251464e40378ede22cc12f888e805326943d4825f1269009e00f800280470d7c07c401f838200a4048823f0bb100765998a4716622cbc00f8a7a80070fec000c001003a008c00184b7093a138c00b8044803b000c00e82151651007600182b9041600040018023004e0354652802b028e1b3c00e81c901a20dbc01b8279079208d4119807f00f900de00e8023028e00ac0008003096e0354545823500ad009e08b8d948047000c00080d517a229540118b29042a15f40d9803b154e2b3c09d81f50fed008e000800317a2295403080d5057207fc0118687024604f435e402381aa000c5e88a5503fe00745b1820b159e00dc0118039166e04f411f823315062fbc56d80bd0322367402d40238006082c56782ed17a2295403080d5004608fc1198a8315b602f41e540238572013a00ec0010006090404e80c68007000c00dc0bb0386002e019821a8007000406a8003001614ec11b82788017006c0018b6101aa002c00e803300fa081c02c401d800600045b08279001608cc5948baf10e620e200dc235000209e4001400b80020354360807904062952001c0d5004e14ec5b1800b03e22d84030801b0426081c16a8a55159e000c56d8235150602f46d5400384ca000c34e401b80c203545948047003a295405e8a83047e006c59b802300720bca00ecb2900c20354377801d009f299c18d831900f60afa023c675021e2ca4030879f0fb61ddc01c8c49166e0c043d840278016009c5b04039851a0a2c5b2804f154d009e12080331652018406a810f02da299c18d819d057e18bc15980f313062a9c1478b6480172d8400080d50d821a1c52a8acf00d212b403c853b006e090c043400181aa00040058039004e2d8405d853b00f2080c0ac86ef14a9009e005800100c20354028804714ca02b401340518072322442b800b0002035419c8c6b0a4214940128a5514ca01440fa800703322b3a028c3c10a3e06a468640478016009201cc039008e00e4019800b021e17ca01cc0331652002c000806101aa2d841a380bb0402009e383878280170354095800b004e084c59440278016000400e82b90016000403080d514ce0c6c18c82bf0c5e06745a2401d81aa1bbc1208217047e08cc5678b6316c22a0c1898ada8017002c10a82ed16522954000806101aa299409e8e188017295403080d5068e002c12182411506299c05e8c9c801703545b08a5503e22d440308b63003e05ec54186e90036198402f8aa680030354124802700662d8c00082150426081c5b083470a762954567849303f90006000802514a90006013803301aa00045b080bb00c500065a88039004e00cc191806101aa1c04247857d007e002c00e8a83154e2d9405e803b0efe1c6c0fa8acf00ba19bc58d808101d21aa432d866500e22b6c11985b301ca000201dc03f16ca15f4553848f150600cc5b1828905222c6c59b805d046600ec56d402780c20354594805101362a0c0138a5503fe02f40418b290e06008c3a54083868e1e0a013c05101aa009c04f87011a5a02ec041409f804e2ca406a82010e022d82041c53b00f101465cd824916a203540f880830416085c567814714aa347c3458b9d0d42027c11a832700a1027e06a8a83017a098a041c083013708d411f840081072d44124834716c212ac0f880d51506026c1048acf1a3e2e7c373818f0105026e5b08b5101aa295400f808381322d8a040c297054609bc58d405f96a2295401c8a6500bd01861b9806101c608fc62b80a5179d018e29d820300f101860898061047e315a030c37301aa2f445b0802504122b3c0898b6315060c4c56d823318ad00ee56784eb00e2087404180d5023202f40fa803b04962d4413c877c805301845e880250c1e175403180d301b600a42ae86750aae0e5a030c3110122034c012806304660184294809f0dc6158c05484a70abe084c4c186850562026c69d80d701b602e41ff840302f2020205cc13703a102a6294809f0b1e0f9404d802500c2018c10984a70dc6157c33a846b02ae33140c2812e813f333c012409d801e21ca021c6d107ea0022007c04305a202a404f809d001e2f1c36883f501260022007c04305aa02a404f809d0ca60c7c0ce80c10172127430d80930d86003c26280090592127a060c04304320b5404e806b146a001c39640b98182176a054c57d10e5027e01f8872813b299c5c9407b8c5e384a01fc5cb02fa012c10a84e68047295409c8aa6803315242a2864d05da063400b8a9517a200566108622801309cc00c841304e6002417180d9003201bc00a81091aa5005638c8009002a0b5420a8023122d00560048073002a105420486fd130100560398009002a02a45d7807a802b01cc004803f0d36005403dc41513360af44c0403f813e097c1d7866b027a032a00ac3a704be146c329824f039e1d64353819d063a005426d8624803300241398019085622ba00cc0d90e32006405480c901f1006603d801901b209cc037800911ba319401f811111ca042c47b403f804a1c640038053004628cc0af803e80f70064139806f01b2) (q (ReplayFast.packedGroup 6 0x6603581b1021201fc2fd80951c0a274402d4017802a0bd400b8019021206c420d830100fa041422f8004803301c420b801c802f10b4180807b062a2744036401580120c04027805700060174031831500be018420d89d100b1002600380090006021c007825d0109003e21680728013000c043826104b610b440a40078a3e000e0018009000e006404840099726005c0018273008e00fc2e2800f062e005425985310012010c01889bb01e2155c4f480ed0051002600a8531008e12cc00b800f062e00fc0018c6504e62e4c2e3802b00a600e400482250762346a01cc3bf0b760fe2015c2730b8e0054298852b002e011c0078317096609cc1688c65011a00ac1b4830d05ea000c0038079004a2e4c019803880a700542988028802b005c023800f062e171401f82d10ca631941398b9300062844490806500a6329405987f1097200542e8808d00861b6c0b94053802e0b44023806500532e4c01280290006014a032c697096e32946554047802e0b4432980251726026c34b81cb002e00945c9809b05a21a5c6528003000e01e41398033195a04440378053156900e600280ef047e060a00cc42b0025005e00c80170ca60c840cf8da50c4a178200cc017004a2e4c04d40178006005c3298321033e096431b81931ac1005e0018180802b04040558a7c8007005c001800700ca0054005854509ae2a0450885ef00720064093804708d62f2200ac54500722f44328886900290196328800b0a9e022c600800b150219442a785210afe3064003853301c1005631580148007001c00180650009024e006861a803f10b40484001803e024c000409d885e004a04dc175002500a65328012803b00a400e4099805236aa021c02900850026014800880cb00a40324097805204a204ac0290b11024e0148b8c812300a435e408f8052029a044c0290e61021e01483f6810b00a43b04083805233ea040c0290e9d01fe01487b280fb00a43d7407b80521d4a03bc0290ec901d601487d480e700a43a6407180521d72036c0290ea101ae014876280cf00a43ee406380521db2030c0290e91017e014876a80bb00a43bc405b80521e9a02cc0290ee9015e014877a80a700a41dc40518a4a1aba023c533008e02d403780e0809f043c023c04f008e002c01f8245024e0c3463b819b10fa35641238e230a4a148c29080fd094e025424884e90ac61294233404f818a0c340c4810e808f118c0234035801621f40424027806a0ae40208533024e065c08783010bce013c0138979058e2152013c02700a20b1c3aa87230e4a14143f14051804e1e6444b87390e7631b2027c969058e20f201ac127006a0b4402080130a66009c036810f032e1e44518806b1a5e0c0405b807302121d54391872510aa141441e403588c2013c028803d103e004c00585250d5e00d404b8855021e0c340254051809e0104013806d002610b428f851d00a604245118031023603d4156404f804e327200ec01d0ea9010602082ed0caa002c260401f803e0ef2024c2c505820b0a023c00b07a500f601e8211000501160058088805b00b430d403b97a20bb40244039807e00bc1768ceb009100a601480908027004c048801300530704013823f01bd004e0148013024e00e4022839b008e013c180830d0075013e3fe8127110e00cc63b8093033621f40278907007603fc69782ee809f195401980930a9e1484291887d0bca112407e84a705ae17a427486a4808f001c01c8c9d04b6369a022c0390052004c0368127032e043c1808b930736048c01d86870df6001c10f8cc48077043411040398052004c01c81971b0a08cc42440398066091401bc01702d6012c075849d046601d2014c037002600a43c1825f11b200e428f8c6504e60b44470810f0e5e088201cc013005200dc3c1825f11b2319447988eb007209cc44387fd11c20aec09289e08073004c28f80298026001c01c82d7007200dc1308028807300dc13080ad0cea1dbc08787c118ca1ea45c68c490f3100de0098903000e36b2014c2d11939007620d87ba8027004c047801305da039c01981970caa05741ca8301006600ea009c03707762e34009801d00522ebc632803910a201dc418883d197e09b442a8bb7021e0c343f1803305ee14d40618b14807300a45d780131afe2e34009801d0052319406e81b9024a0af421689d70f7e278445a8bb71996178c17c80cd0009007655f80138026207c16a8873198e06bc4338037171a00a446e830112e21e644b48897175e25e4050814312c2056c634401385aa21cc43388dd0602004c4288755107a1f8c3148854802700a45d782d510e60c0446e8867006e2e341dd8013113e22cc45688a5116e0af428c864904da178c2d08b13079222c2009c029175e0b54439830111ba00dc5c683bb0026265462489868027042416a8873198e067c0ce8653057a108403980090156019c4998c43015e0264009823f10e2007201bc0290e2a08746528c9b007200dc16e80450466299a01cc4cd157e09cc46e81e2806f00a438a821d194a073c64d81d9006e1e843d48125057a10b413687bf053609cc46e86b10ede1f0435d82e0806f00a40ec8c9b194a00dc1d78039008b081c01dc10f0cea07ca01cc02903b2326c01b8715022a14c4059827305aa237401c86d70d6600ec4ca889f0c52261a01dc653024a) (ReplayFast.packedGroup 4 0x188a004c01b001200f400e8041005e000c00780a318421a1c1ca83fb02ca009a007c01d0012188a006c3950031002601e800f000e0104005803f00aa15341fd800901d6186c2be8037172a00341b386db00060c1c21d8010801301542a684d30b8a135c0498008803f01045c94007800e00760208024800f001c016801b801e00f2003c1b707f6048c00380410e1500662068026800f006c1ca83fb0082001c206802700922b9a003c041000e000a00bc02f000500561fd80be80230f6c011400f80160142004c0f709f9001e005824480070044019800302ce0022001c0070006021c00f8003000e003c12e825b0131001e00880070006012a008c00f000e004412f825b032e01e2008c0030a3e003c12e80070006065c0428086801f003c00a80070006004400b80688023003c00380030022005e02581968023003c0058015000e21f432a812718ee065c3578035033604842908011010637ea007c00f002a098440a8003085a021a007c003001e021a00ac0030d7d001e00380150006147400b825b085a020200bc0150112000c28e880b0836005c49540158012049c00a8009000e096c0018141002f0c044e882d7026600ec03440158012005400b804f00ed005e0018009002a02740278066802b00540018017060201ac00c841500e9))) (q (ReplayFast.packedGroup 2 0x1400a81b5001900560208011002a00743118009007a079c0078395004e0fec0bb4015803a188c0268041002900460048011000e002c1fd8a788023005c26380450082004400b82050a3d005e00483fb000e01040058021002e132a008c0070012007400583fb0b5d003e0048041001e02c401e400f803a) (q (ReplayFast.packedGroup 1 0x2001c01d000a003400480070082002c5c984cb0006004c01b8144800b0014020808f003e28d2006c00f001200740088623008200f40f3809707f6) (ReplayFast.packedGroup 0 0x307f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19353 : (runProg 6 (evenMask 217) (s19353,get4 s19353 0) p19353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h34 h44 h48 h76 h82 h86 h88 h90 h96 h100 h102 h108
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s19353 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4930 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z988,Z5860,Z988,Z988⟩,(R Z2237 u108 108),Z3196⟩,⟨⟨Z244,(R Z5054 u76 76),Z244,Z244⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6993 u34 34),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u113 Z2527 113),Z3463⟩,⟨⟨Z455,(R Z5271 u100 100),Z455,Z455⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z7527 u34 34) u88 88),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,Z2753,Z3861⟩,⟨⟨Z715,(R Z5566 u90 90),Z715,Z715⟩,⟨(R Z2002 u47 47),Z7832,(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z2994,Z4772⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,(R Z6721 u34 34),Z1038,Z1038⟩,(R u48 (R u44 Z2255 44) 48),Z3228⟩,⟨⟨(R u15 Z309 15),(R Z5118 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,Z7121,Z1366,Z1366⟩,(R u113 Z2573 113),Z3547⟩,⟨⟨(R Z510 u90 90),(R Z5418 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z7596 u34 34),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,(R u127 Z2834 127),(R (R Z4067 u76 76) u90 90)⟩,⟨⟨(R u79 Z746 79),(R (R Z5663 u100 100) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2040,(R u63 Z3037 63),(R Z4828 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4994 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z6807,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,Z2344,(R u63 Z3266 63)⟩,⟨⟨Z369,(R Z5164 u102 102),Z369,Z369⟩,⟨Z1402,(R Z7308 u88 88),Z1402,Z1402⟩,(R u113 Z2635 113),Z3595⟩,⟨⟨Z618,(R Z5467 u100 100),Z618,Z618⟩,⟨(R Z1814 u100 100),Z7714,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2886,(R Z4584 u100 100)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5756 u100 100) u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,Z2112,Z3099,(R Z4867 u100 100)⟩⟩,⟨⟨⟨Z173,(R (R Z5027 u76 76) u102 102),Z173,Z173⟩,⟨Z1201,Z6865,Z1201,Z1201⟩,Z2380,Z3357⟩,⟨⟨(R Z404 u88 88),(R (R Z5225 u90 90) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1471,Z7470,Z1471,Z1471⟩,Z2695,Z3765⟩,⟨⟨Z689,(R (R Z5511 u90 90) u100 100),Z689,Z689⟩,⟨(R Z1918 u102 102),(R Z7751 u34 34),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u113 Z2943 113),(R Z4748 u76 76)⟩,⟨⟨Z960,(R Z5794 u102 102),Z960,Z960⟩,(R u44 Z2149 44),(R u63 Z3127 63),(R Z4906 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4936 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z999 82),Z6076,(R u82 Z999 82),(R u82 Z999 82)⟩,(R u48 (R u44 Z2243 44) 48),Z3208⟩,⟨⟨(R Z270 u22 22),(R Z5064 u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1298,(R Z6999 u34 34),Z1298,Z1298⟩,(R u113 Z2532 113),Z3500⟩,⟨⟨Z471,(R Z5277 u102 102),Z471,Z471⟩,⟨(R u86 Z1535 86),(R Z7536 u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u86 Z2783 86),Z3874⟩,⟨⟨Z720,(R Z5589 u102 102),Z720,Z720⟩,Z2022,Z3005,Z4777⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4976 u76 76) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1052 86),Z6744,(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R u48 (R u44 Z2259 44) 48),(R u63 Z3241 63)⟩,⟨⟨(R u79 Z334 79),Z5136,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,(R Z7131 u34 34),Z1375,Z1375⟩,(R u113 (R u82 Z2577 82) 113),Z3560⟩,⟨⟨(R u15 Z529 15),(R Z5424 u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7645 u34 34),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2846 127),(R (R Z4085 u76 76) u102 102)⟩,⟨⟨(R u79 Z751 79),(R Z5671 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2046,(R u127 Z3051 127),(R Z4839 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5000 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,Z6826,Z1129,Z1129⟩,(R u48 Z2349 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z377,Z5175,Z377,Z377⟩,⟨Z1409,Z7340,Z1409,Z1409⟩,Z2664,Z3620⟩,⟨⟨(R u79 Z645 79),(R Z5474 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1824,Z7727,Z1824,Z1824⟩,Z2897,(R Z4733 u76 76)⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5765 u100 100),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,Z2125,Z3110,(R Z4874 u102 102)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5034 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1208 u22 22) u32 32),Z6881,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,(R Z2397 u112 112),Z3395⟩,⟨⟨(R u1 Z414 1),(R Z5234 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1491,(R Z7509 u88 88),Z1491,Z1491⟩,(R Z2699 u100 100),Z3799⟩,⟨⟨Z693,(R (R Z5522 u90 90) u100 100),Z693,Z693⟩,⟨Z1923,(R Z7756 u34 34),Z1923,Z1923⟩,(R u113 Z2953 113),(R Z4754 u90 90)⟩,⟨⟨(R Z965 u81 81),(R Z5801 u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,Z2172,(R u127 Z3152 127),(R Z4914 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4957 u76 76) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1006,(R Z6556 u34 34),Z1006,Z1006⟩,(R u48 (R u44 Z2247 44) 48),Z3215⟩,⟨⟨(R u86 Z276 86),(R Z5093 u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1307,(R Z7058 u34 34),Z1307,Z1307⟩,(R u113 (R Z2540 u81 81) 113),Z3521⟩,⟨⟨Z478,(R Z5282 u102 102),Z478,Z478⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7565 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u86 Z2794 86),Z3879⟩,⟨⟨(R u15 Z727 15),(R Z5614 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2028,(R Z3015 u90 90),(R Z4803 u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4981 u76 76) u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1075 u81 81),(R Z6794 u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2326,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z344 79),(R Z5151 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1389 u95 95),(R Z7136 u34 34),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u49 Z2610 49),Z3574⟩,⟨⟨(R u79 Z555 79),Z5436,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z7670,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u127 Z2852 127),(R Z4096 u76 76)⟩,⟨⟨(R u15 Z759 15),Z5691,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2066,(R u127 Z3062 127),Z4846⟩⟩,⟨⟨⟨Z141,(R (R Z5018 u76 76) u100 100),Z141,Z141⟩,⟨Z1155,(R Z6839 u34 34),Z1155,Z1155⟩,(R u48 Z2359 48),(R u127 Z3295 127)⟩,⟨⟨Z383,Z5185,Z383,Z383⟩,⟨(R u96 Z1427 96),(R Z7359 u34 34),(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2670,Z3756⟩,⟨⟨(R u79 Z656 79),Z5486,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1828,(R Z7734 u34 34),Z1828,Z1828⟩,(R Z2908 u88 88),(R Z4738 u76 76)⟩,⟨⟨Z922,(R Z5772 u100 100),Z922,Z922⟩,Z2135,Z3119,Z4887⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5039 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1260,(R Z6922 u34 34),Z1260,Z1260⟩,(R u127 (R u79 Z2446 79) 127),Z3418⟩,⟨⟨(R u65 Z437 65),Z5245,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1497 u95 95),(R Z7518 u88 88),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2731 113),Z3829⟩,⟨⟨Z702,(R (R Z5543 u90 90) u100 100),Z702,Z702⟩,⟨Z1932,(R Z7764 u34 34),Z1932,Z1932⟩,Z2961,(R Z4759 u102 102)⟩,⟨⟨Z970,(R Z5814 u102 102),Z970,Z970⟩,(R Z2184 u108 108),(R u127 Z3163 127),(R Z4919 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4965 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1016,Z6624,Z1016,Z1016⟩,(R u44 Z2251 44),Z3224⟩,⟨⟨(R u86 Z290 86),(R (R Z5106 u90 90) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1343,(R Z7097 u34 34),Z1343,Z1343⟩,(R u113 Z2569 113),Z3540⟩,⟨⟨Z503,Z5297,Z503,Z503⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z7588 u34 34),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,(R u63 Z2814 63),Z3886⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5623 u102 102),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,Z2034,(R u63 Z3024 63),(R (R Z4816 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4988 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1110 86),(R Z6799 u88 88),(R u86 Z1110 86),(R u86 Z1110 86)⟩,Z2330,(R u127 Z3257 127)⟩,⟨⟨Z356,(R Z5158 u102 102),Z356,Z356⟩,⟨Z1394,Z7157,Z1394,Z1394⟩,(R u113 Z2624 113),Z3589⟩,⟨⟨Z579,Z5447,Z579,Z579⟩,⟨Z1789,(R Z7693 u34 34),Z1789,Z1789⟩,Z2875,(R (R Z4381 u90 90) u100 100)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5707,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,(R (R Z2080 u102 102) u112 112),Z3086,(R Z4861 u100 100)⟩⟩,⟨⟨⟨Z161,(R (R Z5022 u76 76) u102 102),Z161,Z161⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z6844 u34 34),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R u48 Z2363 48),Z3318⟩,⟨⟨Z394,(R Z5212 u100 100),Z394,Z394⟩,⟨Z1447,(R Z7434 u34 34),Z1447,Z1447⟩,Z2686,Z3761⟩,⟨⟨(R u79 Z660 79),Z5497,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u44 Z1838 44),(R Z7745 u34 34),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u49 Z2920 49),(R Z4743 u76 76)⟩,⟨⟨Z948,(R Z5787 u100 100),Z948,Z948⟩,(R u44 Z2140 44),(R Z3123 u108 108),Z4901⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5045 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1280,(R Z6972 u34 34),Z1280,Z1280⟩,(R u49 Z2514 49),Z3454⟩,⟨⟨(R u65 Z447 65),Z5255,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1507,(R (R Z7522 u34 34) u88 88),Z1507,Z1507⟩,(R u113 Z2743 113),Z3842⟩,⟨⟨Z708,(R (R Z5550 u90 90) u100 100),Z708,Z708⟩,⟨Z1939,(R Z7768 u34 34),Z1939,Z1939⟩,Z2984,Z4766⟩,⟨⟨Z978,Z5840,Z978,Z978⟩,(R Z2188 u108 108),Z3175,(R Z4924 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4931 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z989,Z5862,Z989,Z989⟩,(R Z2238 u108 108),Z3200⟩,⟨⟨Z247,(R Z5056 u76 76),Z247,Z247⟩,⟨Z1289,(R Z6994 u34 34),Z1289,Z1289⟩,(R u113 Z2528 113),Z3465⟩,⟨⟨Z460,(R Z5274 u100 100),Z460,Z460⟩,⟨(R u96 Z1529 96),(R (R Z7528 u34 34) u88 88),(R u96 Z1529 96),(R u96 Z1529 96)⟩,Z2767,Z3866⟩,⟨⟨Z716,(R Z5569 u90 90),Z716,Z716⟩,⟨Z2004,Z7839,Z2004,Z2004⟩,Z2997,(R Z4774 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4971 u76 76) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),(R Z6734 u88 88),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u44 Z2256 44),Z3229⟩,⟨⟨(R u15 Z320 15),Z5125,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,(R Z7128 u34 34),Z1369,Z1369⟩,(R u113 (R u82 Z2574 82) 113),Z3551⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5419 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7614,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2837 127),(R (R Z4081 u76 76) u100 100)⟩,⟨⟨(R u79 Z747 79),(R Z5665 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u48 Z2041 48),(R u127 Z3045 127),(R Z4829 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4995 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z6808 u34 34),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,Z2345,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z370,Z5170,Z370,Z370⟩,⟨Z1403,(R (R Z7310 u34 34) u88 88),Z1403,Z1403⟩,(R u113 Z2636 113),Z3596⟩,⟨⟨(R u15 Z621 15),(R Z5470 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1815 u100 100),Z7715,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2888,(R Z4613 u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5758 u100 100) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2113,Z3101,(R Z4868 u102 102)⟩⟩,⟨⟨⟨Z179,(R (R Z5028 u76 76) u102 102),Z179,Z179⟩,⟨(R (R Z1203 u22 22) u32 32),Z6866,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,Z2381,Z3372⟩,⟨⟨(R Z405 u88 88),(R (R Z5226 u90 90) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1478,(R Z7489 u88 88),Z1478,Z1478⟩,(R Z2696 u100 100),Z3769⟩,⟨⟨Z690,(R Z5514 u90 90),Z690,Z690⟩,⟨(R Z1919 u102 102),(R Z7752 u34 34),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u113 Z2946 113),(R Z4749 u76 76)⟩,⟨⟨Z961,(R Z5795 u102 102),Z961,Z961⟩,(R u44 Z2152 44),(R u63 Z3128 63),(R (R Z4911 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4952 u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z1000 82),Z6096,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u44 Z2244 44),Z3209⟩,⟨⟨(R Z271 u22 22),Z5066,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1300,(R Z7000 u34 34),Z1300,Z1300⟩,(R u113 Z2534 113),Z3501⟩,⟨⟨Z472,(R Z5278 u102 102),Z472,Z472⟩,⟨(R u96 (R u86 Z1540 86) 96),(R Z7548 u88 88),(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,(R u86 Z2788 86),Z3875⟩,⟨⟨Z721,Z5591,Z721,Z721⟩,Z2024,Z3008,Z4782⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4977 u76 76) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1053 86),Z6767,(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u48 (R u44 Z2260 44) 48),(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z5148 u100 100) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1376,(R Z7133 u34 34),Z1376,Z1376⟩,(R u49 Z2597 49),Z3563⟩,⟨⟨(R u15 Z531 15),(R Z5425 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7649 u34 34),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2847 127),(R (R Z4087 u76 76) u102 102)⟩,⟨⟨(R u79 Z755 79),(R Z5677 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u48 Z2047 48),(R u127 Z3056 127),(R Z4840 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5012 u76 76) u100 100) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1130,(R Z6829 u34 34),Z1130,Z1130⟩,(R u48 Z2350 48),(R u127 Z3291 127)⟩,⟨⟨Z378,Z5176,Z378,Z378⟩,⟨Z1410,(R Z7343 u34 34),Z1410,Z1410⟩,Z2665,Z3642⟩,⟨⟨(R u79 Z646 79),(R Z5478 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1825,Z7730,Z1825,Z1825⟩,Z2899,(R Z4734 u76 76)⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z5768 u100 100),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,Z2128,Z3112,(R Z4875 u102 102)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5035 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1235,(R Z6891 u34 34),Z1235,Z1235⟩,(R (R Z2398 u102 102) u112 112),Z3397⟩,⟨⟨(R u1 Z415 1),(R Z5237 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1494 u95 95),(R Z7511 u88 88),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u49 Z2707 49),Z3800⟩,⟨⟨Z694,(R (R Z5523 u90 90) u102 102),Z694,Z694⟩,⟨Z1926,(R Z7757 u34 34),Z1926,Z1926⟩,(R u113 Z2955 113),Z4755⟩,⟨⟨(R Z966 u81 81),(R Z5805 u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,Z2179,(R u127 Z3153 127),(R Z4915 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4959 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1010 82),(R Z6557 u34 34),(R u82 Z1010 82),(R u82 Z1010 82)⟩,(R u48 (R u44 Z2248 44) 48),Z3216⟩,⟨⟨(R u86 Z281 86),Z5095,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1310 u18 18),(R Z7083 u88 88),(R Z1310 u18 18),(R Z1310 u18 18)⟩,(R u49 Z2542 49),Z3524⟩,⟨⟨Z483,(R Z5283 u102 102),Z483,Z483⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7571,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u86 Z2797 86),Z3880⟩,⟨⟨(R u15 Z731 15),(R Z5615 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2029,(R Z3016 u90 90),(R Z4804 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4982 u76 76) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z6795 u88 88),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,Z2327,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z346 79),(R Z5154 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1390 u95 95),Z7154,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2621 113),Z3575⟩,⟨⟨(R u79 Z556 79),Z5441,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7671,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2859,(R Z4100 u76 76)⟩,⟨⟨(R u15 Z760 15),Z5692,(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R (R Z2077 u100 100) u102 102) u112 112),(R u127 Z3063 127),Z4847⟩⟩,⟨⟨⟨Z158,(R (R Z5019 u76 76) u100 100),Z158,Z158⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z6840 u34 34),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u48 Z2360 48),(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z386,Z5186,Z386,Z386⟩,⟨Z1429,(R Z7360 u34 34),Z1429,Z1429⟩,Z2678,Z3758⟩,⟨⟨(R u79 Z657 79),Z5488,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u44 Z1835 44),(R Z7738 u34 34),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R Z2909 u88 88),(R Z4739 u76 76)⟩,⟨⟨Z938,(R Z5773 u100 100),Z938,Z938⟩,Z2136,(R Z3120 u108 108),Z4888⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5040 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,Z6939,Z1273,Z1273⟩,(R u127 (R u79 Z2447 79) 127),Z3434⟩,⟨⟨(R u65 Z440 65),(R Z5248 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1499 u95 95),(R Z7519 u88 88),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2732 113),Z3830⟩,⟨⟨Z703,(R (R Z5544 u90 90) u100 100),Z703,Z703⟩,⟨Z1933,(R Z7765 u34 34),Z1933,Z1933⟩,Z2977,Z4761⟩,⟨⟨Z975,(R Z5815 u102 102),Z975,Z975⟩,(R Z2185 u108 108),(R u127 Z3164 127),(R Z4920 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4966 u76 76) u90 90),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1021 u88 88),Z6648,(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R u44 Z2252 44),Z3225⟩,⟨⟨(R Z295 u102 102),(R Z5112 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1362,Z7100,Z1362,Z1362⟩,(R u113 Z2570 113),Z3542⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5301,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z7590 u34 34),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,(R u63 Z2815 63),(R Z3993 u90 90)⟩,⟨⟨(R u79 Z742 79),Z5632,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u48 Z2035 48),(R u63 Z3025 63),(R (R Z4817 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4989 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1111 86),(R Z6802 u88 88),(R u86 Z1111 86),(R u86 Z1111 86)⟩,Z2338,(R u127 Z3260 127)⟩,⟨⟨Z359,(R Z5160 u102 102),Z359,Z359⟩,⟨Z1396,Z7159,Z1396,Z1396⟩,(R u113 Z2632 113),Z3591⟩,⟨⟨(R u44 Z580 44),Z5452,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1808,(R Z7694 u34 34),Z1808,Z1808⟩,Z2878,(R (R Z4383 u90 90) u100 100)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z5753 u100 100) u102 102),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,(R (R Z2081 u100 100) u112 112),(R u44 Z3087 44),(R Z4862 u100 100)⟩⟩,⟨⟨⟨Z162,(R (R Z5023 u76 76) u102 102),Z162,Z162⟩,⟨Z1188,(R Z6845 u34 34),Z1188,Z1188⟩,(R u48 Z2364 48),Z3325⟩,⟨⟨Z397,(R Z5213 u102 102),Z397,Z397⟩,⟨Z1452,(R Z7446 u34 34),Z1452,Z1452⟩,Z2688,Z3762⟩,⟨⟨Z669,Z5498,Z669,Z669⟩,⟨Z1871,(R Z7746 u34 34),Z1871,Z1871⟩,(R u49 Z2921 49),(R Z4744 u76 76)⟩,⟨⟨Z950,(R Z5788 u100 100),Z950,Z950⟩,Z2142,Z3124,Z4902⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5046 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6975,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u49 Z2524 49),Z3456⟩,⟨⟨(R u65 Z449 65),(R (R Z5268 u100 100) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,(R (R Z7523 u34 34) u88 88),Z1510,Z1510⟩,(R u113 Z2744 113),Z3848⟩,⟨⟨Z709,(R (R Z5552 u90 90) u102 102),Z709,Z709⟩,⟨Z1940,Z7828,Z1940,Z1940⟩,Z2989,Z4767⟩,⟨⟨Z979,Z5841,Z979,Z979⟩,Z2189,Z3177,(R Z4925 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4934 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z990,(R Z6064 u34 34),Z990,Z990⟩,(R Z2240 u108 108),Z3201⟩,⟨⟨Z262,(R Z5059 u90 90),Z262,Z262⟩,⟨Z1294,(R Z6997 u34 34),Z1294,Z1294⟩,(R u113 Z2530 113),Z3467⟩,⟨⟨Z462,(R Z5275 u100 100),Z462,Z462⟩,⟨(R u96 Z1530 96),(R (R Z7529 u34 34) u88 88),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R Z2776 u22 22),Z3868⟩,⟨⟨Z718,(R Z5571 u90 90),Z718,Z718⟩,Z2006,Z3002,(R Z4775 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4972 u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1048 u22 22),(R Z6738 u34 34),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u44 Z2257 44),(R u63 Z3233 63)⟩,⟨⟨(R u79 Z328 79),(R Z5128 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,(R Z7129 u34 34),Z1370,Z1370⟩,(R u113 Z2575 113),Z3553⟩,⟨⟨(R u15 Z518 15),(R (R Z5421 u90 90) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7617,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2840 127),(R (R Z4083 u76 76) u100 100)⟩,⟨⟨(R u79 Z748 79),(R Z5669 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u48 Z2044 48),(R u127 Z3049 127),Z4831⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4996 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1122 86),(R Z6819 u34 34),(R u86 Z1122 86),(R u86 Z1122 86)⟩,Z2347,(R u63 Z3269 63)⟩,⟨⟨Z372,Z5172,Z372,Z372⟩,⟨Z1404,Z7320,Z1404,Z1404⟩,Z2645,Z3598⟩,⟨⟨(R u15 Z622 15),(R Z5471 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,Z7716,Z1817,Z1817⟩,Z2891,(R Z4615 u102 102)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5759 u100 100) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2115,Z3106,(R Z4869 u102 102)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5029 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1204 u22 22) u32 32),Z6867,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,(R (R Z2395 u102 102) u112 112),Z3378⟩,⟨⟨(R u1 Z408 1),(R Z5228 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1479,(R Z7497 u88 88),Z1479,Z1479⟩,(R Z2697 u100 100),Z3774⟩,⟨⟨Z691,(R Z5515 u90 90),Z691,Z691⟩,⟨(R Z1920 u102 102),(R Z7753 u34 34),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u113 Z2947 113),(R Z4750 u76 76)⟩,⟨⟨Z963,(R Z5799 u102 102),Z963,Z963⟩,Z2168,(R u63 Z3140 63),(R (R Z4912 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4953 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R Z6540 u34 34),Z1004,Z1004⟩,(R u44 Z2245 44),Z3210⟩,⟨⟨(R Z273 u22 22),(R Z5088 u90 90),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1301,Z7018,Z1301,Z1301⟩,(R u113 Z2535 113),Z3517⟩,⟨⟨Z475,(R Z5279 u102 102),Z475,Z475⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z7551 u88 88),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,Z2790,Z3876⟩,⟨⟨Z722,(R (R Z5608 u100 100) u102 102),Z722,Z722⟩,Z2025,(R Z3013 u90 90),Z4783⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4978 u76 76) u90 90),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u86 Z1057 86),(R Z6769 u34 34),(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u48 (R u44 Z2261 44) 48),(R u127 Z3248 127)⟩,⟨⟨(R u79 Z340 79),(R Z5149 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,(R Z7134 u34 34),Z1382,Z1382⟩,(R u49 Z2598 49),Z3566⟩,⟨⟨(R u79 Z550 79),(R Z5428 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7650 u34 34),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2849 127),(R Z4093 u76 76)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5678 u102 102),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,(R u48 Z2048 48),(R u127 Z3057 127),Z4842⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5014 u76 76) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1153,Z6832,Z1153,Z1153⟩,(R u48 Z2351 48),(R u127 Z3292 127)⟩,⟨⟨Z379,Z5177,Z379,Z379⟩,⟨Z1414,(R Z7354 u34 34),Z1414,Z1414⟩,Z2666,Z3680⟩,⟨⟨(R u79 Z647 79),(R Z5479 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u44 Z1826 44),Z7731,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2902,(R Z4736 u76 76)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5769 u100 100),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,Z2133,Z3115,Z4881⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5036 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1236,Z6894,Z1236,Z1236⟩,(R (R Z2400 u102 102) u112 112),Z3399⟩,⟨⟨(R u1 Z426 1),(R Z5238 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1495 u95 95),(R (R Z7512 u34 34) u88 88),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u49 Z2719 49),Z3810⟩,⟨⟨Z695,(R Z5525 u90 90),Z695,Z695⟩,⟨Z1927,(R Z7758 u34 34),Z1927,Z1927⟩,(R u113 Z2956 113),Z4756⟩,⟨⟨(R Z967 u81 81),(R Z5808 u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,Z2181,(R u127 Z3154 127),(R Z4916 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4963 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1011 82),(R Z6564 u34 34),(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R u48 (R u44 Z2249 44) 48),Z3221⟩,⟨⟨(R u86 Z285 86),Z5100,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1311,(R (R Z7085 u34 34) u88 88),Z1311,Z1311⟩,(R u49 Z2546 49),Z3525⟩,⟨⟨Z484,(R Z5284 u102 102),Z484,Z484⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7581,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2800 u102 102),Z3881⟩,⟨⟨(R u15 Z732 15),(R Z5616 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2030,(R Z3017 u90 90),Z4811⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4984 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z6796 u34 34) u88 88),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,Z2328,(R u127 Z3253 127)⟩,⟨⟨Z349,(R Z5155 u100 100),Z349,Z349⟩,⟨(R Z1392 u95 95),Z7155,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2622 113),Z3578⟩,⟨⟨(R u79 Z557 79),(R Z5444 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1763 u102 102),(R Z7689 u34 34),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2871,(R Z4116 u76 76)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5696,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R (R (R Z2078 u100 100) u102 102) u112 112),Z3071,(R (R Z4859 u100 100) u102 102)⟩⟩,⟨⟨⟨Z159,(R (R Z5020 u76 76) u100 100),Z159,Z159⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z6841 u34 34),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u48 Z2361 48),(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z390,Z5192,Z390,Z390⟩,⟨(R u96 Z1438 96),Z7379,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2680,Z3759⟩,⟨⟨(R u79 Z658 79),Z5492,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u44 Z1836 44),(R Z7741 u34 34),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2910 u88 88),(R (R Z4741 u76 76) u100 100)⟩,⟨⟨Z940,(R Z5777 u100 100),Z940,Z940⟩,(R u44 Z2137 44),(R Z3121 u108 108),Z4892⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5041 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1274,(R Z6948 u88 88),Z1274,Z1274⟩,(R u48 (R u44 Z2466 44) 48),Z3451⟩,⟨⟨(R u65 Z441 65),(R Z5249 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,(R Z7520 u88 88),Z1500,Z1500⟩,(R u113 Z2738 113),Z3831⟩,⟨⟨Z704,(R (R Z5548 u90 90) u100 100),Z704,Z704⟩,⟨Z1934,(R Z7766 u34 34),Z1934,Z1934⟩,Z2978,Z4762⟩,⟨⟨Z976,(R Z5816 u102 102),Z976,Z976⟩,(R Z2186 u108 108),(R u127 Z3165 127),(R Z4922 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4967 u76 76) u90 90),Z35,Z35⟩,⟨Z1023,(R Z6717 u88 88),Z1023,Z1023⟩,(R u48 (R u44 Z2253 44) 48),Z3226⟩,⟨⟨(R u15 Z305 15),(R Z5114 u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1363,(R Z7108 u34 34),Z1363,Z1363⟩,(R u113 (R u82 Z2571 82) 113),Z3545⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5306,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z7594 u34 34),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,(R u63 Z2824 63),Z4044⟩,⟨⟨(R u79 Z743 79),Z5650,(R u79 Z743 79),(R u79 Z743 79)⟩,(R u48 Z2038 48),(R u63 Z3031 63),(R Z4819 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4992 u76 76) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1112 86),(R Z6803 u88 88),(R u86 Z1112 86),(R u86 Z1112 86)⟩,Z2340,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z365,(R Z5162 u102 102),Z365,Z365⟩,⟨Z1397,Z7167,Z1397,Z1397⟩,(R u113 Z2633 113),Z3593⟩,⟨⟨(R u44 Z585 44),(R (R Z5464 u100 100) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1812 u100 100),(R Z7695 u34 34),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2883,(R Z4395 u90 90)⟩,⟨⟨(R u79 Z786 79),(R (R Z5754 u100 100) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,(R (R (R Z2082 u100 100) u102 102) u112 112),(R u44 Z3091 44),(R Z4865 u100 100)⟩⟩,⟨⟨⟨Z164,(R (R Z5024 u76 76) u102 102),Z164,Z164⟩,⟨Z1189,(R Z6846 u34 34),Z1189,Z1189⟩,Z2365,Z3327⟩,⟨⟨(R Z400 u88 88),Z5220,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1469,(R Z7450 u34 34),Z1469,Z1469⟩,Z2691,Z3763⟩,⟨⟨Z671,Z5506,Z671,Z671⟩,⟨Z1873,(R Z7747 u34 34),Z1873,Z1873⟩,(R u49 Z2932 49),(R Z4745 u76 76)⟩,⟨⟨Z951,(R Z5789 u102 102),Z951,Z951⟩,Z2146,(R u63 Z3125 63),Z4903⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5049 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6978,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 Z2525 113),Z3458⟩,⟨⟨(R u65 Z450 65),(R Z5269 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1519,(R (R Z7524 u34 34) u88 88),Z1519,Z1519⟩,(R u113 Z2745 113),Z3854⟩,⟨⟨Z712,(R (R Z5556 u90 90) u102 102),Z712,Z712⟩,⟨Z1944,Z7829,Z1944,Z1944⟩,Z2990,Z4769⟩,⟨⟨Z980,Z5846,Z980,Z980⟩,Z2229,Z3185,(R (R Z4927 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4935 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z998 82),Z6072,(R u82 Z998 82),(R u82 Z998 82)⟩,Z2241,Z3203⟩,⟨⟨(R Z268 u22 22),(R Z5063 u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1295,(R Z6998 u34 34),Z1295,Z1295⟩,(R u113 Z2531 113),Z3498⟩,⟨⟨Z470,(R Z5276 u100 100),Z470,Z470⟩,⟨(R u86 Z1534 86),(R (R Z7530 u34 34) u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2781,Z3873⟩,⟨⟨Z719,(R Z5588 u100 100),Z719,Z719⟩,Z2009,Z3003,Z4776⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4973 u76 76) u90 90),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u86 Z1051 86),Z6741,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u44 Z2258 44),(R u63 Z3237 63)⟩,⟨⟨(R u79 Z331 79),(R Z5129 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,(R Z7130 u34 34),Z1371,Z1371⟩,(R u113 (R u82 Z2576 82) 113),Z3557⟩,⟨⟨(R u15 Z524 15),(R (R Z5422 u90 90) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7644 u34 34),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2841 127),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u79 Z750 79),(R Z5670 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u48 Z2045 48),(R u127 Z3050 127),Z4836⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4997 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z6822,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,Z2348,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z375,Z5173,Z375,Z375⟩,⟨Z1408,(R Z7333 u34 34),Z1408,Z1408⟩,Z2647,Z3613⟩,⟨⟨(R u15 Z634 15),(R Z5472 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u44 Z1823 44),Z7717,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2896,Z4688⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5760 u100 100) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2116,Z3108,(R Z4873 u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5031 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1205 u22 22),Z6868,(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R (R Z2396 u102 102) u112 112),Z3392⟩,⟨⟨(R u1 Z411 1),(R Z5232 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1480,(R (R Z7502 u34 34) u88 88),Z1480,Z1480⟩,(R Z2698 u100 100),Z3793⟩,⟨⟨Z692,(R Z5518 u90 90),Z692,Z692⟩,⟨(R Z1922 u102 102),(R Z7755 u34 34),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u113 Z2952 113),Z4751⟩,⟨⟨(R Z964 u81 81),(R Z5800 u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,Z2169,(R u127 Z3151 127),(R Z4913 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4956 u76 76) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,(R Z6544 u34 34),Z1005,Z1005⟩,(R u44 Z2246 44),Z3211⟩,⟨⟨Z275,(R Z5092 u100 100),Z275,Z275⟩,⟨Z1304,(R Z7054 u88 88),Z1304,Z1304⟩,(R u113 Z2537 113),Z3519⟩,⟨⟨Z476,(R Z5280 u102 102),Z476,Z476⟩,⟨(R u96 Z1542 96),(R Z7563 u88 88),(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u86 Z2792 86),Z3878⟩,⟨⟨Z723,(R Z5610 u100 100),Z723,Z723⟩,Z2027,(R Z3014 u90 90),(R Z4799 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4979 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1058 86),(R Z6783 u34 34),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u44 Z2262 44),(R u127 Z3249 127)⟩,⟨⟨(R u79 Z343 79),(R Z5150 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1388 u95 95),(R Z7135 u34 34),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u49 Z2609 49),Z3572⟩,⟨⟨(R u79 Z551 79),(R Z5434 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z7653,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u127 Z2850 127),(R Z4095 u76 76)⟩,⟨⟨Z758,(R Z5679 u102 102),Z758,Z758⟩,(R u48 Z2050 48),(R u127 Z3061 127),Z4843⟩⟩,⟨⟨⟨Z139,(R (R Z5015 u76 76) u100 100),Z139,Z139⟩,⟨Z1154,Z6835,Z1154,Z1154⟩,(R u48 Z2352 48),(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z380,Z5181,Z380,Z380⟩,⟨(R u96 Z1425 96),(R Z7355 u34 34),(R u96 Z1425 96),(R u96 Z1425 96)⟩,Z2667,Z3684⟩,⟨⟨(R u79 Z648 79),(R Z5480 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u44 Z1827 44),(R Z7733 u34 34),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2907 u88 88),(R (R Z4737 u76 76) u90 90)⟩,⟨⟨Z917,(R Z5771 u100 100),Z917,Z917⟩,Z2134,(R Z3118 u108 108),Z4883⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5037 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1259,Z6897,Z1259,Z1259⟩,(R u127 (R u79 Z2443 79) 127),Z3412⟩,⟨⟨(R u65 Z434 65),Z5240,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1496 u95 95),(R Z7515 u88 88),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2727 113),Z3826⟩,⟨⟨Z697,(R (R (R Z5542 u90 90) u100 100) u102 102),Z697,Z697⟩,⟨Z1928,(R Z7763 u34 34),Z1928,Z1928⟩,(R u113 Z2958 113),(R Z4758 u100 100)⟩,⟨⟨(R Z969 u81 81),(R Z5810 u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,(R Z2183 u108 108),(R u127 Z3162 127),(R Z4918 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4964 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1012 82),Z6604,(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R u44 Z2250 44),Z3222⟩,⟨⟨(R u86 Z287 86),(R (R Z5105 u90 90) u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1341,(R Z7091 u88 88),Z1341,Z1341⟩,(R u113 Z2568 113),Z3536⟩,⟨⟨Z492,Z5292,Z492,Z492⟩,⟨(R u96 Z1644 96),Z7585,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2806,Z3884⟩,⟨⟨(R u15 Z735 15),(R Z5622 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u48 Z2032 48),Z3018,(R Z4813 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4985 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z6797 u88 88),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,Z2329,(R u127 Z3254 127)⟩,⟨⟨Z353,(R Z5156 u100 100),Z353,Z353⟩,⟨(R Z1393 u95 95),Z7156,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u113 Z2623 113),Z3579⟩,⟨⟨(R Z562 u76 76),(R Z5445 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1765,(R Z7690 u34 34),Z1765,Z1765⟩,Z2872,Z4184⟩,⟨⟨(R u15 Z763 15),Z5700,(R u15 Z763 15),(R u15 Z763 15)⟩,(R (R Z2079 u100 100) u102 102),(R u44 Z3085 44),(R Z4860 u100 100)⟩⟩,⟨⟨⟨Z160,(R (R Z5021 u76 76) u102 102),Z160,Z160⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z6842 u34 34),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u48 Z2362 48),Z3317⟩,⟨⟨Z392,(R Z5208 u90 90),Z392,Z392⟩,⟨(R (R Z1444 u76 76) u90 90),Z7411,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,Z2684,Z3760⟩,⟨⟨(R u79 Z659 79),Z5493,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1837,(R Z7744 u34 34),Z1837,Z1837⟩,(R Z2911 u88 88),(R (R Z4742 u76 76) u102 102)⟩,⟨⟨Z941,(R Z5786 u100 100),Z941,Z941⟩,(R u44 Z2139 44),(R Z3122 u108 108),Z4896⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5044 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1277,(R (R Z6949 u34 34) u88 88),Z1277,Z1277⟩,(R u48 (R Z2478 u47 47) 48),Z3452⟩,⟨⟨(R u65 Z446 65),Z5251,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1506,(R Z7521 u88 88),Z1506,Z1506⟩,(R u113 Z2739 113),Z3832⟩,⟨⟨Z706,(R (R Z5549 u90 90) u100 100),Z706,Z706⟩,⟨Z1938,(R Z7767 u34 34),Z1938,Z1938⟩,Z2981,Z4765⟩,⟨⟨Z977,Z5837,Z977,Z977⟩,Z2187,(R u127 Z3166 127),(R (R Z4923 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1037,Z6720,Z1037,Z1037⟩,(R u48 (R u44 Z2254 44) 48),Z3227⟩,⟨⟨(R u15 Z308 15),(R Z5117 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R Z7118 u34 34),Z1364,Z1364⟩,(R u113 Z2572 113),Z3546⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5310,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R Z7595 u34 34),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,(R u63 Z2826 63),(R (R Z4065 u76 76) u90 90)⟩,⟨⟨(R u79 Z744 79),Z5652,(R u79 Z744 79),(R u79 Z744 79)⟩,(R u48 Z2039 48),(R u63 Z3036 63),(R Z4823 u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4993 u76 76) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z6804 u88 88),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,Z2343,(R u63 Z3265 63)⟩,⟨⟨Z366,(R Z5163 u102 102),Z366,Z366⟩,⟨Z1398,Z7170,Z1398,Z1398⟩,(R u113 Z2634 113),Z3594⟩,⟨⟨Z586,(R Z5466 u100 100),Z586,Z586⟩,⟨(R Z1813 u100 100),(R Z7696 u34 34),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2884,(R Z4568 u100 100)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z5755 u100 100) u102 102),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,Z2110,Z3093,(R Z4866 u100 100)⟩⟩,⟨⟨⟨Z165,(R (R Z5026 u76 76) u102 102),Z165,Z165⟩,⟨Z1192,(R Z6847 u34 34),Z1192,Z1192⟩,Z2368,Z3351⟩,⟨⟨(R Z403 u88 88),(R Z5223 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1470,(R Z7451 u34 34),Z1470,Z1470⟩,(R Z2694 u100 100),Z3764⟩,⟨⟨Z688,Z5508,Z688,Z688⟩,⟨Z1911,(R Z7750 u34 34),Z1911,Z1911⟩,(R u113 Z2940 113),(R Z4746 u76 76)⟩,⟨⟨Z952,(R Z5793 u102 102),Z952,Z952⟩,(R u44 Z2148 44),(R u63 Z3126 63),(R Z4904 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5050 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6985,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u113 Z2526 113),Z3460⟩,⟨⟨(R u65 Z452 65),(R Z5270 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1522 u22 22) u32 32),(R (R Z7525 u34 34) u88 88),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,Z2750,Z3860⟩,⟨⟨Z714,(R (R Z5558 u90 90) u102 102),Z714,Z714⟩,⟨(R Z2001 u47 47),Z7831,(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2992,(R Z4770 u90 90)⟩,⟨⟨Z987,Z5852,Z987,Z987⟩,(R Z2236 u108 108),Z3195,(R (R Z4928 u76 76) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19353 ok19353)
