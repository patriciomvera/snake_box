import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s32940 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 8707908129171172032550) (lf 57349)) (node (lf 56628003282983) (lf 6862972500923845558288) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 1135039055815114804) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 120952655151184) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812045835) (lf 3277145) (lf 1062977062656868400) (lf 1812045835)) (node (lf 15906349227) (lf 92364614205464) (lf 15906349227) (lf 15906349227)) (node (lf 8929206034056095482002) (lf 8855419057754612645974) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138554908754148) (lf 882780298319101960) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570453523) (lf 878294295977984016) (lf 7748515319844572790844) (lf 5570453523)) (node (lf 65424767508519) (lf 1080949679992504348) (lf 65424767508519) (lf 65424767508519)) (node (lf 1126020317460381850) (lf 860278798225293332) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9298289549712696230074) (lf 9003001974662858768392) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 119859855229018) (lf 9003002010946742485066) (lf 1286173)) (node (lf 139101174472861) (lf 9298275998224501112872) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986798631) (lf 129749620613168) (lf 7986798631) (lf 7986798631)) (node (lf 17249018049) (lf 7748461254658811691028) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1089541) (lf 3178809) (lf 891806190077001770) (lf 1089541)) (node (lf 100617059360903) (lf 864791193677381648) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611403) (lf 1116998273187381306) (lf 15906611403) (lf 15906611403)) (node (lf 8855513644349823500462) (lf 1044956066809110620) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559947) (lf 3342691) (lf 9002893911361545863218) (lf 15944059559947)) (node (lf 96218744414351) (lf 136347495333912) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610133) (lf 630578720997998600) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 6936804508817045258248) (lf 16577650871) (lf 16577650871))) (node (node (lf 29138736029701) (lf 107214866432024) (lf 8560280145480326545468) (lf 29138736029701)) (node (lf 31339772813353) (lf 1080969474155085852) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353181) (lf 860280998456541222) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245789) (lf 1044912086343614476) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230805) (lf 136352529055828) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620231151776) (lf 8855274920576303972398) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642281) (lf 882806688410271800) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195149) (lf 9002893894868871446548) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1613957) (lf 3162439) (lf 972880879511109680) (lf 1613957)) (node (lf 57727649128457) (lf 1116998270368808976) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 136352327729236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541480) (lf 6567707497755597504520) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301739535) (lf 3506545) (lf 8117414170323392626744) (lf 5301739535)) (node (lf 32439284441139) (lf 981897974504865816) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441649815) (lf 105012487913480) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456473) (lf 7969840191345168711688) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3691175943) (lf 981891931620196380) (lf 1062957271447371844) (lf 3691175943)) (node (lf 1116998273120780456) (lf 864786797241417768) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106994141370981130044981282) (lf 860288695306485802) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513899808129212) (lf 891789697402585100) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778267) (lf 79168327057424) (lf 778267) (lf 778267)) (node (lf 47834057990151) (lf 9150548926545760272430) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621449384) (lf 1062954528037240892) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424537) (lf 8117513229723985657876) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3293521) (lf 111056043720752) (lf 1122313)) (node (lf 58827831894059) (lf 9150666003643397701648) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 8043744299713359953998) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 747672310303211528) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398541) (lf 3375485) (lf 9002902921859335503928) (lf 44533509398541)) (node (lf 31339638579221) (lf 7600815248872875294748) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901657) (lf 105012756086796) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302006923448) (lf 8117459179931387346952) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84628054252200188107194376) (lf 107215270101046) (lf 1044943972181082182) (lf 84628054252200188107194376)) (node (lf 9224227824150620029082) (lf 8855274917277769089064) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852630117) (lf 107764957872176) (lf 7852630117) (lf 7852630117)) (node (lf 2056431) (lf 945837291111579668) (lf 2056431) (lf 2056431))) (node (node (lf 2214830097) (lf 702640712344371216) (lf 2214830097) (lf 2214830097)) (node (lf 7047159879) (lf 113262583201844) (lf 7047159879) (lf 7047159879)) (node (lf 68727060930667) (lf 1098986069003329604) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211559) (lf 91264834207782) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3227955) (lf 1044928579018031146) (lf 155659)) (node (lf 56628540203047) (lf 8855220860888101011472) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 963875885588070454) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 129749620613200) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3490139) (lf 7231952437086679138354) (lf 5033517067)) (node (lf 1941645) (lf 819750793317302296) (lf 1941645) (lf 1941645)) (node (lf 48933972369429) (lf 9298239996915272777818) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 972852292208689160) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 878304191582781456) (lf 8707746011679214305340) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 819740899725983772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 860288693830090772) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 666609713886167052) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537319477261) (lf 138551351017539) (lf 1098999263142838352) (lf 33537319477261)) (node (lf 516155) (lf 95663149187118) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 860290894866645042) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 7231970434992514236436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 97861903990832) (lf 1409392645)) (node (lf 1035923583082487942) (lf 9297978747454954586128) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14832672909) (lf 9150566947541339553850) (lf 14832672909) (lf 14832672909)) (node (lf 62129722695761) (lf 1099005860212703327) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1206980094170578948) (lf 3342697) (lf 9002920932959310135346) (lf 1206980094170578948)) (node (lf 1071961176664260774) (lf 981884780365135896) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 860280996443275272) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305946681) (lf 828737103596027912) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 83418980732527781374738436) (lf 5637693464) (lf 891820483728162884) (lf 83418980732527781374738436)) (node (lf 66524279136297) (lf 1080949679992766492) (lf 66524279136297) (lf 66524279136297)) (node (lf 17248788697) (lf 860290894061338662) (lf 17248788697) (lf 17248788697)) (node (lf 141304224719085) (lf 9002812825677532119052) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719730837) (lf 1135024766928781398) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 105564793897006) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 972882535221231672) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375377) (lf 8117459186528457113620) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 1098981670956531760) (lf 2617368583)) (node (lf 12416524455) (lf 8855364976076177129488) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717199) (lf 1117010368217940054) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 7305577260705321746440) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 3309941) (lf 7305793459875714990136) (lf 11745239183)) (node (lf 92487031301390908245950482) (lf 136347495596056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108004270019068054) (lf 972852292678778888) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141303956283609) (lf 9002857859474782650376) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159239) (lf 107213658423336) (lf 8560235113882099269700) (lf 12282159239)) (node (lf 1531963) (lf 819747494782468136) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 891817740988891178) (lf 1876163) (lf 1876163)) (node (lf 1056887) (lf 1044912086343876620) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 927820693310210064) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442498) (lf 9298239972726016966702) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742763) (lf 909834889686761540) (lf 7315742763) (lf 7315742763)) (node (lf 3375389) (lf 8560262109091584475156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2751668233) (lf 3277139) (lf 127550328799280) (lf 2751668233)) (node (lf 10994736881380117200906) (lf 783712100156669976) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102157552558725185994768402) (lf 9298140911126400680014) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867061) (lf 8707610875103090622472) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849072136) (lf 3473789) (lf 1062950674377605176) (lf 82209907429036952849072136)) (node (lf 64324987412501) (lf 783712100559470620) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 882810539720867852) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 945830694042075144) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 1080971125167358006) (lf 8560235114981610897478) (lf 6107144219)) (node (lf 33539064504349) (lf 981890283158061096) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443580645) (lf 111063492804656) (lf 16443580645) (lf 16443580645)) (node (lf 1958079) (lf 1062930883168043028) (lf 1958079) (lf 1958079))) (node (node (lf 1319069) (lf 9297861653864642740240) (lf 1319069) (lf 1319069)) (node (lf 7047094341) (lf 131954281152564) (lf 7047094341) (lf 7047094341)) (node (lf 1639378441399517284) (lf 972886383981690950) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424553) (lf 1098969576328527910) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 6936804527508742930474) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 837748699420852240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 1080963973643927606) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 1044950569250971730) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 3244381) (lf 846774591849726002) (lf 13624254603)) (node (lf 26941189349415) (lf 1116988373152940056) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158341) (lf 12818571312) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 6789203534629336137736) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 963877532305375248) (lf 8560181066288524214332) (lf 14161240211)) (node (lf 135802102669491) (lf 864793393505976348) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567320846287667228) (lf 81370236452884) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 68727329235005) (lf 8117234002149041668108) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569869) (lf 981897981551394894) (lf 9003002015344788996178) (lf 51131384569869)) (node (lf 1564859) (lf 6863008546213539004462) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 972882534818578482) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 9002857866071852417044) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 882806686598234160) (lf 10000343173)) (node (lf 31339370061863) (lf 8855274904083629555728) (lf 31339370061863) (lf 31339370061863)) (node (lf 120959836651660) (lf 113262583251022) (lf 120959836651660) (lf 120959836651660)) (node (lf 111225898279995991999184976) (lf 630578717843881992) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731940485) (lf 3260781) (lf 9002983983354093436978) (lf 9731940485)) (node (lf 62125695688745) (lf 1080966172666970136) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426781003799) (lf 846751500964691976) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950943288) (lf 8560117987306438590472) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85771907383428) (lf 136352529055768) (lf 8560181070686570725444) (lf 85771907383428)) (node (lf 66524279119897) (lf 8855419025868775440412) (lf 66524279119897) (lf 66524279119897)) (node (lf 14765719712) (lf 91265841102886) (lf 14765719712) (lf 14765719712)) (node (lf 141304224522429) (lf 828739302619283468) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117414155484147122316) (lf 1117012567442522202) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 1116998272382074926) (lf 1663171) (lf 1663171)) (node (lf 132506789388457) (lf 882810542942093372) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490065) (lf 9002920916466635718676) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 972885277557686320) (lf 11208302727)) (node (lf 128105521160359) (lf 981863889644453904) (lf 128105521160359) (lf 128105521160359)) (node (lf 130855776895118) (lf 1135026965750710362) (lf 130855776895118) (lf 130855776895118)) (node (lf 16846332147) (lf 8117233999950018412552) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 3375481) (lf 8117450199120411656248) (lf 11745222791)) (node (lf 133602945163411) (lf 1080983764853276696) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973401685) (lf 1062954524547579912) (lf 5973401685) (lf 5973401685)) (node (lf 141303956185305) (lf 7969876220142187741192) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 48929945329673) (lf 107214597963828) (lf 8707836088069808390212) (lf 48929945329673)) (node (lf 94905178124558541550665754) (lf 1080956277062271016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 972882534281707562) (lf 1990891) (lf 1990891)) (node (lf 974959) (lf 747678905225494548) (lf 974959) (lf 974959))) (node (node (lf 1269911) (lf 1116971880478343184) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 100061195714612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 945863680263340100) (lf 15906726091) (lf 15906726091)) (node (lf 3490077) (lf 8707854076080038838292) (lf 3490077) (lf 3490077)))) (node (node (node (lf 756683911430455428) (lf 3490133) (lf 990907372917112880) (lf 756683911430455428)) (node (lf 12550758539) (lf 85767544340504) (lf 12550758539) (lf 12550758539)) (node (lf 133605361377491) (lf 981902372551442516) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434528969722038816768052) (lf 6936741458422261956616) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 720655664502898824) (lf 3383707) (lf 8560262128882793775160) (lf 720655664502898824)) (node (lf 64325524299797) (lf 7600842270470639566876) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 909832137485139980) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 1098953083654373384) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 927848738104918074) (lf 9002983994349209714758) (lf 10537361547)) (node (lf 1423205656064065564) (lf 1080956277062533160) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 15906676933) (lf 115461539381296) (lf 15906676933) (lf 15906676933)) (node (lf 8658067569) (lf 7231925398996240449556) (lf 8658067569) (lf 8658067569))) (node (node (lf 319523) (lf 6862945479326081286160) (lf 319523) (lf 319523)) (node (lf 7046995977) (lf 1117005965339246644) (lf 7046995977) (lf 7046995977)) (node (lf 16980484331) (lf 1062958376529264710) (lf 16980484331) (lf 16980484331)) (node (lf 3244331) (lf 828753596270444582) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 8560136020396645777450) (lf 1597575)) (node (lf 96218610196615) (lf 1080943082922737680) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 9298239977124063477814) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 1044953873624399960) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3514795) (lf 7305793456577180106802) (lf 13624369291)) (node (lf 61026049810471) (lf 12885327896) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672078421) (lf 115461539487826) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880279) (lf 801715505831755784) (lf 16577880279) (lf 16577880279))) (node (node (lf 29138736029715) (lf 1135014318145765392) (lf 1098981670956695612) (lf 29138736029715)) (node (lf 9076653869361651925142) (lf 927847086824210460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 1044940126843371540) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 8560036924712169029644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 119859854393428) (lf 9003056061838852423768) (lf 85837127663781805736280076)) (node (lf 141300197728441) (lf 9150404811357684154414) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 1098976173398417458) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 7748515297854340235284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3227973) (lf 1098979471933243440) (lf 1155205)) (node (lf 57728185999399) (lf 105562780631056) (lf 57728185999399) (lf 57728185999399)) (node (lf 129757137633420) (lf 1117005970171428942) (lf 129757137633420) (lf 129757137633420)) (node (lf 1153054011731837160) (lf 8117197971152999383048) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1155205) (lf 3375473) (lf 7231970454783723536440) (lf 1155205)) (node (lf 1369155862660497448) (lf 131954281152536) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 103367511432038939215052822) (lf 891817738707189768) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955257345633878072) (lf 7305757404690416893960) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10470203524) (lf 878304192388087836) (lf 8117477227315245695044) (lf 10470203524)) (node (lf 136902151184567) (lf 9298275991627431346204) (lf 136902151184567) (lf 136902151184567)) (node (lf 876645) (lf 1062954526560845862) (lf 876645) (lf 876645)) (node (lf 139104127525053) (lf 8560136003903971360780) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778273) (lf 1135043458626453624) (lf 778273) (lf 778273)) (node (lf 125357547602052) (lf 963865983540953134) (lf 125357547602052) (lf 125357547602052)) (node (lf 9150666052579048063144) (lf 103360469008444) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293461) (lf 1044916484390387732) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 1098986069003108400) (lf 11208417415)) (node (lf 15637749897) (lf 8043744265628499492880) (lf 15637749897) (lf 15637749897)) (node (lf 5436465169) (lf 963883575726997582) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 747672308155727880) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854093) (lf 3506553) (lf 891813886658396216) (lf 26939175854093)) (node (lf 133053122240658) (lf 1135043453861691416) (lf 133053122240658) (lf 133053122240658)) (node (lf 66526426882073) (lf 860268902083624972) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360920) (lf 9002893888271801679880) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 84628054144109948558278664) (lf 13086916660) (lf 8707908145663846449220) (lf 84628054144109948558278664)) (node (lf 138001394393267) (lf 819747496795750440) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 1098983323848310826) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 846758097833033748) (lf 2105591) (lf 2105591))) (node (node (lf 1564823) (lf 702640710196887568) (lf 1564823) (lf 1564823)) (node (lf 4765294601) (lf 1135007169977434164) (lf 4765294601) (lf 4765294601)) (node (lf 16846250187) (lf 1044942872669577284) (lf 16846250187) (lf 16846250187)) (node (lf 3440927) (lf 8560054953404329705510) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92368641532038) (lf 3473751) (lf 1044953867785797680) (lf 92368641532038)) (node (lf 1548459) (lf 1134992876326060056) (lf 1548459) (lf 1548459)) (node (lf 1089990970954113218) (lf 1117012562409111636) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 8560054936911655288840) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 87970662154376) (lf 3506559) (lf 9003056044246666379320) (lf 87970662154376)) (node (lf 11363716799950966136852) (lf 819740897712701468) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1126020867820241098) (lf 1044940126306500620) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16846315707) (lf 8560262102494514708488) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 1135014320964337722) (lf 9003056051943247773766) (lf 14698111123)) (node (lf 12685107357) (lf 8855419032465845207080) (lf 12685107357) (lf 12685107357)) (node (lf 1876165) (lf 127550328660016) (lf 1876165) (lf 1876165)) (node (lf 2105597) (lf 9002812830075578630164) (lf 2105597) (lf 2105597))) (node (node (lf 1876137) (lf 9150341744470226436112) (lf 1876137) (lf 1876137)) (node (lf 7047159817) (lf 981902372551442484) (lf 7047159817) (lf 7047159817)) (node (lf 16980517101) (lf 1044946177043005514) (lf 16980517101) (lf 16980517101)) (node (lf 3457327) (lf 8560172046994641551398) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90117) (lf 3309873) (lf 9003056034351061729318) (lf 90117)) (node (lf 30239321546759) (lf 864786795630805008) (lf 30239321546759) (lf 30239321546759)) (node (lf 58829979639883) (lf 864793395250806838) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941733) (lf 127556167467088) (lf 1941733) (lf 1941733))) (node (node (lf 2885787659) (lf 3359067) (lf 1099005860212703280) (lf 2885787659)) (node (lf 15906201741) (lf 1080956277062172696) (lf 15906201741) (lf 15906201741)) (node (lf 51133264076883) (lf 9150566962934502342742) (lf 51133264076883) (lf 51133264076883)) (node (lf 138555110105316) (lf 891787497708060680) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10134659219) (lf 79168327147536) (lf 7969876248729490063420) (lf 10134659219)) (node (lf 30239992635415) (lf 1116978477548339228) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 860280997248581652) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8707908112678497615880) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 131954483134576) (lf 1098993765584617552) (lf 15944730714125)) (node (lf 16980091037) (lf 819750793317351470) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 134153237332016) (lf 6912794663) (lf 6912794663)) (node (lf 2105585) (lf 8117396136133673811988) (lf 2105585) (lf 2105585)))) (node (node (node (lf 872488965) (lf 3359035) (lf 8560181056392919564330) (lf 872488965)) (node (lf 127005875364007) (lf 819734302656217104) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832722061) (lf 1135012671696896058) (lf 14832722061) (lf 14832722061)) (node (lf 1974385) (lf 1062977068226936936) (lf 1974385) (lf 1974385))) (node (node (lf 15944059559941) (lf 3178857) (lf 7969885250431186681906) (lf 15944059559941)) (node (lf 131403384971431) (lf 138546787024920) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045637) (lf 860268901815189512) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 7231952413996934955016) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 13087801368) (lf 9003002003250161090620) (lf 46732801155093)) (node (lf 31339772813337) (lf 1116998271174115356) (lf 31339772813337) (lf 31339772813337)) (node (lf 778331) (lf 105014500917286) (lf 778331) (lf 778331)) (node (lf 139105067245757) (lf 1098955282677366796) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88521223348365) (lf 138551552344148) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 9150422825756193669166) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584161833) (lf 891817741928415288) (lf 7584161833) (lf 7584161833)) (node (lf 3244301) (lf 891794095449096212) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3375433) (lf 990895278289027120) (lf 1105927)) (node (lf 57728185999369) (lf 1135012668878323728) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 138551351017556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663525096) (lf 6789068426640514777096) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5301985295) (lf 3539313) (lf 8560136028093227171896) (lf 5301985295)) (node (lf 30240126951443) (lf 117653516222488) (lf 30240126951443) (lf 30240126951443)) (node (lf 135804116164759) (lf 74773166686216) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775456441) (lf 8117414143935113560072) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838921751) (lf 1080971123422527516) (lf 1098986069003206724) (lf 5838921751)) (node (lf 136352328261814) (lf 783718699776720936) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892581) (lf 860290894329774122) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 945832893065330700) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 188431) (lf 819734300642705424) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 9298122879135705120814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 1098983325056270396) (lf 7449976939) (lf 7449976939)) (node (lf 3473689) (lf 8560235087493820203028) (lf 3473689) (lf 3473689)))) (node (node (node (lf 22541666230281) (lf 3162451) (lf 115454224498736) (lf 22541666230281)) (node (lf 10994520702000933650442) (lf 9298239956233342550032) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 50033618231379) (lf 9150548944137946316878) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 7748380183268449107976) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 3391869) (lf 945857082321141816) (lf 44533509398537)) (node (lf 64325255864371) (lf 756690504942682140) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691900403601495457816) (lf 860285394758287372) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 9445854496202495295672) (lf 8560181037701221892104) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269787) (lf 927848737836482614) (lf 1062958370958999622) (lf 1269787)) (node (lf 9224227824150619963546) (lf 927847087629516840) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693637) (lf 107758515421232) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 972858889278455828) (lf 2056383) (lf 2056383))) (node (node (lf 2214797329) (lf 8043483056850111528976) (lf 2214797329) (lf 2214797329)) (node (lf 5973270537) (lf 12885590068) (lf 5973270537) (lf 5973270537)) (node (lf 13429788193594314408036) (lf 108864469598278) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227943) (lf 945847186716229670) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 1098971775351783466) (lf 77978150488493595035746308)) (node (lf 56628003266567) (lf 9150368766067990708240) (lf 56628003266567) (lf 56628003266567)) (node (lf 12175328513094792527882) (lf 1080969475899916342) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584210991) (lf 134148203995216) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3539291) (lf 828760193340211250) (lf 9597722763)) (node (lf 15906349197) (lf 837765192095219736) (lf 15906349197) (lf 15906349197)) (node (lf 51132995625029) (lf 9298276025712291807322) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 1044909887320358920) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 107215269789712) (lf 9002893916859104002108) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 8855256896282189807644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556701) (lf 860290892853379092) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889492573) (lf 6789068428839538032652) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 33537050976269) (lf 138551552901244) (lf 1099005860212703312) (lf 33537050976269)) (node (lf 516151) (lf 1080959575597154350) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 882810542271004722) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 846758099175309332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 1044932977064558640) (lf 4630618117)) (node (lf 1035927981128999046) (lf 864793392700669968) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15906414733) (lf 9150666026733141884986) (lf 15906414733) (lf 15906414733)) (node (lf 62129722695729) (lf 1099008064269221996) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1206980094371930116) (lf 3178861) (lf 1044932977064804402) (lf 1206980094371930116)) (node (lf 1071961176664260750) (lf 1080963973643681816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632900) (lf 105012487651336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926621024313) (lf 7748461248061741924360) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 83418980840614172431630340) (lf 13086916632) (lf 7748524331441874059332) (lf 83418980840614172431630340)) (node (lf 66524279136281) (lf 1116978477548601372) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832836769) (lf 882810541465698342) (lf 14832836769) (lf 14832836769)) (node (lf 141304224719069) (lf 6936804511016068513804) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6936696433977169445004) (lf 1080983764853276707) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 963875885051199534) (lf 680003) (lf 680003)) (node (lf 132506789404841) (lf 1044940129259290680) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408145) (lf 8560181044298291658772) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3195211) (lf 891820483057057840) (lf 4765048839)) (node (lf 11342766217) (lf 9150512881256066826256) (lf 11342766217) (lf 11342766217)) (node (lf 131405532684431) (lf 1135024766727454806) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896947) (lf 666607517010395144) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 3342709) (lf 882806687403638840) (lf 13892722831)) (node (lf 92487031319405306755432466) (lf 138546787287064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108004270018969750) (lf 990866691188293640) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905641238745) (lf 7305793433487435923464) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642887) (lf 107215270035502) (lf 9002956971651933814852) (lf 14429642887)) (node (lf 33539064487979) (lf 837761893560385576) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 909832139498405930) (lf 1925351) (lf 1925351)) (node (lf 1056863) (lf 1098955282677628940) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 79170474541072) (lf 1319063) (lf 1319063)) (node (lf 963883583311200390) (lf 9298276001523035996206) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 909834883244310596) (lf 7181262891) (lf 7181262891)) (node (lf 3391773) (lf 8707836061681529323540) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79790579942186610048679940) (lf 3293523) (lf 129749620490288) (lf 79790579942186610048679940)) (node (lf 12550791339) (lf 819740897712504856) (lf 12550791339) (lf 12550791339)) (node (lf 102158438002440724053245970) (lf 9150666037728258162766) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305913909) (lf 9002758780282980319240) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 79724190736521) (lf 3506557) (lf 1098979471933440056) (lf 79724190736521)) (node (lf 33538930286613) (lf 6715398554930970476572) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398278219) (lf 882782499154460684) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 972852292208951304) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107127827) (lf 1116999922186387510) (lf 9002956972751445442630) (lf 6107127827)) (node (lf 68723570860085) (lf 1080969474960392232) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241477) (lf 111057050353712) (lf 15638241477) (lf 15638241477)) (node (lf 1153058960071049406) (lf 1098959680723877908) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12953329809) (lf 6420223621556246741008) (lf 12953329809) (lf 12953329809)) (node (lf 5436383241) (lf 136352327729204) (lf 5436383241) (lf 5436383241)) (node (lf 1639378441600868452) (lf 972886377539240006) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3457321) (lf 9002812839971183280166) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 7231952432688632627242) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 105562780368912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772278987) (lf 1116992771199762486) (lf 15772278987) (lf 15772278987)) (node (lf 16175194319) (lf 1062964968028889170) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 3277149) (lf 7969840214434912895026) (lf 11476787339)) (node (lf 61026184060971) (lf 1135002771930857496) (lf 61026184060971) (lf 61026184060971)) (node (lf 46734814781461) (lf 105015306608690) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 6936777487219280986120) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 981891930814890000) (lf 8560199080687033729084) (lf 14161436819)) (node (lf 101717107859607) (lf 8855274910680699322396) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810651) (lf 945837291984273428) (lf 1810651) (lf 1810651)) (node (lf 68726792364093) (lf 8559955859918876213260) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85835946946058649289785356) (lf 1117005970372755534) (lf 9003056058540317540434) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 864791195690647598) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 1044940128856637490) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 7305793440084505690132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122437) (lf 3547567) (lf 891813885987192880) (lf 1122437)) (node (lf 26940786663433) (lf 9150422809263519252496) (lf 26940786663433) (lf 26940786663433)) (node (lf 129755929673868) (lf 963883582840553550) (lf 129755929673868) (lf 129755929673868)) (node (lf 111225898279995991730552880) (lf 6789032397843495747592) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10537279629) (lf 3309933) (lf 9003001997752602951730) (lf 10537279629)) (node (lf 62125695688721) (lf 113262583201816) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426780905495) (lf 860290892048072712) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950812216) (lf 8707691939896383438856) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10470203538) (lf 138551552344088) (lf 8707755023276515573828) (lf 10470203538)) (node (lf 66524279021593) (lf 9150566931048665137180) (lf 66524279021593) (lf 66524279021593)) (node (lf 140752254075040) (lf 972882534013272102) (lf 140752254075040) (lf 140752254075040)) (node (lf 139104664527069) (lf 8117396131735627300876) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414157133615890572) (lf 1135026965952036954) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 1135012670891589678) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 882808887433527356) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522833) (lf 945837291111841812) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 990899676335603760) (lf 13355786375)) (node (lf 128104447402121) (lf 1080943082922999824) (lf 128104447402121) (lf 128104447402121)) (node (lf 130855776862350) (lf 1117024661869101168) (lf 130855776862350) (lf 130855776862350)) (node (lf 16443662547) (lf 8559955857719852957704) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 3408249) (lf 8560172056890246201400) (lf 13892706439)) (node (lf 133603213598867) (lf 1117012562409111576) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106603545) (lf 1062924286098661384) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956185273) (lf 8117450172732132589576) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 48932092846101) (lf 107214866432052) (lf 9002983993249698086980) (lf 48932092846101)) (node (lf 94905178124558541550600218) (lf 1116985074618105896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 1044940128319766570) (lf 1925315) (lf 1925315)) (node (lf 974943) (lf 8560036929110215540756) (lf 974943) (lf 974943))) (node (node (lf 1269903) (lf 1134986279256260624) (lf 1269903) (lf 1269903)) (node (lf 5436399685) (lf 981884780365135924) (lf 5436399685) (lf 5436399685)) (node (lf 15906726059) (lf 972885278027612228) (lf 15906726059) (lf 15906726059)) (node (lf 3522845) (lf 9003001981259928535060) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79174032212100) (lf 3359063) (lf 1044950569250865200) (lf 79174032212100)) (node (lf 15772115115) (lf 981870486713761816) (lf 15772115115) (lf 15772115115)) (node (lf 120410953375891) (lf 1080981565829988436) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676543674628493180980) (lf 7231889363602151653384) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 79724123619464) (lf 3408255) (lf 8707854095871248138296) (lf 79724123619464)) (node (lf 11363464596172608782356) (lf 783712102706954268) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 121510733439179) (lf 105012756348940) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 8117513223126915891208) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 107214866645050) (lf 8560280150977884684358) (lf 12550643867)) (node (lf 12953559227) (lf 1116985074618368040) (lf 12953559227) (lf 12953559227)) (node (lf 1941733) (lf 118760074313776) (lf 1941733) (lf 1941733)) (node (lf 8658034801) (lf 7748434233061047418900) (lf 8658034801) (lf 8658034801))) (node (node (lf 352291) (lf 864783497095872528) (lf 352291) (lf 352291)) (node (lf 7047159889) (lf 119852807913524) (lf 7047159889) (lf 7047159889)) (node (lf 16980484331) (lf 1098987168514957382) (lf 16980484331) (lf 16980484331)) (node (lf 3309867) (lf 8560118003799113007142) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 7305793452179133595690) (lf 1204363)) (node (lf 127005338443943) (lf 1116971880478572560) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832722117) (lf 9298276005921082507318) (lf 14832722117) (lf 14832722117)) (node (lf 16040911055) (lf 1044953867785855064) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3162467) (lf 882803388868755506) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 5637570584) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133264076821) (lf 118760074371160) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880247) (lf 7969795155348894924808) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004465171) (lf 107212852920344) (lf 8560235109484052758588) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 105563585937436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 1044916484390510612) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 828739301008605196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736230924) (lf 131954482479188) (lf 9003056064037875679324) (lf 85837127663781805736230924)) (node (lf 869299194305118368) (lf 9297978763947629002798) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8121032807) (lf 1098976173398679602) (lf 8121032807) (lf 8121032807)) (node (lf 3227913) (lf 7969876226739257507860) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 882808885621522480) (lf 13221601413)) (node (lf 57727112241161) (lf 963875883037933584) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1135020368680943694) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837160) (lf 8559919828922833928200) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1286285) (lf 3441009) (lf 7305757431078695960632) (lf 1286285)) (node (lf 11216124826914795094032) (lf 136352327729176) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748167) (lf 891787499385962504) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554793) (lf 7453331357280361742344) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 107215269888028) (lf 9002920942854914785348) (lf 1237015)) (node (lf 136901614297257) (lf 783718697629237288) (lf 136901614297257) (lf 136901614297257)) (node (lf 876647) (lf 1098983323579875366) (lf 876647) (lf 876647)) (node (lf 9445872513900345131228) (lf 882782498147827724) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221207) (lf 702640708586242064) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 1080959575597416494) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 972882535489667132) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326229) (lf 1062930883168305172) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3490127) (lf 108857020432432) (lf 13355901063)) (node (lf 128105521160329) (lf 8855419019271705673744) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843434513) (lf 981897974504915022) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 6789149491433807593480) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854089) (lf 3539321) (lf 7969885253729721565240) (lf 26939175854089)) (node (lf 133053390676114) (lf 6420223628153316507676) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120901717) (lf 666609717040283660) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360888) (lf 891787498379329544) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84628054252200188107210772) (lf 131954482479156) (lf 9003056050843736145988) (lf 84628054252200188107210772)) (node (lf 138001260109979) (lf 8855256902879259574312) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315726437) (lf 105015306240048) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 882786895388868628) (lf 2105583) (lf 2105583))) (node (node (lf 1564815) (lf 6715317483540607893520) (lf 1564815) (lf 1564815)) (node (lf 5973352519) (lf 105565598990388) (lf 5973352519) (lf 5973352519)) (node (lf 16846250155) (lf 1062957277017636932) (lf 16846250155) (lf 16846250155)) (node (lf 3490079) (lf 828753594659766310) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92368641532036) (lf 3490135) (lf 1098997064119550000) (lf 92368641532036)) (node (lf 1400973) (lf 783718697226534936) (lf 1400973) (lf 1400973)) (node (lf 981902380672499858) (lf 1135026961187029076) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 801715503818473480) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1204243) (lf 3539327) (lf 9003074058645175894072) (lf 1204243)) (node (lf 1499191) (lf 837755296490618908) (lf 1499191) (lf 1499191)) (node (lf 990912328639266970) (lf 1044912086343999500) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16846250203) (lf 8707836055084459556872) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 113262785462350) (lf 1098989367538090058) (lf 12550627467)) (node (lf 16980091067) (lf 9150566937645734903848) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 127556167467056) (lf 1892455) (lf 1892455)) (node (lf 17249050817) (lf 6936804515414115024916) (lf 17249050817) (lf 17249050817))) (node (node (lf 15302197380) (lf 9297915697060171284496) (lf 15302197380) (lf 15302197380)) (node (lf 12101460473105837752328) (lf 1117012562409111604) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 16980517101) (lf 1044946171204460618) (lf 16980517101) (lf 16980517101)) (node (lf 3506479) (lf 1044926379995037734) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 286725) (lf 3326257) (lf 846770192460939306) (lf 286725)) (node (lf 56628540153895) (lf 783705505637187600) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033081278475) (lf 927847088569040950) (lf 50033081278475) (lf 50033081278475)) (node (lf 2072813) (lf 127550328922192) (lf 2072813) (lf 2072813))) (node (node (lf 5033271307) (lf 3391835) (lf 1099008059235991600) (lf 5033271307)) (node (lf 1548429) (lf 1116985074618007576) (lf 1548429) (lf 1548429)) (node (lf 48933972369477) (lf 9298140915524447191126) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 74772159791112) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 107212047810576) (lf 8117450201319434911804) (lf 10403094675)) (node (lf 65424633258023) (lf 1134992876326256668) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 105013292957716) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732084845) (lf 9003056017858387312648) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537051025421) (lf 136352529645688) (lf 1044953867785797712) (lf 33537051025421)) (node (lf 1135012671898730652) (lf 837765192095268910) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040927463) (lf 134148203995184) (lf 16040927463) (lf 16040927463)) (node (lf 17248952513) (lf 8560117993903508357140) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 828760191729549360) (lf 1409359877)) (node (lf 819750800968704134) (lf 8855256889685120040976) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15906463885) (lf 1080966172667183162) (lf 15906463885) (lf 15906463885)) (node (lf 62129856946225) (lf 1062977062656868447) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1206973497100812292) (lf 3211625) (lf 8560181060790966075442) (lf 1206973497100812292)) (node (lf 131403384971407) (lf 105565330522136) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995510293) (lf 666607518017028104) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077785) (lf 7305739390291907379208) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 29139004465157) (lf 113262784528408) (lf 8707908141265799938108) (lf 29139004465157)) (node (lf 66524279136309) (lf 1135012669683630108) (lf 66524279136309) (lf 66524279136309)) (node (lf 778327) (lf 860285396503117862) (lf 778327) (lf 778327)) (node (lf 139105067180221) (lf 7231925394598193938444) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506840682645) (lf 981902379597906006) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 9297996778346138517550) (lf 565315) (lf 565315)) (node (lf 8121032745) (lf 891813887665029176) (lf 8121032745) (lf 8121032745)) (node (lf 3293453) (lf 7748524305053594992660) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 1044938474622779440) (lf 2617319431)) (node (lf 10920940896786848227366) (lf 927820693713305616) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 131405532717255) (lf 981902379396579414) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 6936642379230459625480) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 3178869) (lf 8707709980683172020280) (lf 9731956875)) (node (lf 32439150206995) (lf 119852807913496) (lf 32439150206995) (lf 32439150206995)) (node (lf 1108004270019068102) (lf 945830694914506760) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775325369) (lf 8560136001704948105224) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282159251) (lf 1116999920441557020) (lf 7969939303522319876164) (lf 12282159251)) (node (lf 136351858475176) (lf 9150368779262130241576) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925349) (lf 882810541734133802) (lf 1925349) (lf 1925349)) (node (lf 9445872510601273245884) (lf 972854491232206860) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 778263) (lf 837748699420622864) (lf 778263) (lf 778263)) (node (lf 127008023109831) (lf 9298140893534214635566) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 891820491177246788) (lf 8255283307) (lf 8255283307)) (node (lf 3490073) (lf 9002956945263654748180) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1677860873) (lf 3195219) (lf 118753162035248) (lf 1677860873)) (node (lf 10994736881380318601250) (lf 9298275985030361579536) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 50033618214931) (lf 9298122896727891165262) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329415221) (lf 7969741112153366380552) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 82209907356971112272592904) (lf 3416479) (lf 972878680488017976) (lf 82209907356971112272592904)) (node (lf 33538661834773) (lf 8855193845887406506012) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711885015) (lf 860288693293219852) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 8707754990291166740488) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 107214598209590) (lf 1098987168514834502) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 105564391243816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 108864469516336) (lf 7852564549) (lf 7852564549)) (node (lf 2023663) (lf 990873288056373268) (lf 2023663) (lf 2023663))) (node (node (lf 10805813393) (lf 8855139796094808195088) (lf 10805813393) (lf 10805813393)) (node (lf 7047012361) (lf 117660629778484) (lf 7047012361) (lf 7047012361)) (node (lf 1639371844329750628) (lf 108858027147334) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3260711) (lf 972868784883105830) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 6789203553321033809962) (lf 1106053)) (node (lf 56628540137479) (lf 9297942718657935556624) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175328519691862294538) (lf 1116998272918945846) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 972892981051457618) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3178845) (lf 9002839868166017318962) (lf 10403029131)) (node (lf 129754989936780) (lf 105564793585688) (lf 129754989936780) (lf 129754989936780)) (node (lf 64327672045651) (lf 9298276037806919712880) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 1062924286098276360) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 927848735286345744) (lf 891816085681651772) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 9150404801462079504412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846287716436) (lf 882810540257738772) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 68727329366109) (lf 7231790286609372577804) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 113262784577614) (lf 8117540285406610391122) (lf 51129237020685)) (node (lf 516143) (lf 1116988373152989230) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 882803389875388466) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 7969840197942238478356) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 1098976173398310960) (lf 4630683653)) (node (lf 1035927981531652230) (lf 837748701165731856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15906611341) (lf 9298239979323086733370) (lf 15906611341) (lf 15906611341)) (node (lf 62129722499121) (lf 5460866824533992112136) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537246859) (lf 3195245) (lf 1098976173398556722) (lf 10537246859)) (node (lf 1071961176664227982) (lf 105565598990360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 860285394489851912) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66527500640313) (lf 7969822176946659196936) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83418980840616371454885892) (lf 117660831105048) (lf 7969885260326791331908) (lf 83418980840616371454885892)) (node (lf 31339638497305) (lf 8043744272225569259548) (lf 31339638497305) (lf 31339638497305)) (node (lf 17248788641) (lf 882796792805621798) (lf 17248788641) (lf 17248788641)) (node (lf 141304224719037) (lf 7231952416195958210572) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117288054694580748428) (lf 1080983764853276739) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 981890283560714286) (lf 1614019) (lf 1614019)) (node (lf 136904835915945) (lf 1062954527768805432) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440913) (lf 9002902902068126203924) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3244363) (lf 107757508788272) (lf 9597689991)) (node (lf 15637749927) (lf 9298086833846011674640) (lf 15637749927) (lf 15637749927)) (node (lf 130855776895174) (lf 1080983770222166106) (lf 130855776895174) (lf 130855776895174)) (node (lf 7718199347) (lf 7748299118475156291592) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 3252619) (lf 7748515317645549535288) (lf 11745222795)) (node (lf 102816619585683) (lf 981902372551442456) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108003719927611542) (lf 1044940126038065160) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641238713) (lf 882780299124572168) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905047) (lf 107214061338670) (lf 8117540277710028996676) (lf 14429905047)) (node (lf 67623924949035) (lf 105564390981672) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 105014769614890) (lf 1990887) (lf 1990887)) (node (lf 1007735) (lf 8560280119092047478796) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 963849490866044944) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 837769590141796404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960235) (lf 107758515519556) (lf 16040960235) (lf 16040960235)) (node (lf 3440925) (lf 9002983966861419020308) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92918464454791) (lf 3342675) (lf 134148203872304) (lf 92918464454791)) (node (lf 11745452171) (lf 837755296490422296) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020455122562727954) (lf 9298239990318203011150) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 765686706665242632) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88520417976457) (lf 3539325) (lf 8117513249515194957880) (lf 88520417976457)) (node (lf 64325524332597) (lf 6862972507520915324956) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626072694859) (lf 891817738975625228) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 1044909887320621064) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 1135014320695902262) (lf 8560262136579375169606) (lf 6107389979)) (node (lf 68723570860061) (lf 1116998271979421736) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908965) (lf 12818448432) (lf 1908965) (lf 1908965)) (node (lf 2105473) (lf 6789203541226405904404) (lf 2105473) (lf 2105473))) (node (node (lf 1319057) (lf 756683905725431824) (lf 1319057) (lf 1319057)) (node (lf 7047159877) (lf 138551351017524) (lf 7047159877) (lf 7047159877)) (node (lf 139104396091627) (lf 1044943978019749958) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162411) (lf 6936804525309719674918) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 828755795293700138) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 927820693310439440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893197963) (lf 8855419040162426601526) (lf 13893197963) (lf 13893197963)) (node (lf 16175194287) (lf 990910678095855704) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 3342685) (lf 8560136024794692288562) (lf 13624270987)) (node (lf 26941189316623) (lf 100059182432280) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135158293) (lf 105015709261880) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 7231925392399170682888) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 1080971122617221136) (lf 1044938474622943292) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9150422815860589019164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 972882532805312532) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419804) (lf 747674507178983436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127537679366701088780) (lf 1135020368882270286) (lf 9003002018643323879512) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 819750795330633774) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 1044932977064927282) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 101160438923312) (lf 13221568645)) (node (lf 57727649128487) (lf 9297996761853464100880) (lf 57727649128487) (lf 57727649128487)) (node (lf 129757137682572) (lf 981897981350068302) (lf 129757137682572) (lf 129757137682572)) (node (lf 132507192107241) (lf 6936606350433440595976) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537279629) (lf 3342701) (lf 9003056040948131495986) (lf 10537279629)) (node (lf 62125695639569) (lf 12885590040) (lf 62125695639569) (lf 62125695639569)) (node (lf 103366625961301253300994070) (lf 882810539452432392) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643491687329514818043960) (lf 9002839845076273135624) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10000416900) (lf 107212853116956) (lf 9002902928456405270596) (lf 10000416900)) (node (lf 94300641405253634983526424) (lf 9150666010240467468316) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 17181671584) (lf 990896932522786854) (lf 17181671584) (lf 17181671584)) (node (lf 139104664527037) (lf 8560117989505461846028) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270359) (lf 1117024662070427760) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 927837186387722286) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 891817742196850748) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178773) (lf 972858889278717972) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 1044942872669356080) (lf 11208351879)) (node (lf 12416524425) (lf 1116971880478834704) (lf 12416524425) (lf 12416524425)) (node (lf 1071970524325265550) (lf 1135039060378615920) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443662515) (lf 9002677715489687502856) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 3424633) (lf 8707746009480191049784) (lf 13892968591)) (node (lf 102266796662930) (lf 1117024657037197336) (lf 102266796662930) (lf 102266796662930)) (node (lf 8120901719) (lf 1098983321566609416) (lf 8120901719) (lf 8120901719)) (node (lf 141303956054201) (lf 8560172030501967134728) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48932092846089) (lf 13087801396) (lf 8560280149878373056580) (lf 48932092846089)) (node (lf 94905178124557991190806554) (lf 1134999473396023336) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990851) (lf 1044928579018416170) (lf 1990851) (lf 1990851)) (node (lf 115457138689183988937637950) (lf 801722100888240148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564827) (lf 6198808649475800924176) (lf 1564827) (lf 1564827)) (node (lf 5973270597) (lf 1080963973643681844) (lf 5973270597) (lf 5973270597)) (node (lf 16040943819) (lf 990899676537126980) (lf 16040943819) (lf 16040943819)) (node (lf 3359007) (lf 8707908119275567382548) (lf 3359007) (lf 3359007)))) (node (node (node (lf 756683911430455428) (lf 3408215) (lf 1098993765584617520) (lf 756683911430455428)) (node (lf 102816082649227) (lf 1080949679992307736) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 1117010363385823316) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 7305676339897124077576) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87970662170764) (lf 3441023) (lf 9003002001051137835064) (lf 87970662170764)) (node (lf 11363716799950966136882) (lf 8855220867485170778140) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138003542139091) (lf 76972189941772) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 8560235080896750436360) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 981891933633462330) (lf 9003002008747719229510) (lf 14698127515)) (node (lf 106115557187741) (lf 1134999473396285480) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443547845) (lf 120959097602096) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 7969795161945964691476) (lf 17249050873) (lf 17249050873))) (node (node (lf 417827) (lf 756683907872915472) (lf 417827) (lf 417827)) (node (lf 5973352457) (lf 131948912214068) (lf 5973352457) (lf 5973352457)) (node (lf 1941739) (lf 111057050402890) (lf 1941739) (lf 1941739)) (node (lf 3326251) (lf 8560136018197622521894) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597587) (lf 3506487) (lf 882798990822244394) (lf 1597587)) (node (lf 100616656707719) (lf 1134986279256490000) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906463941) (lf 105565599203386) (lf 15906463941) (lf 15906463941)) (node (lf 16040911023) (lf 1062968272133914712) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3260771) (lf 7969876243231931924530) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 119852807651352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327403610181) (lf 127556167467103) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 8560090965708674318344) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 13086654488) (lf 8560262131081817030716) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 963875883843239964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072797) (lf 1062954525352886292) (lf 2072797) (lf 2072797)) (node (lf 114852675792886373586534460) (lf 846753699786522636) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86322065875085) (lf 136347495596067) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231151800) (lf 864793394713935918) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121032805) (lf 860290895269298232) (lf 8121032805) (lf 8121032805)) (node (lf 3293449) (lf 8117450179329202356244) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1220741) (lf 3293509) (lf 909830483788398640) (lf 1220741)) (node (lf 31339370061833) (lf 981890281547448336) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523139655) (lf 119859653066836) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507124990184) (lf 6124985639985762959368) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1171471) (lf 3457393) (lf 846777890384609336) (lf 1171471)) (node (lf 1369155862660448272) (lf 138551351017496) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 119311441748119) (lf 909832137216704520) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 846751502105542664) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3691192343) (lf 927848736091652124) (lf 972885277557784644) (lf 3691192343)) (node (lf 136902151184553) (lf 6715398561528040243240) (lf 136902151184553) (lf 136902151184553)) (node (lf 942183) (lf 105014769352746) (lf 942183) (lf 942183)) (node (lf 9445872513900345131196) (lf 7748515293456293724172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221199) (lf 756683904919994384) (lf 221199) (lf 221199)) (node (lf 5839118407) (lf 1116988373153251374) (lf 5839118407) (lf 5839118407)) (node (lf 1117020816129425576) (lf 1044938474622804028) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375385) (lf 1098959680724140052) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3539279) (lf 972886377069330480) (lf 13356032135)) (node (lf 1044936279962468488) (lf 9150566924451595370512) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7583965201) (lf 1080977167783460942) (lf 7583965201) (lf 7583965201)) (node (lf 16846315699) (lf 6936723444023752441864) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175837705) (lf 3187075) (lf 8560181064089500958776) (lf 26939175837705)) (node (lf 1089973376620322962) (lf 756690502795198492) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 5973385241) (lf 860278797688422412) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812229816) (lf 7748524298456525225992) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84628054252196339615170568) (lf 138551552344116) (lf 7748542346939895201862) (lf 84628054252196339615170568)) (node (lf 7010609527555859234970) (lf 864793394311282728) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 105015708942384) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 891794094777827348) (lf 2105535) (lf 2105535))) (node (node (lf 855771900466610318) (lf 6862891436130552741904) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7047094343) (lf 1116994970222805044) (lf 7047094343) (lf 7047094343)) (node (lf 15772246187) (lf 1062957271447494724) (lf 15772246187) (lf 15772246187)) (node (lf 3522847) (lf 846767993437683750) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1138699) (lf 3539287) (lf 1062970465587003440) (lf 1138699)) (node (lf 1941675) (lf 92362466721816) (lf 1941675) (lf 1941675)) (node (lf 1089988771729391762) (lf 1117024657037197396) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138555110105330) (lf 828737101985349640) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3422724115) (lf 107212047581200) (lf 7305793462074738245692) (lf 3422724115)) (node (lf 31339772796967) (lf 105563585675292) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020867820241050) (lf 1062954524816015372) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16846250171) (lf 9002983960264349253640) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 13087801428) (lf 8117513259410799607882) (lf 14698373275)) (node (lf 12953559197) (lf 9150666016837537234984) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 127550328922160) (lf 7047274535) (lf 7047274535)) (node (lf 17249018097) (lf 7231952420594004721684) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368103) (lf 783705503489703952) (lf 1368103) (lf 1368103)) (node (lf 12101532535097922191368) (lf 1135026961187029044) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1974509) (lf 115455096930384) (lf 1974509) (lf 1974509)) (node (lf 3178801) (lf 8560235097389424853030) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90119) (lf 3162419) (lf 93463857463338) (lf 90119)) (node (lf 30239724199943) (lf 7895990169053459496976) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328519692063694914) (lf 105565330767926) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 129755190755408) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 3473755) (lf 6936804531906789441586) (lf 2885804043)) (node (lf 1941693) (lf 95661001654296) (lf 1941693) (lf 1941693)) (node (lf 64327403610195) (lf 9150666044325327929434) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147479) (lf 945830694041813000) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 878301992559493136) (lf 8560172059089269456956) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 864791194482688028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398294557) (lf 860285395295158292) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732019293) (lf 6124985642184786214924) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 18143888187405) (lf 138551351017507) (lf 1098997064119550032) (lf 18143888187405)) (node (lf 1564735) (lf 105564793634862) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 860288695843356722) (lf 16577798375) (lf 16577798375)) (node (lf 2105537) (lf 9002839851673342902292) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 846774590507466800) (lf 4630585349)) (node (lf 1035927981531660455) (lf 9150404794865009737744) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15906611397) (lf 1116994970223018042) (lf 15906611397) (lf 15906611397)) (node (lf 62129856913457) (lf 1099005865245966440) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1206980094371930122) (lf 3309929) (lf 9002902918560800620594) (lf 1206980094371930122)) (node (lf 855780147877691534) (lf 100061195714584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045589) (lf 860278797419986952) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 7453313342881852227592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801187861) (lf 5637431320) (lf 9003056046445689634876) (lf 46732801187861)) (node (lf 31339772715033) (lf 8043708243428550230044) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 860288695038050342) (lf 778319) (lf 778319)) (node (lf 139105067049149) (lf 801717704855011340) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572181645) (lf 1080981571400237142) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 927847088032170030) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 101161445752888) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326221) (lf 7969885233938512265236) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 1062952873400696880) (lf 4764803079)) (node (lf 10920940896786848227336) (lf 8043708236831480463376) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 113813078204559) (lf 1080981571198910550) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 7231790284410349322248) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 3277173) (lf 9002857885863061717048) (lf 9731956871)) (node (lf 92484965266054652776169490) (lf 131948912214040) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 972895731106496662) (lf 972882532000006152) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141303956283625) (lf 8707709954294892953608) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 8117513256112264724548) (lf 14429642899)) (node (lf 136352328261800) (lf 9297942731852075089960) (lf 136352328261800) (lf 136352328261800)) (node (lf 1990885) (lf 882798991828877354) (lf 1990885) (lf 1990885)) (node (lf 1056891) (lf 990868890010124300) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 105562780139536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 9150666020136072118318) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 891820484734795844) (lf 7315742795) (lf 7315742795)) (node (lf 3522841) (lf 8117540251321749930004) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2751602697) (lf 3227987) (lf 120952453726256) (lf 2751602697)) (node (lf 10994736874783047434250) (lf 756690501989793816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222141603906) (lf 9150566958536455831630) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867093) (lf 8560036922513145774088) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072140) (lf 3441021) (lf 1044936275599687736) (lf 82209907429036952849072140)) (node (lf 64325524299827) (lf 9150341751067296202780) (lf 64325524299827) (lf 64325524299827)) (node (lf 16644776150) (lf 860290892316508172) (lf 16644776150) (lf 16644776150)) (node (lf 8389615731) (lf 9002902895471056437256) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 963877534855512118) (lf 8117513257211776352326) (lf 3959660571)) (node (lf 1548349) (lf 963875884648546344) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 108858027065392) (lf 15906709733) (lf 15906709733)) (node (lf 2023615) (lf 1044916484390125588) (lf 2023615) (lf 2023615))) (node (node (lf 12953329821) (lf 9150287701274697891856) (lf 12953329821) (lf 12953329821)) (node (lf 5973352517) (lf 119859653066804) (lf 5973352517) (lf 5973352517)) (node (lf 1639378441600868458) (lf 945864779774967878) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3326247) (lf 1044926379994775590) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 9002812842170206535722) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 819734300642934800) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 1135012671428460598) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 972892974609006674) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 3195229) (lf 7231970451485188653106) (lf 11476770955)) (node (lf 1433647) (lf 95663149137944) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 105013293342740) (lf 51132995624981) (lf 51132995624981)) (node (lf 113038991888536552793096246) (lf 1098953083654111240) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12013756563) (lf 107212048072720) (lf 7969885255928744820796) (lf 12013756563)) (node (lf 101717107957927) (lf 9297978754052024352796) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567303803656110108) (lf 882786897200971796) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 68727329366077) (lf 666609716033650700) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 963883583041880142) (lf 9002984000946279481426) (lf 51131384569877)) (node (lf 1581247) (lf 1135002771930906670) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 97862910869554) (lf 16040911015) (lf 16040911015)) (node (lf 3227907) (lf 8560136008302017871892) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3277117) (lf 846777889042399280) (lf 9463472261)) (node (lf 1384489) (lf 7896044212248988041232) (lf 1384489) (lf 1384489)) (node (lf 129757137682628) (lf 9298276008120105762874) (lf 129757137682628) (lf 129757137682628)) (node (lf 62129454063665) (lf 6124949611188743929864) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155211) (lf 3244397) (lf 9002956961756329164850) (lf 1155211)) (node (lf 26941189333009) (lf 102260219002904) (lf 26941189333009) (lf 26941189333009)) (node (lf 1761367) (lf 860288693024784392) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 8117396129536604045320) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85771907383428) (lf 131954482479128) (lf 8117459212916736180292) (lf 85771907383428)) (node (lf 66524279119913) (lf 8855401011470265925660) (lf 66524279119913) (lf 66524279119913)) (node (lf 17181671640) (lf 909832139229970470) (lf 17181671640) (lf 17181671640)) (node (lf 141304224653501) (lf 7305739392490930634764) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414157133615939724) (lf 1080983770423492698) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 1080969475363045422) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 1098983324787834936) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457297) (lf 7748542319452104507412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 945863679390810160) (lf 10134560903)) (node (lf 101716168335497) (lf 963849490866536464) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813011087502) (lf 1117012567241195610) (lf 113813011087502) (lf 113813011087502)) (node (lf 16577896691) (lf 7969660047360073564168) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 3277175) (lf 7969876246530466807864) (lf 13892706443)) (node (lf 133603213631667) (lf 1117010363385823256) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777753) (lf 1044909887320743944) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 7748515291257270468616) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 31337759285257) (lf 1135014320159031342) (lf 8560262135479863541828) (lf 31337759285257)) (node (lf 94905178124558541550665770) (lf 92364614303784) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892547) (lf 93464864358442) (lf 1892547) (lf 1892547)) (node (lf 1007711) (lf 9003001976861882023948) (lf 1007711) (lf 1007711))) (node (node (lf 1564833) (lf 1080943082922508304) (lf 1564833) (lf 1564833)) (node (lf 1035945575395639430) (lf 105565330522164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 945863686705791044) (lf 16846266603) (lf 16846266603)) (node (lf 3473693) (lf 8560280123490093989908) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92918464454789) (lf 3391829) (lf 972892974139195440) (lf 92918464454789)) (node (lf 15772016811) (lf 105563585478680) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020456222074355730) (lf 9298276019115222040654) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389332) (lf 6789167505832317108232) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 720655664502898824) (lf 3359103) (lf 9002956965054864048184) (lf 720655664502898824)) (node (lf 64325255864341) (lf 864786796436111388) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961242) (lf 891789698409218060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 1062924286098538504) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 107215270133818) (lf 8707836089169320017990) (lf 10537361555)) (node (lf 68723570810909) (lf 1135012670488936488) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443613413) (lf 6375997488) (lf 16443613413) (lf 16443613413)) (node (lf 8658067577) (lf 6936777493816350752788) (lf 8658067577) (lf 8658067577))) (node (node (lf 1581217) (lf 6715371526736136437776) (lf 1581217) (lf 1581217)) (node (lf 5973254153) (lf 1080977167783411764) (lf 5973254153) (lf 5973254153)) (node (lf 16175177963) (lf 1044943972181205062) (lf 16175177963) (lf 16175177963)) (node (lf 3195179) (lf 7231952430489609371686) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 8560118005998136262698) (lf 1204359)) (node (lf 100617059377319) (lf 79170474770448) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772377291) (lf 9150666024534118629430) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 990910671653404760) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3318163) (lf 9002857882564526833714) (lf 11476885643)) (node (lf 61026184060967) (lf 102258474123288) (lf 61026184060967) (lf 61026184060967)) (node (lf 51133264076869) (lf 107764958093380) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130743) (lf 7305712368694143107080) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 1116999919636250640) (lf 1062952873400860732) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9297996768450533867548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 972858889748545556) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419772) (lf 747674509326467084) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280084) (lf 117660831105108) (lf 8707908156658962727000) (lf 85837127663781805736280084)) (node (lf 106115557171361) (lf 8855256906177794457646) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266164902) (lf 1062954527366152242) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326211) (lf 882786896194338836) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 1044936275599491120) (lf 10000375941)) (node (lf 31338833174537) (lf 927847086018904080) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970471896088716) (lf 1080977173152399438) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 141303419347177) (lf 630578719991365640) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1187981) (lf 3285391) (lf 9003074055346641010738) (lf 1187981)) (node (lf 1369121227842846736) (lf 117660629778456) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 103367511432038939215151126) (lf 882780300131205128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445145505848) (lf 7231970428395444469768) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85771907383428) (lf 878301993364799516) (lf 909834882237677636) (lf 85771907383428)) (node (lf 106115288719529) (lf 9298239962830412316700) (lf 106115288719529) (lf 106115288719529)) (node (lf 17181638816) (lf 1044940128051331110) (lf 17181638816) (lf 17181638816)) (node (lf 139104664395965) (lf 846753701128798220) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270351) (lf 1135039060579942512) (lf 270351) (lf 270351)) (node (lf 11953940565910645915652) (lf 9150512897748741242926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664621465828) (lf 909832140706365500) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277077) (lf 990873288056635412) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3440975) (lf 1062957271447273520) (lf 13355835527)) (node (lf 15637881001) (lf 1134986279256752144) (lf 15637881001) (lf 15637881001)) (node (lf 7583965263) (lf 1135043458425127032) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 6272640657369000624136) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 3449251) (lf 9002893914660080746552) (lf 1187857)) (node (lf 133053390700723) (lf 1135039055815114776) (lf 133053390700723) (lf 133053390700723)) (node (lf 5973401625) (lf 1098953083654496264) (lf 5973401625) (lf 5973401625)) (node (lf 136904835801273) (lf 8707745983091911983112) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84626873552489231146975240) (lf 113262784528436) (lf 9003002007648207601732) (lf 84626873552489231146975240)) (node (lf 103916399648939) (lf 864791195287994408) (lf 103916399648939) (lf 103916399648939)) (node (lf 1089999768121016514) (lf 1062954526829281322) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105595) (lf 828743699055116308) (lf 2105595) (lf 2105595))) (node (node (lf 1237135) (lf 6420169578360718196752) (lf 1237135) (lf 1237135)) (node (lf 7047012421) (lf 1116992771199516724) (lf 7047012421) (lf 7047012421)) (node (lf 16040943787) (lf 1044942878508122180) (lf 16040943787) (lf 16040943787)) (node (lf 3408159) (lf 9003056024455457079316) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92368171745412) (lf 3424599) (lf 990910671452045360) (lf 92368171745412)) (node (lf 1053944579064422538) (lf 1116978477548142616) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361344659) (lf 1080983764853276756) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028069) (lf 765686708812726280) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 87970662170760) (lf 3473791) (lf 8707908139066776682552) (lf 87970662170760)) (node (lf 93091568025198314593337364) (lf 9150368772665060474908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439131) (lf 972882532268441612) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 9002956938666584981512) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 1080971125435793466) (lf 8707908146763358076998) (lf 12550627475)) (node (lf 139101174472891) (lf 8855401018067335692328) (lf 139101174472891) (lf 139101174472891)) (node (lf 2007269) (lf 120952655151152) (lf 2007269) (lf 2007269)) (node (lf 17249050865) (lf 8560090972305744085012) (lf 17249050865) (lf 17249050865))) (node (node (lf 1384581) (lf 8855193839290336739344) (lf 1384581) (lf 1384581)) (node (lf 7047094281) (lf 136347495596084) (lf 7047094281) (lf 7047094281)) (node (lf 16175177957) (lf 972888583004946506) (lf 16175177957) (lf 16175177957)) (node (lf 3359023) (lf 882796791798988838) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 873778601320824964) (lf 3522871) (lf 8560172049193664806954) (lf 873778601320824964)) (node (lf 127005875314855) (lf 6863008529720864587792) (lf 127005875314855) (lf 127005875314855)) (node (lf 13624713357) (lf 1080969476168351802) (lf 13624713357) (lf 13624713357)) (node (lf 16040714415) (lf 1098997069152944216) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3309923) (lf 8560172053591711318066) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 131948911951896) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972254741) (lf 860264503768612872) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 9002812823478508863496) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 107214597963800) (lf 9002983988851651575868) (lf 46731190542357)) (node (lf 1515577) (lf 981890282352754716) (lf 1515577) (lf 1515577)) (node (lf 1810589) (lf 1098983322371915796) (lf 1810589) (lf 1810589)) (node (lf 139105067245805) (lf 76971183046668) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386186389) (lf 136347495596099) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595545760) (lf 837765193840148526) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121098345) (lf 882810542673657912) (lf 8121098345) (lf 8121098345)) (node (lf 3178765) (lf 8560172037099036901396) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 103359462211632) (lf 13221666949)) (node (lf 57728186064937) (lf 1080969473349779472) (lf 57728186064937) (lf 57728186064937)) (node (lf 61028197556295) (lf 131954281152596) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663541484) (lf 666607514862911496) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154255887) (lf 3482023) (lf 7969840217733447778360) (lf 3154255887)) (node (lf 1466419) (lf 113255335444504) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 909801897895477256) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 7748479262460251439112) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838675991) (lf 107212853379100) (lf 1044942872669454404) (lf 5838675991)) (node (lf 105565532897448) (lf 6862972514117985091624) (lf 105565532897448) (lf 105565532897448)) (node (lf 942187) (lf 860285396771553322) (lf 942187) (lf 942187)) (node (lf 9445872513900345000124) (lf 8117450174931155845132) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 516123) (lf 783705503086870544) (lf 516123) (lf 516123)) (node (lf 5302181895) (lf 1135002771931168814) (lf 5302181895) (lf 5302181895)) (node (lf 1117024664621465768) (lf 1044940129527726140) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3408153) (lf 7969939277134040809492) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3211601) (lf 1044943972181000240) (lf 7305658333200028598407)) (node (lf 1400875) (lf 9298140877041540218896) (lf 1400875) (lf 1400875)) (node (lf 1513271052884099088) (lf 1117005965339295822) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16309182643) (lf 7231871349203642138632) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 3219847) (lf 8707755016679445807160) (lf 44531361882121)) (node (lf 33538930286643) (lf 864783497901178908) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426865689) (lf 860280996711710732) (lf 66526426865689) (lf 66526426865689)) (node (lf 9187586568371679461560) (lf 7969885227341442498568) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 84628054252200188107210760) (lf 878304194132918326) (lf 972886377069412422) (lf 84628054252200188107210760)) (node (lf 9224227824150620029098) (lf 837761895305265192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 105015977410608) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 81369229557780) (lf 2056439) (lf 2056439))) (node (node (lf 2214830105) (lf 864776900026007568) (lf 2214830105) (lf 2214830105)) (node (lf 5436399625) (lf 1135009369000722484) (lf 5436399625) (lf 5436399625)) (node (lf 1941613) (lf 1098986074036666436) (lf 1941613) (lf 1941613)) (node (lf 3162407) (lf 882796790993518630) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006739467) (lf 3211609) (lf 1098999263142838320) (lf 1006739467)) (node (lf 12684976269) (lf 105564390883352) (lf 12684976269) (lf 12684976269)) (node (lf 1089990970752647314) (lf 1135039055815114836) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136355885498596) (lf 846751500763267080) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5570207763) (lf 878287698908119056) (lf 882808886426894396) (lf 5570207763)) (node (lf 31339772698647) (lf 85767544537116) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820175514) (lf 1098983321835044876) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16846119099) (lf 8560280116893024223240) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 117660831973462) (lf 9002956974950468698186) (lf 8043618171440365453450)) (node (lf 16980123837) (lf 9298239969427482083368) (lf 16980123837) (lf 16980123837)) (node (lf 7449927719) (lf 129755190755376) (lf 7449927719) (lf 7449927719)) (node (lf 2105593) (lf 828743700665794580) (lf 2105593) (lf 2105593))) (node (node (lf 30239724216359) (lf 6715398548333900709904) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532535098593296392) (lf 1117024657037197364) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16980484325) (lf 118753631862864) (lf 16980484325) (lf 16980484325)) (node (lf 3211569) (lf 8560262118987189125158) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p32940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5218cc39306310f461d783d0879b0ebc1e643c9875e0f221e5c3af079511fe1d9847e873b0e3c1ce439f871e0e7a1cdc38f07354afe1d792bea5a315dc91d438183ce0e028fbc39323ed1f0646b87c08faf1f5c0e352cf8a9a19ea3f4c8d70fd121ee44c887a9037235c40d52cd8c2a18ea965c17303554b261128227001a4b1e2a181faa58b20f446452c383ce0e82960c7b911914afe02e859507a14af606880cd003d4aee95d8487094212747cc52bba57612542488f9aa5773efc254914488fb0ecc23e52b9892a451a8a4c4a9092a45223e9c8330fa54ade0b686ed08c613ba1dcc03507714ad62c585bca5671844307855691ab235c46a52af9d8a38ec0c58e529c734abc71c818f032238b271cce51031638e2958c58b0b714abe7228e35031a3b0a956cfa122a612248a552ab9fa6455c2499190a5531d643af873a88fb197c23e40ad82e202b40d552a78eee17ec39e52a5a0b23dac249907488fb044c23e52a3876217742ab436187220d823fac5c90106150413388a110621fd2950c10908fd4a7e009801900e14a7601881312537005c038529980a208aa94bc5930b1e1daa94ac26b06bd0b260fa82c8a5270acc5d852918766042423e528f8dea0d82946c3b308f91e7644b879ca51700c403b5289875e16241e651cfa26a44ec21e91428fef162c11347998c66473c3fb429d817e0a72182c5810c960c142a082130f3222821b1c39106c54a1e1c886f506c54a160b981aea5071dbc3348718a503079405980f4855b0e54156527f871e079c1cd5277a4ee49ea131c1f30106098a93ec2a90c33187430c8556a4f707cc0418268a4f349e48a783e5225949e61f883d922d90e8e3c383a2a4ef47343cf4f1ba4ee39f406f8f1aa4ef03840718e32a4eb46a493a8bcf06562faa93ad1a9153149ce01e812ea4e31d7c3ab86e09e3309041198f18a4df39a474682351e0549b63b887189fbf3f7c11d9054a38f0ea42e591c724cd49ae0159264a4d30e44328865506bd499e0f9808904d149962b183b68fdb158c2e483a503e6020c01582690fda0eda41ec8971079498e2bc804103f549862bb867a8f73225c3dc525f866619c292ec56f0e6a19ea92dc7370cf91eee41887baa4b3147c29a52579de63c042488ed2a4ab4954253848f1ded495677984951e01494e2a5854d0e0146c62ca91b0a4a3049c0cb524f81961142926c38f0f0e07bc1cf524b8f0e14d2924c78703de0e82923c60b071a0acc05f829aa48b032407a43818702490e3bd83a0a48307ac1d0520981064822452c56111491ed607c87b4a47f489c3ba876aa46f1e1c91b523d8d861b4c3b548078112099a07cc8dd100d03ce07c81cd01e548ee01e81faa4730ac4501523783de14da91ac0cb01e10c2e1c5830aa467009c0118f3aa4630ebc02b80d507a148be00f91b505a20c62239c47318b548b647887f6a457073c0ed80f08f9723943e552298c66473c42a52278de21bbc2ab522583d6032407b52238baa1882910c38f0f020ce41d1521f871e0e8a0dec1bd01cd48760f580f8a43705a427847e781aa1f9a90cc6ed02da0d4290bc1ef0745485632f811305b1484e06481eb01dd06ce32785570d2619fa0d8c1b1039206ca903c541240e17a2908c2e9095203f409646e38c2a18fa36fc6e30eb21b7a907c181025d483643988f10f79482e38685e8a413008c06f80a4a3eb15e48fa52079156237444d52058c561792901c0d700e548062e385e4a3ff17242f251fd8e1e14e28fdc03300e547e641c88af919a22ba8f9c70f0ce51fb68f987eca3eb47d486751f78d42053418c51f58ada4394878c3e921e1212642491f391ba20d28f8c015001e01ca8f7c565005a12a41db51ed8cba1bfc16d51eb892a03fc09651e98d42053426447ab81d2238c47287aa8f6f22dc3db51e7909223743cf51e58d761b1c3b551e3827e1a1c0af91e18d6e477e3e2889911b14776309863ea3b707340e582ad0eca0c6a2f5c615055904e61c5813d0d120c3435b881711e22342099c6f309f901ee09c8011026501e603d800d00f1179e36086d10ed50c4e2c582510626016602c822a8a7317ac29c85e68c874754097463d8c7a1d6c32151d98b8e17a28ebc5570c4219443b551d5820a040c0ee51d3900e237446247e78c3e1142155c39505551d1630f84548e871d0c3ab87448f331e643f351bfa37e1fb28e8c7550c6623bc8e7c8f11171210646e88488f171e2c42051cd91ba1fb28e4c5c92391001600280030b92099a452c70f0bd121a600d812e8f231e44434478d8f1a22928e5c84d119a219a8e4c8ab0bd1471e20591c58f2a1fca8e1c5e9238321248dfc8dd115521463b886328fc3237c3f042a7872a0a9a3cac79510a146f63f088df0fdd1f7e46e87dea3770eb41dc47f1919a1fc28dcc109026d1ebe45f87aea36f051c0a5801ea36b05240a2801e87430e3c1d051b382ea13f28d8c05d045546be2088450a35b208c47888e0a357041c16c468380da01bc00f467d8d06151c33e51a9a3520cc41928aa4a35330341918abaa1ef18bc31690f6a233041c848c65505b1422e848911921160b9c875511985da0b7c8565091a12242f41719118a34f07340e981aea34b0f5c1f883ed1dbd468e8d1862d0c5241128d1d0470c5e44928d0c05500b207728cfc037026d467624284971f81) (ReplayFast.packedGroup 6 0x10b429a40bd817a2faa9b1c2590c794d863bb85fb0dc502f605e9248a6bf15b412b923aa6bb4cb413583a103920734995535b8ec24c6a9acc1cd07410b36166801ea6af15b42de53298f0a49020b8c167265105be0b78171003d4ca61b69328a6ab04f40af535388860f84319524383d6490a9a8c75109714d3e2d180670fd54d363d680e8a6971d643af8740a6931e9c45a53478ef21bd43a0534590aa11029a1c24d25a14d0634c876aa67f1834220533d8cb21daa99dc78507414ce63ad82ac8f2b1e543ed5337805602a299ac05300e54cce37985150e814cc6327867ea65f21141ff532d84d61d5c3ad836303a64c6a995d31b0ec20d8a994c6eb06a54c9e2ba91ba8d1f095407945418d1e1502992c783260d4c8e41884eea64321dc25c52e58ef24b9205ecbeb017a4c7e28f81e924954c7603280e8915b1e3445647ad8f821eb297ac51d0ef207bc29a4bf7a48e48b43d44bf18ef207b498440b180de02c40794bdda36a0c6a5ebc0c308852c0e37f85009543047c0ad416582ca065a50dc2570c7923e62fe863c817b2c0c05e8bea848f182497a40bd848e0d9c3c381ef243e0dcc18f833717ba2a845eb838902ce077c09e80bd143648dc29a84cf0a062fdc3e6806511f102f60f78787243e0c7c05b9237099e02f2169c6f902ee0b4c1b240bda43a03d403080bd0196057c5f887bd0a4e1e5a98dc26b05554c663e587d6a62f106421953158e3623b63e988eca62705b43768352a623066496d80e6a61f0324940530d80a208a20dec1bd03314c2e2c58228a613147429a530783d24962982d2e702b14c0e3048440848f091c3c38beaa603177c21c40f183a603c25fdc17d0dfe13fa5fbc51317f62fdc0b492ff823e065a97ec0b701e94bee0ac87c711154b9629092e4a5f300cc0fd52f781922e3297ac0c108814bce2b485bca5e3181405b8438a5df18241de8442a5db140c975c1ed0a694ba601992aca5cf1f2c3df52e583d214d2971c3bd07fd091e12381e924b2091a970c1690dd24b7e23184eea47348e40744247848e2faa96ec8550f512e3630a82aa96a7187c1554247a4360d1c1cb831f068a091c28185348fd703a491c8632848f498c5a98aa100d22c0c0ef8b8d25ba133c03d8bf7023e05847ad87c31ebe1fac1f48246a5bb2a84581807b17ee047c26e8f62a5b71ebc3e74b8d96a62a8403481df071e0d9c5c68a1b0a6e133c2738bf7029a047c0b087bf0f96065c0cd8163013e077407980c717ff00cc03b4b8d96a60abc15a8b8d17fe185414382790c760aa496cc56d25694b5e3c8883aa5ab1ba427752b7807a4ab62b681faa52b013402781dca4fb1e4c3ed45b98ace16e2932c1c7114148e63d988c2a45f184c2294071802a01c290dc38f0745485e06080e8a42312447ad520b8c2a0aa28f1c82306a1476e089865f05b5471e00688fb802e04da47cc7c102bd23de38c85610e351fd60f987f491eb0e4c917430583e20c12479c39524f923c626c91e291cb4aec9564139865604e2471c5612415237e29192b691bb02248e3429d871a0a7246bc3952529233615a9238917f0e9493248078b96201a44cc7850c7d225e291921a9113073c8ed48338f06485a163c02d242107d60fa82c685370e3414d426583e60992134c1f304d1099e0f98266881f0ea4207430d87160c32109c1f1042508460f88210841f07c4107421583e20852205c3a908150c261c58308860f0e2c183434f87120d3a14fc38d053d0b2e0fa82ca876f0e941db446b875611aa1e1c3a70785119e1d5846688df0eac2374469875611a2278c52309e1110629384408fb320cc3ec482d906620b240fc833103d1f1e41987c68f6720cc3d941c79132071a438c89910e11f4644c87d090b7226442d4831913222223d8c8990f611f1644c87c4801720c40054805906220123d3c8310f4d2036418880c8f27225c3c94861912e21823d2c8970f4921ae44b886a917b22fc45e4859917e2162423c8bf108d1fe645f87f88fd722fc3f5481391ae204a43bc8d710ed211646b8844916f2394471488591ca2212437c8e510dd2096472882490232394408489d91e222723cbc8f10f2d220e478888290e723c4439485591e22152411c8f11045205e47888168d1f22dc34748c7916e231a449c8b71125220645b8880905f22dc4174891919a2242426c8cd1099200646688008f4723343d1487f91be21fa42fc8df10bd1ffe46f87fe9137237444d478991ba1e22431c8dd10c51d5647b875491df23ec3aa48cf91e61d52450c8f90ea9227e47a8754913b23bc3aa468f919e1a3a2a0c89d0a81226e44d85408fbb22842a047db913e15020e3c7db038d1f663ee81c68fab1f640e347978faa071a005c79700151e4e3c9800a8f1f1e3c00547898f12002a1aac38906a90d461c4835086a70e241a944ef8a4613ba25bc525096d12d629284b48973149425c44438a4e110a204c3a9081110361d4840c880f0ea4203446d875611b28cec49f23390ee61d683b8874707bc1d1528f87224a3a950c3b32541499e2e59266a48b07ac92251ef874a47ba90cc389243117ae1ca85eaa5a715ac8dd42a9872a0aa220cc3b108310c5e1c9831686370e4c18d431d87260c7223cc3b308f10d961c8836486bf0e441af435d87220d72240c3b3090111ee1d9847a879f0ebc1e743158726)) (q (ReplayFast.packedGroup 6 0xe4c1c78d3b27ee34045e793ed05d234929fbcd3b07220e4c1c79353007a4fe469281fb05c615b46938341a7ee0d02a01c03f23754fd69fa8bcea7e70e4c1c7833f27e550062ba83b8a7ff192433853f3a7e60e3c9fe8d26a543194c95053fd969a0c9c54c53fb87260e3c19f53f99a760e4c1c7803d03f615b469b93f7017a0d043538d26a7ef1d741c98767071e0cfc36d53f387260e3c9f68d2527ea34ec17193f2a7eb4fb46928393071e4b4468082e127e70cfc69353f180664fbe2bb81faa7db0e441c982d705aa151c9f5c01103f54fa61c9839500a208929dec4d927794f9e1c486eb11394f962a683cd08eb11d426653e38efa16d431d533d8cba4cf29f0c6eb0e354e3600f92bd27194f7e3c192eaa7bb1a1c26a86aea7b7182c22e82b30c654f660f693d78f0614da99fc0c3267d4f563ac87650c754f4e04a808b086502d605a81e5035d4f460be86ff09f94f3e3bf86dca79b0314063801ea7971dfc9e253098ef24c229e4c1670dd60d429e3c51d278d492e0f7924aa78f1de4302837b0e814f160f48532a7870df41d053c18d1a050c18653bf83d64ee619e93b8a77b04fc34384b6a777417c1ec9054a7731e0490f531586da4c529dbc32b027a1a2418653b5829a13329d9c6870d650446088810d03b94ec60188130a75f003c00a8076a75b0e4c19b8832a7570e440b981dca753145c29a53a782e60d8a525ca4b08b211746354a4b94c2115c52553a58f0a47729aac06526a94e8e30f80d508a50a760a1829ca74314843a0539f8caa19fa2e0c1690a0e49422dfc5bf0a8617020dec1e10f621f440de539d84d60d8a9a6c1e1023a01949a6816081b7059c1c481e101b6064c06c80dd18431f543e0815681b71f343e487c10f2e036c0ab4179984205e416a539b808a084a1d1c61f07454e66032815e9843485461082d6a72704740ef8196a7231ba438d538782be49663e2881c981b20943df43038606065a0a0c14124b2314c60691238a3e4a12606cc0d0686303462080bd0cda147c381867d15760d1c091938702ea313c2829123033e3f4a9c3cc41017a2aec09183930cda1c0c33e8a41270e4e4c7b55387872602f4620866d0e0619f452082b31762085c05d81ad270e1414627939127320c7408391eca733075c0a682ad0eb6139c29951ed85b647b432f84fca7231d7c34d86a1252213f29c3cf4f01ba4e447804c218cba13f2606cc21017a310433687030cfa2aec0919387181a49d41608f8726a642329c3cc41017a19b455d81230e0619f45208393270e41247b5819f272701947479391a52a4e2e0188072a70f147c15a82b316da2ec410b938501764e1c0e881d306361d94156538784f206ba942c0bb06f24a1290cc2c124314c860a19320a4b31e1c92c5353820e0b529a8c14d09954c8629283890d1a0b04185881f11dd2ede06080bf176d4b9e42a887326a2110a58ad2bd05592c361d983b109f50e8e06a82ac853b1a3418541418e0602f40a08b23166a279c1c7878707460c7c595867d0cda2c3429984cf165602f453b829d03c6048c03288150f8a0582586c0bd071e0e8c18f8b2b0cda1c0c33e85030a262ccc374926d11ce204c14ecb2b017a29dc03d81231ed60bdc15a82b315ce2bdc0cc935d161a0b0458a41418e0602f40a08a610cfa2954285866d024e0a749738a5c853b0a740ef89d082831c0c05e81e12726050433e8c410a1619b4093829d189e4b9e289807b18510a760b486e905394b6e30487a90f622154460935291f700c447d80728a8310442a04c298cda049c7e94c27a5ce064a609d32110ad267e3ec885c8dcf23d42ab41418282140c92545418eae1d6c27f81d308a105060a0826186e649220a0c45d0e0602f433e87870a6a144c2a0826100f6267463c8141270e3d7a0a0c0bd056a0acc37381411779267633681271f7905064cf899d18be2dcc0a081991825150637586e918510986381867d03c202f496d906d0cda309c0b3854104c2065c9c3c11d15914b6e381867d03c202f415986e70a824e445de46e78e0619f405e9391184d0d4e07492db032d066619b921f0eb21d6c9c341418c12030429386eb02ce0e243b881e1058248644158823104a20c43e881c711c2233c27881650332050437388f70d16100c20280a324f909863e487d1104623ac1a9926d03e619b45de899f18f2148c130454182ce2d4c9c5825f18f20d4c92883038fa220aa14ec19711da49b2130c60b017e1bac1c487710f921f44916882311061e5c44e88eb248e0a741a884ef0606160437388f704c212c42a0538b82ce2d4c3f3825f08024e2a98ac1670dd64c540cc539383c24e4c62953978f5a03929c9c38f07460c7c3c380bd0a6a140c2898c8718fa05a49c953958f821f529c9c66d024e49443e6881305f14e46336812700f63ef29c7c8ed0e314e3613682aaa7170d4c44b883110554e260e984fea70b085c15482a70eca4e129c3c217055a4e160eb831aa707165402e83cea6bb0dcc9ae538184d62d4e06a8b528dcf1994373926ca6ff02949bec7a7107d4dee3c987f282cb046c0b25379884218fa44cc5fd11314dde3b18740a6eb447c7c684a922054dce0e980f6a6e317ec31f536f82ea145c0d7536d80624dae0838134a34f147c8d353698a8a154433f42cd84e20b329b3c5fd26cb4d8c974863c97d7) (ReplayFast.packedGroup 6 0x73c21586391c0e03dc7118cd10c5e038c6a64d659ac210ac6bf4d49a89e01f49f98d6527d235246bd4d6599e6514403e81db039e4fa407b8d649bc751146eb4d6580fa4fa46a58a49a89e375c524841f1bf1352e01c807d1a42510a524c76900fa4fcc0ed840108aa1d74a2785df0c7637b46668e030c5a10f40718a4899e75144a27807d0ed2076c3ae81cf19e64fa4077863b1a9633346bd8e2319f203746a6862d1c05330603e93e91a9a03740708cc09a9b0e3c51f4d4b80fa348ca214d499aca0f946554cf3a8a233cca27807d27e61da40ed875d039e4fa413e8d3d01de35146a98ca91a92337c06e841d08a6353432093f91a9533cea28944f00fa4fcc9f48cf31bae37b46668cf9083a50640418e031bf250b421e85cb0f3e21042054cf380fa4fa40ed81cf01de513c9f987690eba33cc20e864119da32e41f283f71bc533b664f83e519d933cea21807c99e3338467980e319e132e60ed876908a632e46558cc1197a18bc070843d149151563f987a51a5d514603e93e9289e01f49f994512865514e1598a8ca8a3513c03e93f307e20f646f6544f80fa0e4c1ca824d0fed5136329928ca89715a48dd54498d9616daa23c083010a3514a158dc8a8874fcc6e293e9288551166e2944387ca32d29f4c24b27d151060d48130a87f04fc9d991dfa3be056aa1ec2b3175150ee2b787330cf150e64638670a7fb13cc23c4b49a7fa2d22a1bc6a7017950d62a8867aa86733341eb8cb8a863003400b813486830e4c1c78340a85f0e441c98ddf282e362a047c08f04ed50b604180a4a8570e441ca94298bba026c13b542790f62282a12c5c9113550862e5840aa837092491d541981ba037c6b6540b8a4e030c0e34cf18ed21d7432081db08a633e46768cf119c24fe621e862f14914fce1c983952583165402e822ca4bf12ec69cc053079d34de04485cb081934d604280a89a6720f41db4d2b8ca619e2694c3910726349e089865f05b9349601f92d29a470104690c5792375340602091ba99bb497c0954ca782564b04338407da7e601f401081f9194e3374015941a994f348c653807d00064fcc1c88393051209ec1428d391a4234a42e494211a024d4c69282df0696349c1348257239a34dc45593e2994f01f401093f31a660964653802725a634aa699cd3707221da43ae8393071e34d49a98d2517b634cc13e828727f134cea058d3880fb509403e8d011a6634a4a1093f304ae09646939419194d5096691807d1a0234cc69494211a6b34d469c87690eba0e3ca125419871e34ee0a78a989a6701f4699828528320e0c69d541999ba348c69a8d3927e61da43ae838f28320374a138ca6a83334d46918d3927e61da43ae838f2832509e12c94259a6e502e31d940aa83334d4a0c8d271a02076c0e78ca701de053c4e0541999ba348c69c93f30ed2076c3ae81cf04aa095c65380ef1a6e18ec06e862b143134ee66e8d231a6a34e468093f30ed2076c3ae81cf1a76349c12a8257194e03bc69b863b01ba18ac4f2811d139d34ce03e8d351a7234049f98391071e0e140c081f703f209e41428d211a4633742e48d331a5e1e9c45a8d3b1a4e095c69b93e38ab6481269dc39107260b8417794189a6701f41c78be3071e0e545c38d231a6a34e49f98769284a34ec33e93e317d218ac69982571a6d509668084a9283550861c88393284134d6680839107260a1c6948d3528430bc417294199a763494a0bc65505ad34d61448cdd1a020a1c694818b039e07540d5838f15f901f61c88393071e4d4c692807d1a7634d469c9419050e50846904d3580fa34ec1c9839126a634943b1875d071e177ca0b807d0bbe34d41c887630eba0e3c1c294238a3a1cea69ac07d1a760e4c1c893531a4a0e3ca0c8d211a6a34e414394219a520b9ca0fc34b17b534d61c9839126a6349403e94191a42060469d85c9283e0a140d48cdd1a6a020c47193490151507e2ef8d3b0ec60e443ae8d290e7a0b9c387834b17bd506669d87630eba0e3c13e82791a72505e39e8d2905ce2c3e3878bec80fb0e441ca8b0f00f60604a0c8d2104f63374054807d010a505aa0cc1811a5e02ec66e4d2f810602a2587c39307224d4c69281cf03aa0e3c3cf91cd283234a45878d3904fa0a246908cdd0696499c69784211a6a06bc0c88b10961f50643cf91cd1a520e4c1c893531a4a0e3c5878cdd04f634841a592671a5e507ca108d350e26308aa10c1a700f5507e2ef87630eba108c3a04b0f9a520e4c1c893531a4a2c3c69a927b1a4201ec290803d0aee0e441ca86810aa209dca0ec01b026949ee1a58b178b9249ea587c09f0bbe1d8c1c8875d039e07541c9850303221c4c0d78741161e2c5c1608b04a8331e9c45a803d0aee0e441c7828704f234e469085c928320e14381941d0bd150661c1867d007a15dc13c8d210f3e47341428cdd01060a1c69c85c904ce1e9c45a94191a661794a0ec563283746ec6954d339a4e348c9f981db039e0e3c31582b31a6e09643658ca701de34cc0aa89c6a8334fcc12a82572826329c69b83f91a65505e69785dd04ed505601f9326a8270e4c1c794118d9e0d0aa07c5690cfd467e0d3919ea81b1ccc33e540b8c562fa2a04c4bb2521501e25d94058b120f3a9fbc10902694fd6381818107094fce9f98393071e4fd49fb53f99a520d2c69053f7a7e6))) (q (q (ReplayFast.packedGroup 6 0xf4a2054e1806204d29a8c6a126a1537e2b486cb256953762c285870ed54f0e0f393c2a9b71a2418554d98ada0972a6bc37904d65162a6ac1e90a61534e3b287610cc24acaa68c54f0a9216daa67c05b07955336a6683eb07be44b2a66cedf07a63b429f2c017028e4f92a65c5d5083153262e685670aad531e12d8078a98b16341e654c18ed21d940a584cb297f015c0ee54b9843a0c6aa5bc4a309523f3aa5ad4bf296a52e41f294b6a96b52fca5a8ecd07ba3b52a5fd4bf2981530e12a8078a97f52e4a5f94b6a98352d476554bfa9720fdc89454b7a96e44faa5cc3eb297152f6a5e83d707a6462aa5ed17907d24592a5dc57d042152e61f883d922c152de1fb83df226152d6a5a8eed07ae3b6aa5ac3e907a63b8a974c25925d10d06968923b0ada0d02a59d33d05b552c606581dca95f0ebc2ca9226925b24b42ab4b2b9122219a53bca7702462caaa56d4ad295e2f8c08e8ab4a95f049c08f8a98a95b29bc57e812316350bde16082f6a4870dfc92154ab8c2e155aa54c5130822529e2a085350392073427f94a58ec21142a51c0c108b6182422154a183de1e1c299549f8eb61d8439d549d8eea1b62a4dc1ed01e94bf606581eb25f952660f3839ea92f19241645495856a03a2a49c6550cf552462bb824903f5523e12a80769a3f15dc68f543785de50daa46c4950ce1522e12593f0a913005c16c5299849e4a62a43c30f05ad06a60d4807aa84b07cc2ad9424a90b18ac1a582911741520e05d807a8fbb040432687dca3f3064405448e3874a128c47191f924d552063358c7ea8ff191c338547d9026209a902c5c9240951ee083812ea8f3307c1598b9c86a707841a9529b80624a6c09a4daf8afa011411d8210933f193417e82c888cb19546d74441933e11021e0c46507821e22a3bc03f0ae246eaa3ac10705b551ce12a92f8a8e334bc9be88bea7f34fe441f546f8136177420c546d8caa0b6aa35c015083151a618e8342a8cf0c6c16b54658f461e6a3c7c7a30f1d518e1488210a8c315cc91d545f820e49caa2ec57325f1516e02983caa8b31bfc0be8362a8af0db455654518b8e17962b185e481e30724078544f80960842a22c6d70b79510e4128350a86721ac405542f8a9a08aa8f5c0850149102e04285c7081535261788d49031623243dc91eaa8330c3c115540b861e0b629fcc7bb02554ed635093b4a38702142e391c308154fb6138817b06b94fa6108927d857620043f14e0787220e3c0d48e06a40f0bf46724205852235ca101c1f10406081493e51f391aa209a715c2fd1b5937c60808df09c0f1cdc1c24df18c9a11b26f6d40b114136be3998d658ade1a026acc009059534ce2e485e89a3f1b3c33f4cff8d9e19f2104c07d03e21d8c3ae8393072a198c387873d171e481c1048bd88fbb0b2c40687dc99e704b43db883b076d021e69988c8809307c404380490015337e1c9838f179d1ed607e802d02561ed4164453d8a7a0b2266cc02d025933061188cc099ab359445985e8811f01f41c88393072a33b46a682d505ae4fb400d855104ee023c6798d1f19fe35641428dc31b060a445878daf04aa095c66a83f11c4d2c3e1ca838f05d62e1a047c39107260b5416b8551072a006c13b808f1a9a33b403e8ded19b22c3c1428cdf19c20a447034b0f99da3534047839307220b5c2a8839505aa006c13b8ded19b2177c3b1875d0e7a37c45878d429be30bbc03e8df10e1e381c1488d5e9c0f0bbc1ca838f170d37c61c78bec99b3177c03e87630eba0e5466c8d03050a1cf46858d0505da37c26f6c39107260b5416b8551072a006c13b93ed011e177c6a68ced00fa1d8c3b4875d1bda33646848d03050a095c39e8d0b1a0a346431d870f052218ac5e44ded87220e4c16a82d70aa20e5400d827727da023c2ef8d4d00fa1d8c3ae8ded19d23514142873d1b62381c6b04df18e1e0a445c74ded9be20a146f64e0785220bc43878b8e9be347cc6724ded8bbe1d8c3ae873d161e367412a825719fb32cc1f88dbe961f0e3c1788b0e811f35346f68ced1be238ac68e8cfd27d236b4177807d07220e4c1ca838f05ae15440478d571c0e35fa9f4d3ed04aa095c66883f11c4538ae67682891c5633949f691f384aa095c64f83f119f138ae66c82ef04fa337c03e8395071e3384703c291170d380e41d91ee9be333a41448dda9bdb33fc1448e2a8bcb0edc8fc85e49bc7191416b4d65907a47ba6a6c3910726505a6a5c045029e01aa6a4c4950c8e47ca679c2bf285d33b61c8839326a5330614882b685730a4415c408f87220e540474cb9892219c2524c6a70ce1238e2e488e280fb513c03e8cf3149232e467c93e90046333265cc07d27d233cc524807d27e632e40118cec9973292464f8cb90bbe513c3b481db0eba073c077863b195618ac6604a4999e6513c03e93f31a92292401394329493352465c8d4b289e076c0e780f7149235ea6a4d3e900f932e6679807d27d235246a68cb919e333c4013802319d133c665a802b193d32e603e93e9289e4fcc3b4875d083a48ac3208cf1199a32e464f4cf1a89e01f49f9802319e1353667e802319a13526a27807d27e635242158e071c460f746f84d4980fa4fa46a48027051233426a4c07d27d2513c9f98de299e7513c03e945119e635246b28d4d2886375a6a6c07d27d2513c3b481db0eba) (ReplayFast.packedGroup 6 0x57b61a1824f276a57ae0a69591063957a61988b4cabcf0cacae855e58a264baaae0c1cb2b81578e5c78b8315d257445c455e1aba62bcaaefc11d03be1dbc33495c491db1ba4284816911d9203e40782f4abbb0ecc9e889b2abb70cac5c155d989ce14baaccc13f0d0e137c1989598abaf1d6cace55d58eb64c1a580cbd5160230045fa95d18ede5742584c11d02462c22ae9c4df2b3157460ef84df023e199cae25585823a19a40b04a2d827a28b4ac289dd13c2536c33581231032204417b55cf823e2d3a550c1df1541561651682c113b928b60ef813d0d120474acc815b145a1ef41609584ab9b11c428c84fcaaa7241c19588fc87f711640f1806507f512d63b294b923ee0534a62959109990fee1de813f09ba2f5c42b87c1108a21dc0ac83fb092612d2a5ed4bd2aa5572e09e82f705820d3c40755c98a9a154431055c78e9a22dc94148ed832e23b494155c5827a1a248ef55c3839613220a4c319062e052411455c183ae03d2adfc36901b556f60e483a0ab7717e439d55778a1655daadccfcb006e526aadbc4e526a156d62a98620ab67059c1b49250a4b30474160815b24b2536aad8c59f0d6d56be9f386eb06da238438c55ad8a4a4b8437495ab910a233aad4c50b06074f241b681670605569e2c285b6ab4b23542cf86b4ab47030c97740ab8b3e02aaa55c61b2955568626c955783c6555aacfc51d0e7d565e0a6959727693e9e7cd8fa707b2393aacec51f25d53f2e3b486429f933f2c3158fc8ab3707bc9dc5599824619ac8ef55978cbe0c72acac4c9098a052c1e6559387660ebc26255918766197c2ab4199866e066410b8888ab1f216c977558d8a2614d2ac5c51309f1304e22c80c118255626091866b02c1561e8db84ca8d73194c33f46b58d721d2435a5585902e536a5bac66b0cd22dd2ac1c8e1250521f6265887d098956068c2913d07ae457aabfc12315c555f6091811f15d1304e0a18c12aaf7199c3348a9aaaf31ba40b495778e3255d64768196aae719b405e55718cd2199c5a7556f827a2d5a609c3bd0d1a304a185c81b061555b687390d907ae432aa5ed4bd22b60f7489a45f78b6217daaabc0652aad1e3e3c780a8a3bf477c359556b863e0cdc3598689138517de2fb863c869f205c411830705220d3aab4c14d0639559e0a184b6aacb559cab28b00aacf047408f8bf4aacb048c594556386721b6a613c167184d2be657c811f17a155867a486a71e9553de2cf94f6aabf38dc7a483f11e75557608e8a76aa9f059caa7555b8a2614ba609cc130885556623184b6aaaf04fcaa6920d02bd21f60a3847e836f04f41de868d097221e443e88590f8e4bbc0db815eaaab526c21692ea97d707b43ad80cb17d603d2aa9d4bd22855536270813f2a99554609e94daaa9f04f408e8c26aa9b0ef4aa5c68709714c863b89320984f077c613815aa4f3070c22151a5a4f24692aa4c68906561adaaa3cef90c563bea9cad39502b5551608781dcaa871c4c38790f48787160c1e155418522201aa9fc17d02ee11faa9ec14d063554ee27286e0aa731f040ae5537a39a538a1c0c3810cf954d6a70801700e52fbe50c845917dd45de781915907b245da8b1ceef22820f648b1544f8b06513aa99c1cb0a6d40868658ea907b2436273bd01d20420f6473b553189c204e28b7d16f1df63b941ea8ed6a2df45bc89983e322a145be1ec83ef22dd1c7636b85be836b19a43b887cd0fa2235447592830e3a1d34a9841618d7223643e2815d82c206d40ae55318c561ac2a97d2bf24620a9aa96c3cd01a20a9aa76d51700ba53b2a95ca21064a284aa94c1770d05549e2738536aa4b5494a9389c1064a270aa93c32b0662283aa92ca27017a0c8c4e855239c663cd41f88f2ca1ef43dc05e8bd506562a7a87bd0f706620c9455550f7982e0c8c56a47b589520bf432487b4a1d343dc874862b21cd5486a908eb1046a396aa90c24104663fcaa8fc4d509b62b0a93ed27d297554768ed831caa37146439d551982fa0d92a8bc05d0451478634491e126a930de22c8c36aa2b19ac09184df1f9952063349480a34b3be48d28ed0aa273b9c78283d71db105060a08c8caa23016c26083cea6431bac9904fd58c5645027ddcfd51f75508e3b0875b284552de7cf94b71fad3f56317862d1fa93eee7dd862b1f71543e0918a38aa1b048c33582f8aa171dbc33486b2aa131dbc344813d24c9541e42d88d88f3b1e743f9532fa37a0842971d32f10ad210e1de92e3097221cc42154f78ee653daa82c1ed0a6d540e0ad81bb032554060eb80eea9ff0f941f89132a9fb07ac90f526f848249ba055c6890d6d029e0558003014d53ee0299288a9f30fac88a5003a00608cc78254f78d1218c435b88d5117553d606482a6a9e7314c5f48331157153c602983cca9df192407e82caa9db187ca6254eb81fa525aa44c30f29125062a74d14307e23bc23eec3ab0fb950fe26c943ea5b7115c96d48f58aaa23d2524c55d149147e604191f89a9708dc6a54d498ac235229aac1e326a930a62858c28a9931614a6454e780560eda8ecc56323b14bbe22b92eea5c3141c97054df84a6537aa5cc149297111d634c8474a7930db49e453c78dea4f1a9d4c1e927514dbe0f4936ea4d70e94935480783e6201a419c38f106548be065922ea9cb07240e980f4a9c7020c2e48266a883)) (q (ReplayFast.packedGroup 6 0x492419b8a292b0b133c91b4c27817a279c53281df023a486c924831f066e0dcc5138c271466133c16094a10a060c0aaabcabd06622fb2775cbb3170e0dac5ce48f586d6307a300c6010aad23c63028740815f1d6c12b80af050a0e72408ca8705662a7a05cc2b3173102be408876504ae23c4a5c85b1028a161405c95b511ea57ec05748f591ea3bac3099585124625fcaab897aab0b1d9405748f58eca261405740b984ae1d9447894b9028a56142d88765121602be95980af017223d2ac2c14527d2051450996071fda095c5848a390cd6048ca418f86a8a7044c23f544b9d6a0f6486b53e99426290419889c6a2cb450c8b283d91de14ea662080bd0cfa575c62b4e5bab0a302a478c585028a20444788e5b1dd73bac27094529dd7133c309876515763bac26b91f1005e53c4ac38c489cb7396c27093e89cb7274426e8a5491e3204430985b10c6a1d843ad88f10a3a14d439d81c9015e02e4a25842f29961ae409948f1902216c493a82570b32027c9d495e304b2093414281f704f602ecafa80e31cde3a8472d82912bfe252c47855f5a17a3aa403295feabc7184c05e867d1872315c62084592baf19b487553a99022184c93a81450eb6181c5208a21138e290c51b8a1307161a243b795df0a4e542c4ef88d1275222743748a3ca72f2c84604c2b315dd301662a82b3176523c60f186130eca01949cb876f11e247846028b0718124acc22c93e5180e04c408f8f7ea72f01940f18c0f17664e5c61d43c380960f0aae5c02f00e556d62c285b10c1e184c25a552baa562902ac2c2b317254e5e9aa80bf08b24e5aaaac6690cd6295aaa7ca21148628e4ae889de94530c7c1b3837306fe0e5c51455298ee628fa02fc3c700bd478e344950b02ce1bac16091e311a128b6af18a8694532b5405e814105662bdc5cc954f1745287e5f482b3170d276e159877315de2eccac28b86849f093c3b99529145a276c5118a29143e077c28581b52b6554a650789d9142e574450e550383be0474a81419b93be284c51c94ad1486077c285836f036a066aa8fc1e90a6d54361ec9170a8a7136c55a4eeba46e184c77584dd18813bae61c806508b23baa9f4c4db13954a4e33495caa4bb3fb42708b08a02318d4afa4c27944e02f44f38a33027a04741b48c26988f28ec5d582b3188d3fb6520929318a52aae55582b315112b5656a8a9105662742584cab928a6271a57ccb0915f130ae0e5831a849f093c5304beb8522275a408c1f92b4d093e4f28a63144a577c50c4145828a17f4127457b85820c0a127d5f726c60516aeb95f71022093c12a8144849f093cafb88112bea01b43ad80b72c2e5314ae495f317d62b5454f857b2482490c92e8ad70cd20ee4a5e4beb9022547cafb881117d601b4af7824f2bea2aec1a1859f1fe609f480b829115192fae3ad831f29fa49d2127c75b2b3a57dc4088c2b049e05162e687610eca2fac0a2424f98562044afb806f00da1d6c3b2824f17d65314ada955503ae4f34a8284e7063a044c9da4145ab9218842c7828704fa584c18b81d1028a0d8c16d4c2babee2044afa806d0eb60a24b0b94c52b9257cc615950d21ee15ec920924324ba0ee45809481297915eeafb90f710221734310857b00da5314af780d7045e1d841a1828704fa54a48c28fed202242ec148804b27d15436408875b2c222044afa834324ea5432af8c11d1efd543603d94ad1f0a18bc7bf4c2babee2044144961700c21d84a8f92752a1a305c143827d027a54a4615551f8eb65842a86d5f7102257d414496172be657240f68761068649d4143827d2a52543430280bd2a3e19ec861862f2115543616b82d52b92032ca86552986c60d7ca94810f2be1572e08e86eb2b955516375834f11a154363b48c6b82165512408d5f70eb6204412a94fc985702f459a8bc71856586463548118eb65674b0a94f32c2a2ae405b96172b9257ccb0a961b2bee314c0308be91642138408e815d0f7e2044a868c3eac370d9cb0d911cac330e240b381df023a149c0618c20ac2b02dcafb87652c325852a94c17b2a515856b0a95f6ac371d843ad867f0e79586693a95c12c25585e0f680cb01e9584e12a9612812f025cb055615a5d20954874561384960c6ab08c2872481583e09e8306a22f445c3159114aa3f547c05e555daaba18bc3158eeeaabb3bb43168f02a23b44745f454698196113a8c2cbe9183e0da45904a77aaba29da76fd18528d20fdc1ee8edea8d33be41ef916c84a30944a34551faa3e2c8ab06d60d07da0fe475b560da20e0fbc762551f86de315a88ecc5506de2c8263ad11d22060fc47604acf959e135c27084dd18e92b3ea8f8ac909a22b3ab05c5d704ed457ea668eeb227a0f648af51859dd646141f2915eac133bac89e83f12309581e2b495a6ac0b16341e4550183965402af9c5432be5580e172908cac033154590836d183d421e8638f7b05d2421aaffca9914de0dbc55e555daaba049c56455fd8cd655ec56546e7a4ea57eca5c86e6ab0f564cac355fb92aa26141988922abf32f845eb8b86abef02dc07955f58ace569aaf9c5450c4157c62aa82d8ab6b153cada55ef8ed21d843ad95eea2ab0d941c24eff8b3e3bfc8b983d922a9023632a92608117023404581dca4f3015c1e644b98d0e0ef493c84b888ef11dc27e55efa52e08b29b9c1c926e5) (q (ReplayFast.packedGroup 6 0x51405589df1646184c308860f0eca2c9458c8afd066219a403295a1163a282403d867d295a3e1c72a94f12bd9058e05585fd141211c40b180ab0c2618443078607096a0e14373831f2bf60cc493a855717c20b3c8fb845917ca55341de887910b257e2373c4b506ce02ac238816309c220443b7861311f216643738669023a1ad40b088d901ba1f443e295028dcf2f8422c807b0cfa52b45f186671f7912d60a280ab0c2228242388163015e2044309860f0eca0a340fb89dd063e0cc493a86e717c212d4032827123e22f94b028bdb077a0db475c49dd91f24d9c12b8f1b11db3cc406e8ea8902302ac0b184710c22183c30985f717da0474aab8bb31876181c3b284e100ca1164ad0815d18961ef442a807b0cfa310c5eb866b07763e1caf68e5488e3058c0ef80ab0c22183c0a293e911e227743b78a091216284c2ab8669023a23b4a1f8a3d147611c4aa7867d1022534c1678384941317dc05549dd828a290a408d555102123c6521836f1425058e055875b0eca261462b88f102c60c7c05e9275023a0dbc4ee83850bee4acc16791f70632072ca9349dd863e02ac3098c3908b21844307876503ee07e4373801b24e63e2a0b1c8f1130a02ac3098c571872116405e811d06de17dc95989dd070a2edc0ef8bb114120b3c0328a23059e0e3429387610c0e1d94610815702c61ef41b2922d10aa097c221829f07760ef40fe95971891288e3b2813b0632094447c4a0986864ea24eec613187211640578f37217a037412a8ebc91e3051452048438dd61dbc34482c1119e20949e44819aa0e2f5a408c07b0cfa3e422e0c04b042506d61c187610eb6148447840ababaa02ac0da8337243506d605781451fda2c240da85c1143e0cc440c939700f630fc26f860528464f1c28e8c1f1086141c4088c4c908704740f195b31e221f3406e9538903305145848fed036a02bc2e08a1f06620acc9cb811d00f650f426f866b0c0a508c28e88190a0e20445d648198ee63c447e880dd0c5605822e0c145161206d40f18fed143e44745848fed143e078c1598c05272e0dbc08e88ed175a01ec33e89dd28790c2e28592fe849f019422e859f0d0e04fc42141b5828a28fc0a281b514264fa458491f31fda277c1278a3906161f342e08a3d0c0a508c408d4a914510c2e33584df2b49093e4ef8a1306d24f1c51541b5828a2c247f68a4327d2284c51f866923e654a44ef811d06de093c0da819703760c2c0ad91df2b8e1efa185c4df1471093e2858a388173277c1b68a2a8157051430395d706ce51e41b9837f015602e4185881115560e2c3448325103229d45588ad705821bac3b7824e90330c941598a691516478c54982c10dd6133c9e494a11046140cac1430b83c60c2c40c8bd51616306408e88ed182a01ec33e8c1113bb144c614481983c60acc5758b8317222e6c1988167172a142c0da92508617181c1c5832b0d120c2c4ee8a09166e2c4c3b782c10dd6554440c881b104a227c0e0835094130cac0a08c2d2ba230920a0c11d027a0cac0a049dd86562c02185c13d0d120cac0f1877305660c2caf08ae886170acc19581e3061657444ee811d2bbe133ca508503036a065c0b38b9e93bb0acc516430b827a0cac5c78ba5023a050616081672b7e55443a79443103102e656a81410172305a0a0c0bd06160acc0f78140861704f41918ba315ee2f2c160811d279256fc4138753061502ae3039525144e02ac4e789c3137627044e289d30ee60e2c34482c10dd6093e9e48827104a206c46781c529b502ae51395250156283c03d867d049e288c26795148157289ca9280ab143227945048a312526298a055ca2709c204f451386892a4a02ac4eb89d913d22774a8582c12a8902ae3b98a332bbe27f450895f311a202aa519c1df027a287492c8a34944f2b5405e8a2713ce28cc53281df023a0b04ad48a54a8f3575c0a28fed1612396caf88a1f2bc60dec27081e3027a0cac9cb811d02b61ef440b9551058251e2af1d5f1143e05145848fed1cb61384af18c04abe7205c41193b7052205c2af8c1451612396c7f695d7142657c41bd84e123e604f419589df24b228aaaf8ce5b1426290c270832b2bbe277aaebc0af028a49247f68b091cb60d0caeb9249143e2c24195807b295a3c2c9cb80e12be1578e19595df272d575e0a292491fda396c509924923e60cac344813d2a52574c51c5587806204140984e5b9cb628820cdc36906d62c92057c19b015e23e2514d5c92be619fa0cdc0bb03364bd40a2875b1452066c04f87611612561c28e93c70c0a1d041b384e1143e0cc40f19397023a578caeb8c1eabc7287c08e81e305662e74aebc16703261f343e0806502b9561e0a28b090eb628a40cd809f0ec24fa428e93c70c0a1d04a1183670cc6138458491f3142628fc4ef8a2b023a059c0c995a50f9955aea1e8c3ea3e7077c4ef51e394d22a4c54591e31511066e0cd89db850a49220cdc1451452066c58484e1143e078c4ed911da23a30149cb811d11da3134289807b0cfa30a461f49db943e0cc4032859f13b5066e0a28a290336486c924833706e648dc2679587139e26ec4e089c313a627143b9866905824f248f9956aab0f49241b9924906ce486c18f824e984f077c2bdc11d0af5066e0a28a29013e4fa4584819b147d28a67f692f51fda2b5404f8c272436) (ReplayFast.packedGroup 6 0x2ffab1fd63f19ae0fdc71496418ad63402b1fc0351a4158f60c6850eac77148c29280ff08d12236420888cac731e0c29756378c9a0b22a8ec5212a3958d63bd839c84c70d2c1488262ac67171c2065631a5f2150c986562f8cea19dca55562d87261a5c3b551e189c24782aa4c4e12a91589e02e9626ac5716bc2d48556a03f1a5436d501b839a114a739d01b203e0f94739562993da019453e5487a67a521ab13c5950799589603480671381588e34e84caac434cf416b561f87aa3a0a74dce9b1d2e0f5474a561dac3a268c4dc866b12b95876ab989a10cd22562ab9c6672ae5586e32d86570ed5586630a8898ac2b17f431f45eba512162493c805d0bd546b63b786eb02e246b438c56138dd605c48d69282ac231944327876aac1715dc34055ff8efa1b8a6d4cda903b9483608f84d302b6483425b55f98bf618f2300c6930d22155a2f9c5f30c0157d61b39248abe707b43c3921eabe3075c229554b8f06190226cc13f09b2552aaf6c78129f94e660f19398abd71dd439d46338ea218caaf1c5392692029aaf0c6752939577e02d83ceabaf1a5426555d580764b4aae3c54b0aa211fc00b83cc945b28b4744907907e241425a0cb4116d555aeab58a38945b28b41fc83ed1d0156d62e88418ab530f24b0295a58b221daaacbd4dd0b6d2dd65ba9596aa1b454ca868efca897512c8704a1f943e284a5a0cb41056627ca25cc4d5097156869c182ad0c3e5812a5bcc29229252daacbc0bd16e619b45c04bef8b3e2d4250acbef08ba115c50a558387620eb421b4a1b86d6307245dc773143512e630487730b3e18cc45d88c110ee12e2a21d4431f7155d62a6867eaadb15a42db854d281d555e43d84b990b612e2aa8d04d20ce12947af554fa5ca19f2aa6ca350b1216da614cc2922b555162a69278a447488c829907f09523d92a9ec4a5209d01d603a804d00a6114a609c609182554e65b9859f16e12dee2cf85a316f5549e829907109263d92a8ec3832a2f18143a1551586fa4902a83c14d26a247a49dd951caa0709241a354f9a34640faa76c7610eae18faa69c5af0b52489a2d8c5ab0b62489aa60c77f0a6d524e3be8640a8f316242dd5171a3320f948b854538b0a5122a21cf9707ae3e8a9d6c3af275950f656f8b6f06da2d72a10d0cb07da439a514d56d1452434c1e990dc9a9700946a54d4980523522616c1a7185947ce0f191f297af18345eb53e58d324f929eec6a12a794eee2ca951688eb051c23a42098ac20822220c52708810f061d383c0a69f11749a7458f8b1e53b29d6c58d0aad26be008801700ed05fe27b817e934f269c4d7846313354ea6af591e8a2c3458489483e1227d45861f683d522c14e5e02994c4a5ff0f541f683e722c14a9647292bb093e12147e2529380623f2a92cc3d307d24442928c58d088a53c291ac50d2327224441c4c29a326124c7eb49c9985227249525223a4463dac2518f5aa447129c2529058a42307b491a51e38b1e089a7edce7d206e08ec7ed511d8b0a417e2b685ba98eb583463a5033a06e40c41f88e7c9fcb0fc41ec91789fa316942d18c7c9f830224a104f818912126c8c84f11894212642438fc09def3df47c384911f01313662684a9092643ba626d0d7092a4332624cc491c8e39342488e549893312425484931ded312676c84951d9d30b601b91b898534a9424a84a9209d309632386729843118c08f8fb2946b28d48268c211d0128d651a8c2107a63a0a51aca351d0930861ef83eb2095306682e905107b23a2260bcc1707ea0f9c7404c179d0a0fbc8264ab7956e4192608ce8920f208ec7f24bb78ace16ea592cb25166f3a1483483f120992c9659283e907ee3a02592ce8b07d64152591cb231d163a0c1eb8e8096474eec1f283f120952c4e8658ea907e2439a555c3c9298a282455584f729812c2e7cf83eb1ca52c0656a8ec51d6e0fa475e4ad595aa0fdc1f890fe95ab53e48834ab79d120fac8284ab1888a488a555d4c51412005c23f465f8cbe514a3eec1f306961f7251ac3d920b528ce818903307b239f2516ce8b07de41524e1ca2d138641541e9905e945b413482d83d720d128a6ab683e907ba4322513c32b2b89288e088847a9437167c3194a098eca1634aca960493bb3f042488f9c939348447b049c387ba0fa4825484382a23dea419c0b708652066135817306f20d8a408c6e902d2142427746e7aaea1c6a2fbc1090cc112d633482518cd6310a0ddc56f2925058e602836f272d025e3b485d704ee025c04981dc815f536c0dd8350815702ac99280ae828b147421c40af815605142fd80af03ee147421c85f72375051605585fd028a12d40554145828a058c05586130c22183c0578abb124609441c281f90aae1b9c2fe828c8dcf2af455686eb07122acc06085270ede29bc303876504be582c0b8801510522094a6287f9119e1a1c3448a8d156e2a9414f81fd2b2d094605585fd1412058c0a28abb157a1dbc49180ab0c262acc308860f0c0e155c31e85990dce0b3c5468a9908b219a41288ab7077a20649ee42518eca56d40a682508dcf2aec55e861315660d0c93a8a9908b219a433e90ea828b058c0558613028a181c4dd89bf13a2274c4e4838d0a4e1b9c9d692491382270c1b9884313891b9e0a289c702c702ac2fe80ab02c612d650d883288e304f4adf416382c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0e1fe8cd70f86144c291852519061474638866719091f0e1fe8529012a529c92583fd082f149c2928c3287fb025422f808b19ae149c2728bf3189e317c1fe8cdb082e12046d98c6e882f114422681cd078a14d43c185b687fb317c66b808b08be133c04a84e517e6313c289851f0902493c22683bb09762ff422f8cd70a4607040dc81c519162b4c5998a5d023e11740328c8702b21efc3e187cb108e0c2c1fe870f076a17f420b4c5f99ae022c22f809509ca2fcc62785230eb64c1c62f8cdb0a56144c240861317fa321c5698b3308ba047c52e8d1b019656e25feccd70a46199c3358bfc8903149c291848098bf149c29195a72022161431186130c2a16f40558d6b1b0215842f186670e1a319c2898d76989f1474984924b19b607346898c4f19421142627c5270a4630d25f9cc4f09ca335c29185130a3a31e463d866917e51bee528845d18ed1bde37b86fb0aad313e9258da10a4e52a46184095989e104462f80950a4a149c9258c3298bf313c20880950116335c2938de71bde13946898c5f18df55cc6374def9bce313c208809508be022c66b852709ca336c62f4de7989e104404a845f0116335c2938de72496336c6184de7989e104404a8527249630c46d9c08b0d46344c9258cd70a4e199c61d4d13a6121de437981cf2b76565a627c0951a26492c6d0924b0a46313c66b866b0a462f9a6d0c5231879358e6f783d31bb134b606584529a270254272852899b7388425184a7191f3764a018d1a914f586c23c45298a4a148c9258c44812b149c2918525012a108c210851318c214a44538c8108ba585c52c48a78a46149429391dd18c116ae9268c44882f37742488e12812b106c04a841708be376404584e50b6e16fc2c48dc707be096465b4417812a117c20d8dd90a26105c04584e50b5616f445386150156358a453c52926f116ae2c485ab1b8e0f7c65b93af00f248bc20c4467ab4e16dc2c48452812b144c20b845f011614ac04a81d30132106427283d308ce114c6508dee88cf148c66b851309ca105c295809501320fac28f84210832022c25d83c508ce292445385b7274a30f2233c4a90922344cac38cc488931d9422284cc812b144c20b8cd70a4e148c23384bd0892106462d800f012a147c25491b9191e0772224c467097611240ed876908a511262898467097a0774a58844901a612ec294961b08fe004403983d307d632ea233ca4908cd328630995a69657130422381dc9493147c03d446799ae15942118a490922119c3c8883b23de0edc0158cda9493229c04584e507a60fac6f38cc50b1209642de48b18a4e148c62d48a788be335c7088d1b0922119c3c88e0290d30fac667486581964a02430c00f10d1212e2c386990aad105e20b884a90bf1ddc31f484b99ae149c291841309ca147462d848198ce199c634445f91621204650886507d221846758e2907d218a4293840710960fdc42f8cb708be014c017920290c322c46508cd710ca0fa4314855d0a4e0fdc65b8053238229246d086a71656169c43088a6965708fc6b1486190c2591c22f48b181163402240c4811162022c1dc8db291630fdc0458cd71162129c1dc8d2c9163335c43286290e1a156444988b10a71231601a9334890332844628cd710ca0fa4314855d192e3754595870d1ba2178c6e583f7090232da650c3e901160f741fb8dc7077232ea462c3f307d2374c045929090cb231443283e91bb9219665088c519ae0fa41fb8cb707ba21946e3563f87ba371aa47c3f7196d120602984bb24be516c2a68411088e120408880112c89328646283f307d2374a462c8c50856109c20e8ca0a5230fdc1dc8cc89943022c65083b919ae36cc25383f71a5936ce1fb8cca9943022c1dc8db307ee32826d9c3b91b6637841fb8cbe9b670ee4427889307ee332c1dc85230a1e0634696d403194931ce449850e807700ec8dd48c581160ee41fb8cd28b9717442ab440f8a4e148c04485cb081d228e14792c090cb014c2ae8d630c5e47046d086a7047e231452485a7114603e44318c731ba2497c25d854d0b2a11f4948928d1a5a363468780fb05d22192639c5230a4a191c24a846f1a1e03eca704a498066014c2be8d2d049601da462c053238236842cc8c731ba2191c2338863118a292417682871b6531ce292925f09761634aa58c72a38300cca47457985de2922045c5790115178e2e384072382178a446c407111a15629d8c6950db138a62118dca8117022c66b4de18a4e148c6f0486585fa525a2acc5232c7d119e29185250c8e119a045c5490ab2150c29185250ada21941f583e907ce0f4c6678c9d1c3637bca78951100a634e425d8e110922191c233879110764ec406583b723de00840158d1b19f6022c71453b180e600841db48658ada37641ee83f71b8e32dc02991fb0ada37641ee8dc707ee32dc1f98dd30a8634e425d8dd10c8e53c402995110a4e035c06596491ac618bc9d8886510be117a9d8c5230a4a11bc07d80ff2762343ab24cc970a9207940ee803302dd591e0708d629657148c2928647091a591c5958466ac8f148c386848d0a19022e04580ed2b9559160f680729be7148c29284910c8e37cc45f563f8e1a1432714c01f01da47526f9d2d708cd101e29385230b8e101a6f0c0850811335eb1f8de107d60fa41e98cd71c5237cc029964384b2) (ReplayFast.packedGroup 6 0x1394b0385230b3a0fa41fb859f1ba232dc56884c1260e4a4c598811f1a1d16766ec8e1107d6124c2458ccf1a363884018852b260e3f2a1adc3b108920f1404a808b0b960d6c25d8453295615a422f435b811611241e285cb06b5166e2b48678878b186c1e2845286b70254272859b08a60f141ad459b8116184c222960708bf358c1f4963e86b7025422484e50116114c1ad839308be503c6ec8e1107d61e5222fc09508a612fc1c9876b078e139404583e907ee374465b84c10a6a1c8433e435b88a60f1c04a84e508be0fa41fb8dd1196e0d6c260c52b03da3754039848f0062343a1adc09508a612fc1f48c970ed617642cc84c10892022c2918535165650ec39086391bba1c0431493ab06b62b446438b31182a32242ce95d088bf025422984bf0892022c22f8c971bb2166c3b5445f812a114c25f844909ca022c1f5845f0ed6166c7088795999e124c2458d1b1c4200c42958b2b23aa0684098459b8bb20ec42b4855688bf073c64e85350ad216dca1d91dc8893025422f84e50116166c22487952c211126291808b0ca6155430984450892581c64384750396117429a8a5d082a108c20d92110d062dec6b1459b8e9607140dc85230ea6022c3298655099e198c2cd87952c22184c22284492c0e4ed40e585350b3a477c568859f0836358a2cec59d06560cc45e947958ca6195432285230a4a0e3c1c9807d1932324c080846f282621b464a880d2352267a2cdc08b0caa133c2cd8523260e29cc0938a9c8b3b0c7c8fb8aa9064a2a722cdc523023e048c2cd831f065647dc5e9459b8116198c3a98523037207143a586b311b21f140af939900c24c1c4f192eb0846484222fc0950fce1144309808b0a8e514c22f86450a462c0c4d589ad09ca321c1f483f70b3a166c5238a5b0f2a372a52dc645280232fc3cac5c70f2a101a523c08b0a8e514c22f83f707d2291c52d445f8116194c32a864508bd291e045854728a62c0c2918c870ca6195432283e907ee16945998b791b1a02ac5234b038116194c32a864508be18a41f4862f07ee296c5998d8d148f291c5814b338ca6151ca0091bb084e331401f8ccb091e3292581c5230a4a372c6e88ceb020211bc8e58de0948f148c2928a470856372c6e88d47020211bc8e5840e94b73774a008cd2948f0a0c6c0445f8a4614946fd8d951c2204042378867109a101c2078de11c4a35541418cfa812b022c04a8a470eca117c32995330991117e3b295930c2e022c43e845f0aea4eb222fc08b08be52aa523c08b08a2114c24083c50b96117c1d88b328b970ec42ba8b3289ff0ec42b785ca812b02548d74481ac22194c32781d909910256240808b012a194c3b2959329551206045857508bf15a41fec3fd1ba60fcc6ec43fd87d20f9c70d40958eca296c26484451605022e04a84812ab61204289808b012a120462d87830eae335c2938531039207b427f8a4718ba1174522408b812a12041fe875918b6022c8dd8513001a14c40e584cb08be0f321fec4810a4e14941fe8c450efe52a46314c45812a556c24043fd8902025466b85270a4a311462c866707fa14bc29b8515039a46bc63243fd99ae316433384810a4e14943bc83fc98b3149c2928c5918b752a42404c45890202543ad955a948f291c24e8499090e37542798dd0948f374c24884a31c1e13cc70b445f812a117c04585891c36291c1fa83b9199d30ce6198dd307a637aa619c3db07ce371a5fecbfd1ba60fac6644bfd87ea0f9c65b4b0383a2075ca52850094b7131c26281d70eca114a296c32b23c1120604a85230a4a48dc6228c330a5a025422f808b19ae2ff452d83af189e12041e28c5f160616dc9eb86130396114426484131095313ea6086952b852ff662780950a5a13240e585370f061d6ca60853103ae1314619808b19ae2ff41e284510b6e106c5234c4f812a149c29187590eca14dc0e68c4f08a2316a627c0950a5a1d6429b81cb098e0ebc34e86950d3230cc0458cd716662ff2619c09517e71de428e852e94b748dc293852314b6072c0e684cb0eca114c61a4a5ba98214dc3ac875b0ef2132caf88bfc948f025422f8a468a5b317c04a845f0116335c296950527b22fc40f6875b0eba1dfc298811117fa11fc927854d083616dc523ce1b07ce3762296c09519ae148c296852f0efe1e0c3bc8c4e8a5b317c04a808b0a4e148c28f852d0a6e073c52d8bf315822c9c5238c5b09ba047c0328d1719922fe601891b897e7184c5f94a5b97f2025429685230a4a1bec6198c8115a2296c34a84dd19924f3ca6386d89867025491b852308ba28f252dca5b00ca2b425fcc0950a5a14dc0e7851d18be022c66b852317fa2fe422e8bf30c2630ca5f9c3b32c36114c2288479078a2cca296c51d18be025422f808b19ae148c3ad875d0efe14b43c18bfd17f20444229845108ba11ec1e28c770b6e2fca62fc09519ae148c0e694c10a6e1e0c3bc8bfd0196313e5fc845d186731dc643866719112ff629385230902316a5fcca5114ba199c52f4bf399b6386c20d849d1bb12cce2098556960738442488495191d2b4e226844f0eca075c26647c3889a113c3b093888a5305f458143fda952319204ac52907fa025429385250f8607240e6852b03de13fc3b0845118651f0e29487c30efe5632294c3fd19ae148c2928c710a521474642866d17f1)) (q (ReplayFast.packedGroup 6 0x2976b0c8a8e94b7150c2a6868094b306645538a9b14a30dac0574a478672278e34b86e0935b13d423c49ab989a3bda4cfd57116a922c6080963690e316d431e4869a20e43fc1ee90fc8f2b16b42d985568e9f4df405347498a9615142db4747a3d246c2380c51f29a91abe9a893bb27b9193e34b83188c734acc31d43a985be2f32131c2e503162bea103c07d07220e4c1ca8d61040e351432783a919d2023c6c582630c7232d411982851b620d2c5c88b3f05fa095c6cf42638752023c6c58d61040e193c1318ddb07221da43ae8393072a375c31d862b17422e5c1608b8a8c7318e41d4808f1b1633a46b082070c9e35141c88395050a09646d8834b167d18e66b0807d046a1aba1d4cd6100fa1d241038d4504c6376c6b0864f29c61fbc3f0807d289e37141038d4504c6376c6b0864f29c6473445585c90ed24f8c6eb8639040e35141318ddb1ac2193ca7187f30f4a511c04f8cb519e20d0606e80a4840f098c6ed8d6107220e54a148dc90752171c13d8ce9040e1d3c06e8cb504f236c43a38d8b0e020d023a7c74f04f236c23a7c27b040e098c1b38ddb19d21d1c6c58341072a0e44a148dc9288e171c1d4874f014a1c04678474f8e9e081c6b087538f421ffc15b434186ce33a40e781d5072a34340d582e506811d3e6b0807d0e9308cc11a8cb50d5f4ba46eb420784c6358403e87690eba0e4c1c78207056207fc31f8c0a840f0e541c894291b92098c6ed827b19d2511c2e383a91ac2081c15980dd196a09e46d887471b161abc45987a50df61c0468646fb8052062c05446af84c6376c13d8ce9072a0e44a148dc90b8e09e46d887471b1635840e781d5071e22949f185391bbe375c38186fb04b206aca1e4207872a0e44a148dc904c6376c13d8ce90b8e09e46d887471b16081c67886af23d6377c3d388b511491d1e1c883931a4e35346768dcf1bbe3524686420784f236c41ca8391285237241318ddb0b8e0ea410387018df6377c173864904111bee1318ddb1ac21da43ae838f25a24ba412a8dd70c76367c31582df17d1081e6d88395072250a46e4827b19d2511c1d4807d03e2073c0ea8393071e34340d5802901fa062c8f5879f0f12081c58346af872a0e44a148dc904c6376c13d8ce9288e0ea403e81f1196a33c402291eb0f3e21043c49633020203f42748dcf25423432131c6af06ce35840e781d5072a09f41448d450c9e33a41318d8b1a9a33b46ef8d0d03560bc41a0c18b15d1098e674836700fa0e440e781d507260e541a5826317221fbc17e87e11b3e1bec1a08d0d0356062c57646fb80fa095412b8cb51b5e375a357c2871b61193e03e82911a8918e62c482590ada16ec2de877d0c7d185e36592f28b9707cc04187888b570c8c72d459d885618fa277c0ff092a191c23644c189823de42488f72898312a424990ae88bf4cbc133444995062b9408e8b50815f0c9416086eb0cd2203c40b8823015d105e032815887fb072c90f41c18d2a1312099c7490e8e118c25b84ef110a21d2045d2b30c8101d6292874b038a06e40e085230a4e1d3c3a9808b0cc601d41fe84cf0266318445884e51582319c20b8b2709820c7c61a924b0b3a493439b8c68882f149c09980750a460ff42928c6109ca553c0454133882e04cc1fe84e5089104ce1fe841709ca022c37993090392573409984bb0cfe503c2ba845e882f144c9258075082d13fe2c483c887fb022c1fe85cb0a2616ac2ba85310a5e07243bf8d2b09fd172e29380750a4648dc61a45ab8ef2145429744ff89fa1d5c29741338a2a04ca260c11f09be477a255c37d26750ff603a8bfd07fa53ec6194481a326143a04ac1eb073501d603a87790efe112203ac4ab0b56025404585230b96035c03a84e52952147437d8da1071e13fa03ad4a90b56172c29b81cb01ae025404585230df6184c28e8481098201d433c45cb812a148c30b95050b95185e2d58095011614ac27294a91b42496c1d045cba95229422d5d24b012a148ca548c3c895702542918525295231c204ac4ab012a1a8caec851d011612ac351867c8b3b047c1ad91df06ce0c7c92644ff8c2658442608678895752a404a85230a4a320c56684dd09fe547ca828b2d14b2047c22e80650956345c6408cc90b6a4a7227fc523012a1494566808b0cc61d3c0e081b90e961b3c36584ab14b24c1c5f88b2d190a0d6c1b385aa89570254291852508ba320430983c58bfa18e204ac08b0a4602540e681db019652a41e2853709ca14d452e845d0a3a321c3099611287612ac33c40758d2a022c264847f00224c9c30983fd17fa16d403a44c18ade12ae2b48638878b1a8c04a81cd011614d41e284ab0aea106c28e8d2b15a512ae1e28095039a14d42818537099e1a8c06980cb03b6075c04586630ea61d2c26085990d5e2364438859d09560f4c65d94df2b96531c9ee8cef1b4a359c90f80e12a5512ae2b48663095611842668ad30ebe193c34e84ff23ba565a2cec3eb07be371a260c45f078b02540e685370a6a1a8c06980cb03b6022c2258447097e58443b5943b0e4219e42ba85690866572c1e288691bb1112633e808a878f22ac8ff43c587d2523a04ad4a901290d6e285938f061502561e280950116148c224835b08a2113c30b8613075e12ec1e384e50b3a130464393ad08ba15bc4198a5c8b3b15d42ab44c18116) (ReplayFast.packedGroup 6 0x38741da81cf03aa0a1c6dd81ab040a062c6c88d4d1a52387c95d82f115fd08160028e1d050e36ec13e8d510696076468a812b013e0e440e781d51b7606ac13141d9800a387413e8d5100fa0e441ca838f050e33b46dd8d91069635cc1488b9c8257001470e828919ed002e25194e6800b0e441c980051c3e002ca0b8d908017001470f807d03b2076c0e781d500163544095820b0fde1f842bb8039050a36ec10282df03f636a412b82551ae6386466382911b5d08161428dbb069601f41c88395040a2e12105c12b001635442f085c900fa0d2c102826482d713cc950412b99ee00ac0058d510ac6177c0958181051a01f41c8838f070a1c0c6998d7311560a44a9b412b80fa34bc3cf91cd040a538a005c00b005609ec67b400b801636ec0028e1f00fa07640ed81cf03aa04ac968816b1b52082617e82df19bd05ae12a8257198e0fc470c412b801636ec1ca8391285237dc68a80fd04f60e9403e81f103b633dc042818b01521e7c3c48043008a331c019949b00e5002e1ca8391285209fc0028e1f0bbe0ed421b87370a3e0e441c78384800b00142488e0d0952345408484a31c2a002c8cf8cf6801700142548d15094638542488e0d021251046dd870f1a5236442b1800b1bee50ac6a88d33237e49ea005c005095234542518e150922383408494411b76177c6948d91001619241d285c70411002e1738632800b158c1d28391072a00146a894291bee171c13d8cf7005649ac0428835107e20ec42087bb118e1034205843b0016345409582f104f236ea095c8630b8e01f40f88c9b070e01246c88d291c1a191c07f846b184a13b41e0889b0ce204ac34384d90e1215fca13404981f207c432480fd11361e241069496801701f40f88c9b070e00f46768d910c92226c2c1857d0b0215fc6f48e1929f6331c022800b020205ac02486710ce61dbc382870d26462282024c56d03b2076c0e781d505c607ec12b8da8800b0124002820b1c1901262e48563193601f41c38d15058e49ac02484ab1b210b1e68a85c90ac60ed464d807d070e023c6c891ef00930ba407e8649005a0e940f88835107e20ec07c889b0f7601244639497059615fc163812b0ce219cc0b3834d03be5422002c665000a33da332c1091a52364447187ed1c2a0d2c319d4411b7500162b1807d0c6622ac4598d73239a20f41488005076d082e2558d910c92158c03e810104160edc9358cf71ae60a4400291cd115618ca105c5c90ac60e9403e81f1106a20e48e6889b115e18cc67b808329c6082c01587888c67172445285e1850a36ea255c5c90ac60ed41d2807d03e233b4694808f1a2a3834015808324d603fc32388350f12473444d820b29c50d462a685470b790c261bf933a853f1e0cb0a429d8192526c3c193df085a18fa122c07b2445080e05b80c92935079e0f384aa829b053435091f7063a085c1a341ff8c8e03fc65341bd8c661ada0b2c38b027a1f6208dc3470635028e19c92c881430a7c56481ef01424ee454040a182360284563829f159207bc11780791396586454782af00ce1e041c7933b243648841b98a9b154e2abc0ff82c11cb239ec8f1948681430a7c5648781263e29c408d89cb03c224a40f7830904c22abc9dc8a81056a492490d922106ce0dfc18f8a9b154e2b2c16087710dd64f24413882b10461fa440d87d111c20a74561869509ca14cc28181bd02ca4f8447b87190142028c2f086630cca1b64101859904890c2608d845d13950a7e14f924885e71e141ce429f853e1a8c1bf8acb0cfa55ec54086a30236272c03c80670b4a3a3c78282af14ba16fa14fd21b066e2a6c553924906ce0dfc1b98acb015e2aba092c37f2c69046eaf9812524862b2c08d8ac9263e29c419b8a9b154e0dbc0578261155d0496092811b1592490c565876f06122a0414f8ac70f0a4ca4a7e836706e60c7c54d957b068a2abc375928311ce23542d286b10d6a1a1434384cf2a0e2b0a14fd21b15360c7c5408125151e0ac408d8ac90b42182c9218acb0ede0c2498f8a712bfa0dbc33e8345209236141b98aaf0dd656bc94186850d0e239c56188d52a0e133c35a412582362b249218acb0ede0c2414f825f03d64c7c53880c916a64bdca7a82ab26ba2a6cabd8abf158e181c3ad8aaf06de149c90f86eb015e56bc52c831f25062a9c3438a8111ce2b0c2d088d50d6a133cb1393508237046c9218aca82374efc3c081eb24820dcc910921f155e0c7c5538a9b05824c7c538836f02ce1bac1a8882710360a7441188e1102620b41c48309053e035c494892725fa02dc55f85270ea22b1c3b8926d0c124f8447b866511de1784345889b0fb6498c3cf883510d60bcc8f78125023650b42358f25242a3cf23a8c0b70bfa4d9490e429f8ea20d9c5f88acb06120a7c0f5931f14e20dcc9108aaf1536584c56447518ea22a3c5f88acb053e07ac98f8a7126522b1c910839b15920cdc54d867d2af62a041b782b120911d465f88acb06120a7c0f5931f14e22a6c910836f159255ec8d6935d155d0a7e14f8bf115950a7e98f8a71053e0dbc54d429f954e07ac98f8a710ea21e049df9241243e2a0454d8373063e2abc0b882c1104e20a440d87f9053e02dc9228a8e8ea32a9c5648261155e02bc54d43098f0e4bb2183ce8f21060fc482c429f83fe0c1c18481c30ea20a7a539c781260d))) (q (q (ReplayFast.packedGroup 6 0x2bc0608924815f1404057891f0287066438a40af98ee050c9ae80af02ce24820a1c527124902be9ae838b03c224cc490836d015e071c41593c905822472057c5550a92154c2a783af076604ec0a1892d099a1a5449880af123923a63b282a88c6314741bb4501a4920d9cb0c89150f0e4f0c9ae837f11fe2424482891902ce14043b8890f1926077c47e450187620ecc37286eb0dda2464489877b06fe56f42804377836a18c41bb4707833207ea1bbd61918ee23a448b94d1121e24542cf890d08ae182429383af0766136c48083bd12224ed448386890716167c3b98019075a004c1d783b10766554c47e807329ee552409e8eff11a2205c44e94db0dca1c1c15f84f912320ddc48986ed121124061d683af076645cc898848b22d123a648a8c77121a15242a783af03de528427293b912224a7c47e89010b760ef403485a31dc518c60da863101760df46264631836a276c31887158a92004c0fd46318c6206649ae87152b0617f44b48977136e256c528959b13691c5630295828c63066463b83ad076218c49ae8437003a155416e8605132a25e44b686e78a4e25741608947003a004c499812f027a047419195bf1ea90dde3bd83772b7a4a3a318c77103321c0c2aa801d00321524009921b2b3652840978073063e19ec267961d0c621b9c632893e8dcf1c0cb0e81e10a1602844d0896512b20474ae246319e9e3c0406e907e836b31dc1d683b1076625ec47487610c2a260c37384f9130206d449d8715086e177c302898b0ee21ba42848c850c621c6a38ac3b3076223a43b086e709f226040da893b121618544c1871513161ba43b8816903c225541b78c9312f91c5604f893b03c2185463b897b01824f1c647896e836b0eb437388e90c2a0ec405d84370bbe06d44c5871512f91b9e47486151216260c63b897b08b6147c28e893b133a0eb41d886e708651f4e44587d3190d325e34a9592992b0ebc1d986890d0e32064b093b512fd23a6474878318f317f43714c63875a0ec42fe842e91d33204485471593061dc463b897b121600641d68013076623a449d8c6300e6248c4c080650dd2141492b86310cc61c52474c9830ee231dc4bd83b10766321428586310e364e4463c46318c12242c22d8019075a004c47588e910b622f4a51863107ae0f940398ed29927049c3369576991f24ec63b897b130625f4647898529a2167c2aa801d0a920eb400983b3026e19fca5b4c8f82ce0e2429383af076625541b4812703261f2442a879725de04ec4bf8c8b89ca131a640c98318ee25ec22d83ad0762320421784330a3e147449d899d92fa262c2aa801d0a9225548cf86811339320664089830bbe18144c587710dce027c21680bb05060a2c49d82ab03a60734586853513024cb4284931512dd1b9e4c1860513161dc42ef8c81075a0ec421885030a26147c4c0893b12fa05a43748c850dce047c4914c878616248a63cc6e518f132161b7895499071a5427295929903078c4914c638a36318a63bc61f18ed31ee4b786e90a52260263cc4f9130131de1d783b101aa1152637d18d229a12448ca4c6984b24b42633c6130899319648d8019075a004c47f807300ca31946338ed309263942633c48f0916391a632c3ad0766393477984a51d9d318e0ba8b0c988b311449f4c61875e0ec4303860908aa263262cc3af076202fc0608c5898bf0ebc1d9813d027e316a3a2c0d50e89316e4b293b5132d31664c687451299311600e801301763112626c01d0026311609a81b0986b0ce41ce4c3386721a5c18c81cb244118e62a1854d0b5218e223cc65b08f1305633384df2b89302e8d883a297ff0ccc55e446da5ae11b25fec3a3298a0ab25e9c31b179b16443508d38972f4b8c5eb4b7b9f7a124c8c14b798b221a5469c4b4580a62ffa599c1ed29812cc61918b568b9b17342e7876a94f729ec15989bc8ea31d441d04b2d8d424ea2568cad117d12cae53f82b5138d2c9e329868096072d3c15a8a1695a3284c15a8b4c959b180c2fa855694eb559453a8127153d1b863ba86e095971514a1a4113822647a2564c1cd0eb60aaa561d1ff237e201a560c73708712afe3bf951e956b302c55c832317d12abe3b2875b0dc12ab633a86770aad2aa61be927e954f2a9c3178fd4954f44fc3169158948f1e045234a9d957a0dac5564a9b86462e62538cb6d18a60ad45204a5da3620ab252cd37514b23e2424e8f9094b3127c250910a93f30ad45b2492986de308a493d1a3222d23de5a282b313f123363b082a890d73e8424c8f9c905b164434a83d084cf0a442e494bb000e099a414d5412039204e12a93f08fdf49ac015937e8b5716ac58447e981c2062c05347e18d2a13223edcba9056230fa045c77d01151e665d482af14711e1601580e1285913662a884d88e8f23343a38bae8ea307341564747855e28fa345c615015519960508ab48c670d2c6ac82688bd3476c8fb40c981920ab22f0c13d179d160635095688aff13cc32f44eda8aa2c5a26cc26f11e512ae3a392be85771fbc3ff82ba881b08d431582050fde1ffc15c440b851e538a1e0c54d0a8e16da163c65309e611fa13fc68709aa56c2132c799248d098e2f491bf24cd08362a285510d01082e5b782b51485081614894e2800b0014691820683b32bf40cd8b10825700fc690400583b23454095809f000a) (ReplayFast.packedGroup 6 0x122c0a1851f075e0ec41d981b509220f4c8ae41b58aaa152433c801d00260ec41d9917f092604c47d84143875a0ec41d9913922fa12448c040c38966242c061893f0aaa152431886790692134400e8013075e0ecc09b89350e3606d49da84e68267147c49c89588187242c1c486310286268c266816709a20ebc1d986070aa61d2c3b989b7015e0ddc631894f132a144c06189b3026626a49da896d12660cac2bd81df023e4e52099c4d109f204ca303c3b107661b94376958b1365154e48583890c62050c4d184cd12460ebc1d883b30aa6265463b83772952253c4db8ad3128626cc30589611351154e48583890c62050c4d184cd1246154c4db8c630a2626cc30380af129d181e293816707120ebc1d9860d018623bc450883111be26a49da896d1266077c0b245538a4e242c1c486310286268c266892309a20ebc1d9860911de22843e388310aa6246449c85131366237c4d493b512da24cc195857b1541154e293890b0c62050c49183890c12059c0f080c124ca13e62bd8932899b248c26883af07620ecc281850713662c3427c94a91272318c0e8875f0dca265448c89b7099a149c304845b0ee626a4aab88a082870e2448583af07620ecc375876f0286140c284850b1272318c4cc895d121e266c58684f9295207440e9875f131a316463084cd0a4e2284ac789968287050c495814312ba242c3b786eb02ce0e240ef8c5f015e25342a9898d0c0e24ec05f890e8c0f0ebc1d883b329522b4c22689430c0e49922a9c5271241050e1b6890b0cce18c43b786eb0e3223ac3e888e711aa059c2688143272624b42a986b28287050c48e4961ab56237a4acc4d10032004c27389588a5b1dcc2cf852c92bb242c1d783b312b9254679d89511e8518c61d683b10a3a18c24afc4632acd2576343868918b5251621e895c92633ef42488f96921715542a4890b18c6147433c890b264a25141bb8993134200741d68013076224c4098811f12b625744af8f97087a3e524afc49107a63ef24aec3ad075e3eb42488f9292b70ebc1d883b31f5e3ecc21e8fa492a312447a5490b832a256c4858513136205a428e89b90dd225444ae81df126125764d095f5192602f24add24b0329256603987d692af1deca7e4923875e0ecc3438922925b0c7c90d95fa923f0c7c90d45538aaa15242a9854f075e0ecc3438689125a4ed448f4955865a0ccc05e4953856a4d3a4a8c7710ede26d24a5c7a901c9250e2928523134924ee1d783b128d124e61d683b1016e10c249bc3af0766258c9da898e8af70ebc1d9813f027a15ea491c6890af524863068dec92371dfc299428b875a0ec4217828b0861245e2449146921b120c7cc490987e644c2268c90909ae13444954909921a242448b892a9213133c64b8909122f13742678c9709b624c2486c9970aaa15242a9854f09ba24b2485c51f1289242627089a09197159432488b1101a232c65c49078d2e0c5a482c0af129924060b9835c91ff152400981fb11fe0eb43eb8259229e0eb41d7912d07ba44f247fc7d704b20eb41d788e1ab020f4c1f4916c90671494291846e8ff31e0492047eb8032004c03b47d7875a0ebc8af47d38f020e723e4c24d045517062c185c08e370eb41d992bb22a61c1e7e68493231d1b9e1ec8f408af725b49da89a8832b06544c583ad076215ec318c605085d15ee0ca851d1315140626792a4832b065449d84b3875a0ec428f838b817610c20cac57b015e252c1c683ad076206544c28c950ede1404259836d0c622274470838b03c2242c05b88330862177c281871a871712cc0ca89850ede15ec28080af12960e3464a863111de059c1c546318a46149c4c094a912f512ce25981df124512ce2bd83b3076225bc294898102d206544c2876f192a02bc4a5838d0a02148c477838b87161f6431884b312fd18c61d783b3276a258409e89228af70ec41d986eb18f51406057894b075e0ec4303860d089a25ea259c13f12450e2e057894b075e0ec405f80c3121651a44bd4195815e252c1d783b1032a260c641897f12fa142c259898107164b84485888710b251a4ad1897a896706044be8c8312fe007400983af2952144c4bd89230262047c1de8fa8871705a429181e1015e252c05f860b0ee20e341d783b107664b8423195ad110e22143e987d70ff221641b684b3248e528c46e915c832b02bc4a5838d075a0ebc1d883b306ee25ec49185270186077c63185030a2617f44c0843312fa05a404f811f032a1f24441879725c204f46404377875e0ec4633429d8c2a0a720dac939128e294449b414383be2574b0e835b12b102be10181b506ee02bc0a1851f0e2a1404b0c8943126a486c18f833d128a246c344877303c604f4ae9893e85bb078c0319494832f1dcc0cb4143815e050c0da41978182116c30482b50b421faa0a1c5490286004c3834143a63e24da057c1b506ee14042818c77075e0ecc0f0863126ba02bc16e838b0286258c4a8895f0a4e03041b5811d0712059c37581970f921f443cb88eb027604fc9418967191625aa1c5c54900261c1c4b642dd815e4d742808c77003a155417d82dd03020e2c4ca86e712f10e2e0f085030af625c44a9852701820dbc1c581690a2625d21c5c13d07164c649c9457b827a0e2c0f0850302ce0db42bd89570a4e03043cb87c906162562057c50118ee)) (q (ReplayFast.packedGroup 6 0x4c95948f3802623ca49bc013247d06ce00981b2926b004c91349338026475a498c013236924be00991b68d07004c341401f8026007a2abc0130aad24b631694508f6f0bbc46387b719b91ade35b84328e331d84320449989be1c620dac499036909fe3b9827e925715a4a2949258f0230d2491c65b1359002e2b2800a9243092cb18491d89ca313a48cc6912bc101d603a8d10922b01d46b7491380ea3732488c0751985243e03a8e04921701d4700490580ea34c247fc0751b1d23f603a8da691d701d46a748e780ea33d2472c0751c11237e03a8df4919701d46fe487180ea382a418c0751bc91fae03a8dfe8faf004c95e47c38b1a2aaa0a0c36902811c6e28495788e330cc4ac441b789ae06da38ac23524f90c2e0ef830a8e0f12847c046e596a654ba35bc4390a361062359c77926651a2e28493928cf301d46dc4631862e0c543ac81cb073d181e19e87d28af7059c64945558eb64d622a9c58109cd093e270824e8a9f0474031815c8a0321c434543fd862e0c543ac83fc89a30ef497344cd89764e0a259c6bd0d921daa243c4a5092643b21d9c7650eb61b621d8c6930b2d0ebe95d88e50a021c1a1c5d15f06ef0e2c1bb83e707aa3b6a1d6c0130df21bf4b15438b86ee3b2c1ed8ecc86ef0f8c1fa83ef225106d624e8487228d065624c84970906452a061c36d17d902be3a38b4080ef30fc4fc8a38803b2cac55c401980323adc1f2910680330f641eb8ec48027004c11787148027065400980c32b362522009c0af0026006422b845d124a24ec47e401989a223fc2a784b30999004e26888ff01860064009801d0a9e133403b837700e50076009801d09a223fc09a80af01860ebc1d8845708ba06d4a34877f25d6263428f85130c6224f44c8899502d2077c3b8836f0dd2324a0dac1b5018600641d68013075e0ecc039890f071652d22a7c1b501860eb41d78061296a1b5c2a983d921950e2e36586d713550dd61598e7c845b0cf409240af815e0064009837500e608b448a806509990dd638a8377018508b6116801923820e2c38a422d836a0ebc1d680c30e2a16d451440af8e2a0dd406180190a9e004c0578195045a0cf49df892f00e616d412e44cd89a21f5c0da80c3075a0ebca5a86d71d461334752437581860dd419d87148aa706d41d683af21920fac86c4549a192434c1f28ea28a533a941eb8eb089f30f641f890dc86eb06540618781073a0dcc1ba44cd87a63aa2259c0c3032a006400987eb277e01ca21fc68d12bd0e2e06183ad075e16d4a5a4377a77e06521bac0c30aaa007416d8c32853b0b8c465428b87e2408a0dac91f0329050e3bf959c82671a5c18d413186ea5262061c631051604cc4a380c3036a050c2aa85490cf200741d68013126604c408f893112b504ce145890b075e0ecc099851f264a4ed44998939136e25b42968918851706d448586670515030e1d783b10766030c569829c818706d40a185550a9219e4061890b075a153c1d783b1076626544b886670a52460ca5e899108c616dc4c7932509650a760da81430186242c00e801307620ecc145866712f226a44998529026626cc0988c21128d0a2e0da81430aaa152433c801d075a004c1d991432306124c24589312312147c09841b58286030c48583b1076625744b989a30a521dbc4cc85230dd206d4145898d18ee24ec1bb894d121e266c159860b0b3e4742145c143076215542a48679051658748bd428b8516050c48589a30ede0ecc1d880c312e614a44cc86e9053a0e2c3068904871706d41d983b1018625cc29489990dd2148c485876f12ba228442d8bd712090a760da83b30762030c4b985291332148c4ae890b09a20ebc21f83d7077a22744cb88d1276a1adc4b2832b12550a2e1d885550a9219e41d683af2c3a473a0dac38d1209050e0a189a3075e0ec41d9838b276a2b4c4b2898d125604f40da893f0a3e0a2c62241b587660ec406189730a522664374890b0ede257403a816903be06d422b8459129a266c14e890e8717050c1d783b1071626341bb946913361174487438b88ae11644cd890f09ce4f620dac38d1241050e2aa85490cf206d40a1838b099a0f4c249801d00260ebc0988fac899b06d41d7838b0aaa152433c83b307a645aa1c5c143036a007400983af0766124425483d302623e920a1c1b5028615542a48679075e0ec41d9851f2c3a07a429a875b089a0e2c21e916b091645d21c5c0c3250a25c20dac1b50a3e06d41d683b1071506d60a185550a9219e448583ad075e0ec41d981b5099a13e42a98667128e57742839147225e118c21e89a915a626522a9c3ad0766455c8a584eb1282142caee44f98aaa152433c80c312160eb44bc89750cce14148ab44cd8aaa152433c80c312160eb41d783b1076614a43e1897912e2199c8e741b5828615542a4867912160eb41d783b3036a452c8958667087a265449d8377123211744db41b5875a15542a48679036a0ec41d791cf1216144c25984f908c6264449d8377099a244a27cc3ad07620ebc8e7898f12760ddc48884cd88ba269a259c3af07620ecc2578ad3126e265449e95e7124906d60a185550a9219e4061890b003a004c1d783b10766199c24a89790a5226cc23189a915a626540988944828715542a48679075a0ec40a1961d2275050e2aa85490cf20ecc1d8961d22fe) (q (ReplayFast.packedGroup 6 0x36bea908fda9b5340dc1f490309b4f0a4415d4da585aa4f9416b49298ede19a435840c381862f6a0cdc19b125124be49784c89b4309ec934960a9b3f251c36692a699b74aac66d92b91369365632a81488d3b1a743b546398efa18e208ac6530229364630a91e286b30d6416b4d8f8ec21d020afc13f02bd2aee1de8eda82bf057c26887bc955b01f494b496d81163442484c96d0b0102760e8809d12612386556890911c244b41ee914e92134bfc1ed890886672554199832f15750cce19980bc9b1b0f9c878433386662a626c5c39103b936164a7873c96272c4c6c0cd8107ee0fac8694d819d460fa47584d77a8021b6a6b9c543259d07fe01281fe9adf0f7c8994d6b8726155c34d933d0291359e640901f2b51358e8228e7f04763f726b0d1f724e9356600a92889aab1ddc39e4d51a0f20fa48284d4f8abe156c82b40ed87e64152075c0ed01d534c662483eb18920f7c89a8f93092a44aa189c1d706260ab2627c513262d2a6e21984390a2651ba4bdc4a912f51a0e627868306622a6a341cd31152103ae07591d50d0529a6abe8a69024e2a1a6a4c5690e46565a37eccbb1fa51b763b2875b0db91be637c86fd0f29044e08991f69a8f1624b114d45a1aa3acc1ec90de9a630c945444d218dfe546268dc06d2381345e3bb863a9a2b47dc9c14415882a11424aec77d12b91c663ab87189a27559453a8ac68bd317a48f449b18f0226c2688c05b079d343e8d08224998f1c9c6634ce9872a0aa4155805519d1343602a822a99fb0e8c1e64cfb89ca016c1e54cf780ca27da67ac33f155d33c677d915107e2465a677c7752c5933ae30a954a99d34a5c115495fa42a257a66ec4a51369336e4da84a92555173e2e786f90aad1a769a0869d0aad335e00b91fa99a70e540459230999f3c4c71683f11e1906b60f481ac999713cca374cc9a8de146421c411182224a32663c7310ed5331666284a5094e435a662d0d1095243d2661c4a31f0532fe25484a7229932ee24f84a10936455a65cc08b079932de65b8f9f1ca60f647d54cb7996e0fc41eb8e48996f391c1f28f928d371a7c34d8556996b17643b5472f822a1f5a392d56514ea028236ac7250e5e1daa362c6c50daa1daa643d279055931de63b8c871d720f4c75b4c8787be0fac87e45b18b621d02642cc8702aa3212653cea121720f6485d4ca19c663cb41ec8f2e993b3a8485c83ef217d326e67e820690d321a492c911507ae443264cd013202e0fa480a4c7ba2ee53fc76b83d71dc90a2e7398c7b051639d263dc3d707b239e2300c6010db5006600c8c7b21f9325eab08f30992b0e6c1ce81cd2671324e2cb8934991f3cdc07080dd1d79322e2a1822a990f39140a98ec0990b053c7c648439d42210c85f4c838eea1cf2640c75f0eae1b6a63dd11107e23ae263bd10d1d7a0f6487f4c678c0224da632c7292c21318eb08855681eb07ac07a4c61820e007a62fc70d0e264122593c575164d316e62d8c5f1382049c4dd4c5f823e048c4ec4c5b9396285c08e89e098b349dca164b2b8eea24d439d46f78dee2caa627c0bd2bb62a1a626c1cf03b603d2569d21b24e9013e0278ad300e531163ac87650c7d30d67f684d5188d3086099831b0b0e16da5eec2af170d2f5e12c926296834cf416c4b2b8bb21062131c5c904c52c561578baa875b0e441d6876a82f705ec586c177003d2b4e05b95c0959b57fc95a434180460d0255ccec107b2443a556d1612b012aae4e1939716492a86a2c865e944f4a8c2e9843284eb09d40bd932a93f3159ca3c435786ae476a4eec7790a3a14ca4c5c2e3131511ae323846a93734f7423e49b785d253aa0a3c4c9028e04d24dac9b5136e3f142518f98936f122c2468fa0936b27747e949b3a7764b0419d91f693631a5cab14953818218244a944df823e137c51349ad855e28ea4d5c6010db906760ce864293531dfc27293b0934f18a48ff49a58a9a151c2dd49a3847a29f24d0c6a3010e19c22bcc64905fa53ac8e98578933b191ca12499b86fa0d1a4cac62b230907ce04181f3008a26524cccb09024655aa4cbc2910c560aea4cad37b0409264e01e936a932315b4126923a931f018c053498da3de20d407c80fd0c9253ac2b291ef12f620ec195943893170bf445847c98b161f224c2c58b0b75260e41e897c930319cc29f88a492ff167c2d18ae692fb157c01683b692f747bc01693f892f31b342df49778dae0d1a4bac3910ef21bd4045494b83c6252a4b9c77726e125c6a2b8a6e92df1a34ab345f18be217fc3004071801e01c24b6d3bb26a107fe177814f03fd11ae07f849308d5257e4af8147098d25ae0328e8492d31bcca8d49678d2a1b72345c1690d1525967e3919d1f3914062fe8501053d258e2b4868080b7016ca5f417d82fa1bfc9e8847d06c12586069801e8af71bac2bd495f898a4d4434c82d885770aeca71495d8c76256e3b2875b0db5252e060813f00ca13444a548bb83c6019491c88ba92b300fc9fb408b8b1a5692009c0130115253e0098aac929b004c56645f3802617ca31cc0130c7125260098b1489b3004c26c479580261e5237bc0130ded212e009884a82df004c0b745b1802616c24a3c01329a518060098600928b004c5ee4943802658ba166c0130599250600994aa927f004ca64493d80264e3249dc0132799186600986189273) (ReplayFast.packedGroup 6 0x64466741b59d8644141f89120832b06540da4a1b9436310a0cac19518de128c6934c6f832a37748a9469d8eb21a7232dd4590cbe196a0dacc6f036a455c24291908cb70d7c1ae865b2a7d3c760ba84fa8d3b1d7c3b2869c9e370fc48cc4f138ebe1d943b3869c9a4f12348a24aa19542349a614cc2922923f0c2488f9e9883544c7f2913507ca456a4cfcb75133e02f2192cbe3180e0c94620432986522d92786c1d303b625b277fd0cb0922438a779c0dd20593ba677482ef05c63dba774cf9105c2425a76ec02d004e3912768c9350e79323e64780e101c638d270ccf1d207e037c73f482d85be0bf45e7414b829608f41188e5c8dc717f437145498d2a54ea294c3cb105a54ea27cc54909f214a2371c63d0bfa1b8a476c8ed09223ba41e98edc91db331477846e38dc616d477986e30b6a2d22371c8ed24361e0c768863f23ba1b8c93a80ab1c2628d2476ce1911da1e0c31f85850c1e1b8c8ee8db1264a377c430856d0b7a02ac62d8f569de71e0c31f860f23ba377c00792ac9c33486c779927527ba139c70c4ef384f61e0c768920b1de618fa77bd3dd09cd3bce0558e289b7737146dd4ed387a63922768c3510f0618fc2b689389c231a4c7084ecfaa8643ec38890f29d9712a42f24e75a092411c386904282973f7411b8e7e80bf052c02f4e7380ca29fa662c3d31dcd034e14889fc80bf034c02f48f191e2277a661ccc51efa330c7c34e29a06239f41f590349c4b0ba48444e218056179218ac5c90bc9027618b83150d36075c2e8809c9c3f075c04e4e1d85ce0bc47b64e1b969a2d741b58b6e9b73241c190484b9a8e155c4258db89c0b0fac8724dc59c0a37147514ab99572440a70cd3dd188a0e2c18d85892bbd2d2601c92ac86430c845a4497192e22af22c9c59323c92d261938b488987130c0884e13ac4e384a70bc3f91d9534462c48d1091db3c6c47690349c2b53742ab4e13a7ba0f24a6785910635384634a83ce9c1f58247078ef907d23b42707c3f707d6453a0bfc015002e05fc02d4e0d8d360c5a705c1490fed38262eb85db23c9065e03181e3032d0c9e5988a7e86430c8454c8327179d258e36386bb126e58444b145938ca21c844b144c7a3d246c426284c70b260162702c3ef07aa3a92357c6af044a4eec113814b2c45380e757870d1d65372e2b59478821f043c1b1496598d60b6a226c9410899245e6e58be2921b467448b849b1219245e8ce891712c938067cd8fbf09163f1a24ec49d0df937fe2479100992757aca4f8c929bfb37f479f818f1e1937f60c8818b1f39332666484329bf710a429a4ddb9bb641a2062c0c5016e01e2314c6291ed137de4a28cdd8eb20e7266dc2db2b9252ca4daccdb136a129c66e4df18efe1de433e49e38efe278a6f5c6970db1362e40082b68db71d9c3ae86da996b32d45a64c5398a637c2598c32d1661088e11183b0889334b42244d379eb6122c7b04befa1221954087810b1b160b5a552c0bd0b4a2fba53dcf5720720ba48124321865a0c8455244499676112453d811d13aa0acc56d4d2d98b60ad43924cb597d20ac45c34b8b8eea1b6a062d26325d2031207aca7b1505031607a921b01ea34dc03c8b45018a34b497c857712b60ccc6f540c580f2517497c85450189176632a868081eb03d42ec45d58baa32d2362c2d10639176619f834700f24ebc5c583931666585c3bf85d92bca10622ecc5d50bb21b1262cc4f308f52c0e2e48c58935f2c0c5fa40f580f226bc01980f49beb0f4c7d54b8ba4c651742194333866629fcaf48b6c81db2e2c6fa80ed209937d61f383ed20d1354633b8936971735448324b3b97162d444f682b316752e2e6fa82af056a2e2a6faca19056227f204bc44f089a4e8c0e681d7012d375e196866498a716946eb8c529be3375c5b54c0b98164e8a6f7d28d075d252e254894a9bdb07741508132944f152c2a28a269bd716fc5144de98e260644af14c4f8a9615142dd40c58872526c0628c4e8fb71f6c5b24de79ebe129c836493b8ebe1d5c36c40f5927603d26f2d0491eb212a481d4ccb8866332c21c4ddf989e10e26eec48b231d376e1f0905a966b073c0d5497f92fe2cd42d28ae491ef298447b4b3d85662cf25becb7d05620ad45064b7d94c60abc5e44a6194c20ac415a8a0a94c32f1c1578a6091ef23dc5be4dd99282114a2cbc75f0ec2165a6ebc5a30b3e2db26eac69b128924268f4865f12111b969dd85950dc934de6d88078997f410483d82f11ec5269e40391c51a6d0eb63be83ac89bf077c26f498d8ab6269a2bcc2ef0af1252e174898c83ff12540ff457b86d615ea306c45912950fee30683fa982b1dbc60a4c1783be305a65dc4a1197d13662a284d88973115c25c4359805651c213ac65d06b103360668274848f116c1234aad83fa2ab21adc1df06b530561958c14982f04fc9064ac38ac62b0a55bc6a12a0d21ae60b8ab6893b125c24e46fd8dfa32ec43546fda29a454c2538f9a8653301c1948c40893b127437e4dd397120abc50b47998f322d92513c551144d045632a81149ba3059c9c94dcfa616003495648b19be250cc4584dcd92620c626b5cd21070933762478cdd229518de31a86370b1635aa6e5cc4306de2c6a6e4c69b0635371e1988c409b8b0f8c8644dbba19e3ab41ec90da9b73586c2644db384f245526d8d3672bed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1484a8e8ee70b624b426aad4ed1aa9424e95b8aa184ae2a82847cdb1256a422603c86e298c73f4c2bb8c62a10f284ca8789c68e771cec84386f10dde1e52843cc810e754216367939e98cb34bc9a48d32933b00c4a9a45ed8a8e150ca44446d8eee15a438f85ed0c6a319470a40038c8e0024001849108da0eda0bcd21527a205e21d5c3ab133941fe0b492de9aa307f403e8d5084a7094c1d148bb817e182c15988ba913f384cadb48758182485c26887a8837f1a1c3748463277a21d443b8885113e06fc96a507d818a03ca83dc0c5243941e606295f687030e0403d5057a5d2585c4d4945aa0ab0c5c32a855684d317241344db99b720cca2c1cdb11569012e2c1804b1b15117e2c1845e9b1f1d6c6c742f785820bdca3e93c8a09f16ac50f504baa8e3a22823c51727890c463b583112c412a8612682590dc526e64dc8aa0a0870ba4a774ddd9bba4132773c52103611cfe1f783d51dc517fe3bc851d0bfe1cfa74cce9907c20fe47734fcfa4de3f3a586cb0d048208d472e4e99a2f20f8c7824a6b94a229aa63dcc7b1d3242ac1f8909a9b17518c1488d8b0fc52ac62c68ab0897b1a54a4e4111897a044262fc71118be4212820d07d0e1e41fa22fc2910096117a81bc6cb2ad91cf63ad87610e79409649394f898931de439e46e18dbe1b84340408b81160f3a614cc2904823122811cdc30952342a80fc72125e10a7617e829c865316fc7e883290fb640da80bc6f519051d167b387451c7d40463878fe58b9233527f1cf531ffa124c7fc4fd19fa254e26ffc4a51bfd3f7602e801e9fb743442438f829fab1b2c2df4fd38a8655d2734cf03046a39a27e7d0811e0608cc8004fa387b23e8a687c75d26ed33562b08cd498f731ec74e83e91d2931ee1fb83eb213d2cfe3878c7a81e30e3c07892131a1d27c65b08b3f056627c25eecbdd14253f36885908f05d23e227e2c03903f508ee11d90829f2341347e2906492bf4d444af4b41842e0e8a0cfcf91168104be0cf812e99a7334c1564fcb84763f8a78ace3104763c527e2c49f1ebd3f0e24790cc9de33bc47a580dd20d93ec62fe819a9f5f00dc09a4f518646303a1d4c2fd07512c3676282331fe9281e1ae93ed161926b64d68a0697bb2f745a64e1f8bfa3d42486ce1f026506760ea819c84cf08d4133449d899e127230ec4cf1219088e30e82228c1b135c30645498efe1522024c2e90091057e26b815e9ef707849884da1850a36826b3c6db1acd35263968d48833b07240ce41f3804607ca45dc45d117536163ba8d8495930e74564839a9e173cac0c8818f1e15043e16c810f05ad3cae7bd90c1031a3caa7d6c68321ee3eae15995249f53085c9ee4eff9dfe43aa7d2c2b314553c4e3ac8f129eb3173c1b14c6b9eb231aa755ceb51d4612447554ee99dd2421a7cec03d0c853dae817903905ce40927accf591ed60bac8244f5985da0bbc7ac4f579fda0cc45844c6ba05e40e41788f5688a331ac16a444f88a2113c30d83ce9ea3348c0cd4de7884e066a3a2c23b1ea101568d8874500a9294e6f39066948b294c22b8a448417082c62a4f9ba0e23d9424a907e9f333f1c8ca8495231937d68b88efc8d33086449e41478d32051a12dc25b0189066e0cd8df501893e56008940b0a9a50626fac2550335154e2a9834288a70fa46fa40cf819e114a7c8c39105a93e3613687d6882b007c06784149c331b5c70c4f819d3642741ec90a29ee737f4960419babee066a60cc27d1bf92d1e60c8b4707de587a666cccd00093a5e2968bd096fb2a7c4e082b3150d2d1e74083e32095066e143819a93f70f5c74b46c596fa2d1c5bf82b313f5066e3628257033616fa666c20707de32aa362d2490d8a2c94580860502c633347b7c77f260d33367f68a1f0cfa55ac33581d9999a07641f483eb1e0930166028a42835f06bc0d84dfd96a637f2362d4b5034a034427292490ae61b12068d5a101a203541e542d391e60b4c3eb4f6d9f2e3ee41f88e4a9bfb37f4b1385432a593da60a683429e9f073429a4555854e15541544e1984ae16fa647cc8f1c31025ea1480969e9b1c7c39495969e7f06340c88f8e9e7b3cf488f8fcd05ca42c223ac8f308ea1f5e3eb82a695eb0ad457a4e6b846a09047354b3d967a2d6a79ecf3d05e20ba48494f3d9eea0b9c7c64af595ea0abc5724f2f83d2448a792c10924e5058e50f816311e1319ea93848f2a7906be09a8105035d1b1613e86c48547086c1518c66834306848e34f0da70647a49604e0f97c630741b48b1a81735804a1e820b056a02e26fecb532c4e23ccaa282a69bbb0fc474249618822494a397c2a703a6075c39748e983a607340d546c5868e0d0c0fb824911d21b12241c483209d17de15488f3054e1d943b087d7020e17da498c7d705550c7669381351262041c18e46c591e60a9c0eb86c50fad08961f783e32131069670781a5044a0fb41fc8ecc844b069489f83ef1dd9076676c83f722b5066e36b89f90715030e061819b03b101569dd822523c6015422a40c381860762067c0cf12c13336a74918a92db081c00283ef07da333227bc9231e1a25b427b8a22834b0fd41f383f31da906860d281a103b9349e007941c8b7353742dc473f926a1cfa32ec65d274d11e6379847896532ca422e89e0836b38e40da8dfd07e23f3c0c58f4c999f13941e54c6f831e) (ReplayFast.packedGroup 6 0x72c26145939c0e164a794c77912d13c363c191dc9c030cec062444988923b9a4b1c56912c50a8e1ca82a28a534a242944ded872a37b257ac22f15e9153e196854e8987075c261461d8c3a38022c9c59324b53c2e28e95169de7253caf54ecf9c264d4274fc5b52bf105f628b837902f93a0e0ef81e1138d39362468e4c9ceb3c2c7958f3303163e0a72ad2e901d9389e72983e91c8d37ee7c483e91f1d37a68fd825c9b371c1c7cc412980521bec0c58009025136666cc8fbc852f15b414b4d999b32366c7d04d99ac8236626d5c28f1e19366e1f583e91caa4ba47eb4d999fae3ef41f48d231f41353e11780c49a97092c0624d3b89ca575a54eca9d153126ce1d99492897f15bc02e8595079e12fc1e693f30d9217342ab86510caa4d0430f89b299e701ec9728cfe8223194c0884cdfa6161b8a62fce7518be410266ed02720920b8c8174b3d866e49fc430945f066e33746e64483967a120c8284b3d8916125c8374901940e24048e349ef967a27ba666cf6b19830b7c176800098930d0c1a3896d84920c723b1c1071f5d16ae1e092608b3b4d2c6c7893684c72c8460489de834f16ac3278f56806f1d643af8765215d001604f8005006e1674103808f050a069c4b680b7084609ec3b18391072a0e3c1448c4904c63014ab580c3143e19b46e142639abe360c6ad8d3d1afe35a42b2834b0e1e098a4b6c75d039e14d20d3c1cf0eba069c29a47dd9b0612446b8476785fa337a320c34b170916763ae81cf1bf50af6713870f1c4500de3b4875d0c820af401b92ac857b1da43ae859d154100163b4875d051218fc968876704ae4ba4a0a82bd206e081c1c98395071e001466683ef209e32ba15ed2e905791d9e144827b050a00dc4b688130ece02cc03d47678726446403e8391072a4fdc5e687671b0e36ac6d68d41290a35723b3c07d0eba0e4c3b38395071e49d48278d771af6356c69e8d7f1ae2353c2be82df0fb92f361c98395071e36748278d5e92db4b4403e81fd04ba504ca0a896c97170e441ca838f1739235e76790c721821c34862438397da0e0c57e48b5872207240e981731f3922a60c784a5100b00b467948038ade11b47a647ff8ffe129424f90768fff3d8c24b8f64825f109c31e4105820a04ba3d1c5650ce51e863d0957f15b91e8608e95ce8f37476c18b4713827e4c12355d2630d3b15b497482108d074d6c46b455b8c8e5232262c0791d61130609f81df0a0e41fc08f92fa88170f7c74443fd8d3a1312180c3db07ea3a0a17fc57500750af603d80b301e50a5e1268984852b1624109c569289108462df92b50dc5068e177897a831300fc9b54185979a0c5a021d1f7079d008e34b8b8a80030004143828504f242dc794902d201e17240218e9f00460374a16879f0f4e473445a820529c64f8c7f5828f1b9e42d2021c001050e42dc13c900f0b920a14794902d25d242d420693e31fd622ac49091cd0815000684b90a7211a00047948039051209ec85b902d201e010c85a92e90ada2d241268feb052206240c281a3214210a485987430e262eca0d1d09700023ca401c827b008642d4974856d16920934853908d205a403c7f582910312061414490b7076a2a845d7862d215906263e98ac907fa1a0a0c2ce9f214e42342fb8f7905d634ea021c04321420fa4856404380023ca48168289216e18ac2cc863d214e42340008f290086425c14490b7085242cc3a1871318a9010e179839b0fa60e740e58759063243da000c001205a0384856400189823a7c97490b5214e4234000823f205900062608e9f25d242d484b90a7211a366c6cc80010086092c15e902d1fd61ff440188050afa1f7c3d288a9116a08441098d8b052a0a5c17f8301201e09f485b855b0c564f8c05385a70b8a06140c440438982031474f400189823a7c97490b5000e000402180a50f421e9c3ff883f057a498c97c90a10a864a2c0d142bda5d242d4853908d049640b47f58cc1057a403c315827d216d06260c486ab24c91306779827d216e130485083eb2159130681680dd0046425c853908d24c637a485a824d1fd6352c3cd87a3014e47ac0c884c09a9703746a58d251ef137a6853908d047a0374011862b1bd20af485988030f4a47ac20d90a89de7008c8078ef3285a1e843ff90b92142498c11790a7211a40b466082bd1fd6093485a862f215942e680780231de650b43d087ff214e42341f890b5205a08f466082b71fd60a3c6e7c24d1b9d42c6a32806aa14f067474f90b9216a095c93190a107b20fbc853836d216142e60ce8e9f07ee42b2801c25725591306854841b21650db62b682570b1251120d1cf7912fa127c26083d72162497c853419d84aa0312026d1c7009a00340ce81a3252902a604187f10f4622bc58b80a906da34ca78dc2552bed39ae7358f051db20fb477e4e6b9cd60fbc78d4e6ba2b60fe48a94e159cd6400a2c0d1db0b0136968ed93b51b49166e2b486cb1c2a166a857c76b09664cc2855c03d27ed3e1e04291d926924cda70ece1d2c063e1a056cd270159371e3328dc717c5428e39e8d169da31dd42d685b31da116c62d8951c9dcf266450f45b18ad2181477383830b621dd42d68935274116c62d8956ca13b19d43ca4b3583aa2cd23eec5c90fb93b9e1c180bb2a3a4b447734e158e561c84b088e148b6317ec3bb83830176)) (q (ReplayFast.packedGroup 6 0x355c3858291172506ae0ed80d703e6022403e82351a8233940d58287132e36b20d5c07d05220e441ca838f1b3a06ac67685931b0d06ae6ce8ce5039e07541ca838f1a1206ac54e41db83e60824044820703b60f5c1c98395071e47ec82780531b45076e04485990ed21d7431d81f30412081c1c8838f07ae0a1c2fd81db0186267459a41db8b3201f40ed81cf0726350c6ce8db50522014c9c58d0b057a36245f78dc30db650da15ec07d07260e5432042098112166403e81fd072a0e3c12e86e3245602ba0f9c089040e06740f983f1195107ce0ce82bd03e60a1c10442bd8ed21d7404485990c7601f4148857d040e157c1d2839107260e541c7922b143e2e2c72d82c1057a327c6688cad1bc61fd215ec08907e2081a104c0890b320a342b99473193507ce1b38fb1051902b603e81f51a0634fc6a082e50ecd0226162820703e6022410482c31aa609ec67c8395072250a46fc827d1c4602b438187051f0d02b60f9808904120b0c1c88dbf071e030c10381f3011208241618d5304fa388c1ca8391285237e413d8cf91b7e073c0c08f87057a08340568276858b07cc044820905860e541c88d53285237e413d8cf91b7e081c1c783051a32062c13e8e231f0e1c0c06142c3875209ec45587dd05860b146768d9d069a3622161c7dd19ce22ac6858395072250a46db8207071e0b1413e8d9d1b820d342e38d891a9a408c6e18e2105de0b0a3eec07d03fa1f74162856d180622ac1c98395071e287c4cc904f1a111f764558391072a0e3c849807b0b62287c602836b11ea3e945ce43a99a860ea4455828d0fba33b440443a9813e023c05b87dc841307cc6bd83a926be357c1d4807d1aba33b41048d5a87530c1497482c51aba3414655814f1abe0e441c789710c0a1474687430581762cd2044c1f30722073c0ea838f01120c141d48d5f0fe635fa1d4c3a900fa0a44182808903e6073c0ea8395071e22a468c8e23051206ac67c8a9d83162bba454c07d05220b144048d1d161e36b2404c391039e07541c787f3851206ac30280c2875302240f98dbf1b820b1414488ab0bfa2f32182c00503e633b418283a91b7e362416288ab069a36721d4c07d03e60c14148800504be0ea4146459386962e721d4c391072a0e3c3028eea860b33b403e8391072635ec6af8d5b058a0d2c1d48d5c8113097c0f985df0112001414640898bbe097c0f9807d07220e5404482c51af636fc68c8291060a027c04785931b2502262ef825f03e601f41c9839501120a44182809f011e07d46858d9d1b12190617e82e1170507d603e829107220e540fa8d091b0e164e172864083eb01f41c98395071e2c3c5c982fd1a0d02262ef81f307220e4c1c78d7b1a0a357c6ae92e905d602246558d5b029e0c8493a94171da22a72044c25f0bbe357c103856300fa0d2c17e80fd03ea22a414688091aea1fc421180891ad10c1614681f3840e01f40fe87f303e60c142b682c5050a22ac14382790b26300e55092f90dc51f761628d3f069a35022c9c2c507260e541c78a1f1612413c6728d091a8236b4091811d06b10d3603e8393072a0e3c11882fd1cb62a845ab430583e634143f9807d060a356c1628d5d05c21d9a182c20707220e3c6948d4d1ae21f746c180ff0aca47bc41d88c7060a20149fa8c24860b0bbc6ae82c584ae4fea0f9c7f303e633b46ad807d07260e3c9af8d5d05fa2f3c03e80050fe607cc67082871afe15b491d822f19da356c9af8d5d05fa09e469e92e91956011410782070ac60e942e4830501060fac550802b19221da41718d830b260d341628d74841f083ca7141f3800a22ac6768207074a01f41c98395071e15b4143935f24764ba413c8aa11cb6287c601870b03e60bf469f8cad0522037450141f380fa361c6a081f3195d300e03e920719c522ae974922a8587188c50f41f3858607ca3f9c207180600ac6bd807d07220e3c14382791c46354c2b182050fe647343d288ab1a5e4fd46994c03850a33e23c4c4a90af11c2e03e8e2b1b2d0e1e6d89088869b0e4c1c78ab4858b01f414c81f107220e1c1c9838f18060d3416291d10f121c2c8e44e0b8b923b2a6b7c58b1c15312617193fe92f709e492448279e2624ba412d3ef002251b240dcfc505191c160c0807a870300f43678381006e3122372c37f068d19ce12b8346898f028403187a084d3131c134825706da498c974916307d635ba263c26925d20db4772825724c63b5c1e98eee84d3400c006825724c615b4974916f04d2162478683cc861b131c37242698b7616fc2c486d722dd060e254802d074a192407e867324d625ec40287090e0a20d441d81df030603e446389b720864ffc09e81710d12209c41588251036071c467830d00fe170c02440e39de2037c0718f2281130d2c04482689b373b0477e870f1df51c1e6cd8707094e123c8c74f7997662dbc1578a429edb3cec0c590fe99771bf465d849d094a46524c0c70f0ac22602713c6730a7e3352585cf6d16163db41fb8e269da73b4c1f58fa29da73b4c72546738ac219cc962926a9ed7095c9ab46338e1e15842e48d331156473407c86490c653d9600c8c4105e232da7a6c58b11e53cce0628e3e926b155c49a85cd0e8111de3b0842308ee532a107d1bd041d03ae00280ea80071594001404d800a0132795c5632401381e283907e8987) (ReplayFast.packedGroup 6 0x2c340f882371c76520c729423781be08d471794831c79080606f8201046a0a147174201850a38ea0f8c12901be08bc0f88e3b051200e47e793ef1c2a09ec3878fe51cf107c609480df0abe08d44be8e2f10720a24457827b1f9e481472b412981be08bc78c824104660a2401c82851fea40049f7827b1c2a3f6438785c9290633547a940df845e08e49318fdf0536037c7908289050a09ec01c90811ac640249f785c904761c3ca418cd50e89037e14d8239045e08dc6d7926301be3ec484040df83e2358c11c829b1fce011411792631fbe090c013856324d620d441f883b10721f7c3dd87a7118e22bc05481290e8a00f491d92d10a8e08ec3878981114a14e4173853b0a7e170c815866f2356041c3b982fb042a080406f826484031e9c90780a6825304a40c5898e83e30a6c7f38239045e498c7ef8243050e42049358839115e20fc3d38835239a158c02281f11af235f401383a504f2402490487ed0b92538c18a8d330b960d24375829904021dc407d91d11136192c32282db20550aee38788a50a7214fc2d0866e853708e4117926307e23f7a121c239046e36bc12187450952127c249823b18220b3414d4243847208bc01e92d1047612449fb829a846f090c11b8fe685373f2c8394239845e396474582391b5e498c74082bb1d1e4b443a2829b093e124c7448e87059b194c68f429b9d1608bc72c82391b5e498c14d8fb11d190a6e745822f1cb20aec74793ef00723c5401092d10e8a498c740855f24d620d441f8839239a1e9c457829b1ac609e473683590fda0c54a71942d1a6626340f0818d0dd649b405f87aa853708bc9318e8124d620fc3d387bb106a1f7c41c93ef004200442af857d031602a409486fb014e078c003800900fe20141728e7b21220bec10a82cd0b860a6c3fd87b107d203a2166ce2107d22fdc16e42bb845e3a2c9318e810cc60aec3a284a9059a004401c8f1507023a34935835f107214fc32286490c8e22bc73d8e8705b60d243f68e6d06ae22946b143819d1608bc72c82391b5e498c7d8435f9d16198c15d8745059a00e478a822f1cb2498c74084a9074a15f49358835107620e4a1288c7115e0d7a166c22f24c63a040fd85731d1a0b34718827b050a39b48088d62859b08bc72c8e8b03f615cc74692631d0212a41d2857d24d620d441d8839118e22bc166942506bf39b413c8d6306bb0bc44c042cd845e07ec2b98e8d24c63a0493588351076231c41c88af06ba3a1c29f8649114a39ec6b191db04f20d243f68e6c857708bc74592631d0208ec01e9461059a3a34a418f1524d620d441d8839118e22bc15d835d9d16157472c857d0c8e0eac73682791ac61c3c33785a10a710d369318a2c859b3a0424882bba7ee3a1a11dce8f04763fa2066c0cd0412086c2e740eb849217b40fd4043a09a0e04968803d2196010c13e827b04f23cec87f82cd069a2a9c76680f3268603747fb80eb21360b7c17e8a13167a283a075d2d1007a15dc32a9475043a4462021d2d1045e407407582cd21fe0a141438f3b22820d74766923301ba369c15d8ff7051e264489f83e5225201742ca92c100861954a3a834916050d7612c948b227e10347fb40eba03a432c968822f01d643fc14282871e764504553934304b23fdc76680450522083c17d82fd2232426a075c623203a432c968803d06ce264c84d834b05be03ac1ae8ac902ee2f6a1aec90117b62e1430380951f5503ae01e8b3d270a2f6c50f93ed06ba53940759372859b4b441c0899306bd0876166821d039d0e06002857726be0e0440981a486bf426c1b390cb05be0e3c55082f30e3218f413e835f283e40721c7c03d17d22cf430390f6869b413413e92d106ce096412a948b26c62a9c8658ff7069a426c17e82df17aa18c45f4434da9164b4412a803d0aee1954a3a81cf22310c1655c830507c60f5475b4305a1fa0fbc75c4267a39a1f7c13342c589ca0342161c6e3015d0af62518d98853f09349584273a5d257da138d2e901e508666918f8b1f120fac6fd92e91c89082613582d2840f36c4280879883eb116422e8c5c83e7116461841db8c260a7a0eacdf10a69073e13982711ba905de135835d03a61a0a066c26b019a0d8c0bb81f7003e06ae10c87d68167333466e40ada0d240d483694371ebd023e0508a67024e29f2044d4030a8e502203ece8323e629ba002cd23000a081c04483e91ad900160448599040e1da43ae8395071e06ac04f8005011e01f40ce82890c760a140568a1f07e2326c65682e5194502b60d582850ed21d74044859900fa0a2431d819d040e0e441c780b307e233444ca8cb280fb02b40d5809f000a023c13d80890b321da43ae8393072a0e3c14282890c76396c50f807d03ea340c1758d4080fb01f46ce82fd1b1102b60d5809f000a023c13d80891b620a1414480ad039d06ae62681aa839f0e4c1c78d9d1b8218ac55a41ab872a0e440d5942904fa1da43ae80890b3218ec0e78393071e09e421b8a1f209e2f346d6862b230a23d42908c04839f06741c9838f06860e541c881ab2852022403e82350afa081c2af86a304fa0fc46688cbd0c563cac45685a68357076c6d881f30112166403e8393071e06ac55a92750c561b6c6a681cf050e07541488d43105a34fa0eac395071e2e1c1c98395071e2e4c1918a8c839f01f41c98395071e))) (q (q (ReplayFast.packedGroup 6 0x28145a180c500c6375c6528e4301b60ce409e8b948ed3031c184815f0b6a2814092837f067a367c5a182b5177516d63cc85b52ad5057e5d4815f0eb62d0c6eb8b888eb7566c184470783860a6a0afcba90e0e1d6c0638a0501822a3c0f1830900ca057c5dc84e5246d1d6e063845914091c1e5d481ef0612031c5028bb5277201e4383845d1776184c44c4707951e031c4b58a0486132ef40638a050eb62ed454781e306122eec3b9895316861c1c5d44309975207bc5478bbd24920df403d8309171219f45798bbf0ecf19a408e8d988ebb016c944475b8eb6076c5dd475b818e28145d4875b1686019c15a86230b7e2ef42cf8d4f1d151d6e5de8707a436031c5028337172a14b454742038b32001a078c40117f503be0628b46819309e415340c7818e36c406480ef0b7e0324077820304ae486a064c0c9018e2ef46d8859f177503be10180ef01e23c6c4ab40f181de03245c48665018e2ef4198867d177e3c6c38340ef81922e240638bbd04062d0c0629263000e4eec921867d177e19a462040c784064efc06282030f0254540648b890cca080c9df8b43065a1e046d88bbb03d61d6c04f95ed24420e840779501172a03c406580c7000e2ed436b86c3251218242658bb924860dcc5df9321173d1d6e0648b890cca2bcc08e807b04064efc5a1878103d648841d0828501e23c2471682331e0d03261019225018a095406294fd0eb6092c064474f97ea520463e420384062ea2383c66921f11b6e1b48dd0891b3e6c36d8f61091a3662382c7050e0e3c446cc47459e9e37620fac1f514891c2e92a8d991c9a3942382c7071f3236642468fbe8df72f845f48bcf18262f9236dcf9b091e129c83a46d58246366234cc11d043100160028934822300140884037800a00da2cec0050b391a0e00288028cdf0014631464b800a33ea2cdc0050b3511b6002846c87fb00141fe4311800a0c42045c0050115114600284508b7300142dc44f7800a13da0d0c0050341190e002884a8c83001445344c3800a130a318c00512c5179e00289648bab0014688417f800a05fa2e7c0051c1117360028cda8b9700142ea45a1800a1b522cac005198d164e0028d488abb001465c4547800a468202dc00500b512ce00284b28a7f0014b10453b800a1732299c0050bcd14860028a228a030014b084455800a56a2208c00529b90eae002923c8753001449b439f800a47921cac00512650e3e002864285a300148ea4229800a1daa0eec00503b907ce31e8db10b6a1df4aff91dd04520e3c16886d7018a1b3455f852f03e6271c4ef80690a3a290c51c84dd023e366c0d48e4e83e711640338ab3174e0abc0f984dd1d110e4e9569263001a337a114c63d0b3216d4aff85af0b521df48ee863f0452183c68085b50b5216bc1c386d7070213fc1c8cb2d067d0e06062838a845303146d88d91277608a4adb800d23760e041c88a7f16c62d9c0328aba872328d403382af162a3b6c1de8ba6870327cc5018a371476271c1bb83bd00d22e5a168cdb10c7a16bc3be863f1272183c8ee85a92bfe16d462280c5070236446b793bb04521954ac882d1001a46ec09a8d3103e628e21c7c9f308b22d8a1c0c5af1a020e1a15ec4a505790d7e09383578cd6366216ec36904310aee0f789dd0f0e0dfc1cf86cf1e150a6e0f1931c8533310459f801884cb0694a3c838a848708ec00082f11ee239041f88f7684770b941738d98847329242994215801e085211bc24903f207dc10442359bfa31da10ac01b1f190806b138297296907c634c894882ef0afc619412d8676227a094c00529ba2ab412e40df82ee030a004c41108a9001e11780c501be0804094802b03e208dc003823500120a1c7e7862b062a09e472b400981be001c11a82010abe08dc0f88129045e2c340048fcf24d620fc41d88390f4e231c45782bb1c2a4b4471e87e91cc1002606f8007047e36bc0048200800f08dc0f881290402037c73382311b5e08e40038e6900130ed47d84007961a399c015809f045e49ac41a883f0fbe1eec3d3823b1c2a4b449f78e53255e004437d80a7000e002415782b5025a3884172853b1d3a085417d9090847749ac41c88af1076231c41f87a7106a1f7c015822f130208ec8fe88a505ce394c15a82b10a763a7491d80a50a8e001c8d582fb042908e606f82371cce07c40948201050e3f3c9358835239a081413c8e78846f07c410081290056037c11e824101ba08cc6d78239048208cc06e82371ea60ed4586818b1f6240043a7926a84770bc43878e2684730a1c800926b107e1e9ca1682791fb108de015822f28c24b448008e1524d620fc41c87a7115e50b47ec8279161a47f43168ffa83e3080406f822f03e208f412082331b5e08dc7a9803d25a2385424893f71ff908de1da81170952127c7f18e15059a3ffa0f8c20101be07c473382311b5e08dc72984a9093e124c70a8ef9059a3bd211bc22f007a4b4470a849127ee3bd20f8c20101be08bc11f82351b5e07c471e803d25a2385424893f71cc507c6254849f0926385473282cd1cc504a610080df045e07c40948239046a08dc71784a900724fbc70a4239825208040f880df045e38ec01c93ef1c2a520c2548e52825304a4100c0df045e0804120823324c63fe2100c0df045e080411a92631cbd080611792631da907c606f81290402) (ReplayFast.packedGroup 6 0x3752112ce9b044a3e021eacfa707aa0fbc1f18f9288e3348c550446fa28644d41ef8ed887ab391c1ea8e4888db0964a00825b0ad21b2c84744698d9624ac3a483c10b3511968499036885b09ac50f442b8e6a348c1428ac0831b06347af44139bfe08620afc71f0e5211b42dc403b8076057a0c1c03b030506fe01d81be82cb00ec0b2440980764f9a06dc03b01b5101e01d87d4838f00ec0e343c780761e5a1a5c03b0fb10d0601d8754859700ec47742c78076233a15ec03b11410a0e01d889c838b1cb43918228837331846e6416b8eea1cea080d2bf19a503ee6338d372a4d02c624e86fd19760af47e340758522269a01dc07501f600ecaea8912807714343f583b501f600ec05885690b121b2c2db8aa10c2d03ee1a080fb0201043668a8f728203243c48881011a962412080c101051201d2080c075122a09ec47588e50abe099c31583c681f70fc4487403b906200ec48980fb07b2244207dc03b12260f5c07d403b816215d401d807481f74ba448740cf955201ea03ac10d00ea033c4c988fe819f0d040dc83b5086603ec0dc88e50162043403a81c50682239c0b588cb019e1e4441d926b090a1fac36586c90d7a243c20983f11062244492882290a021c84b0540fb868202c4086807501f623fc0838655281e243c1f8828281f7239c0dc88e5038a02c41a085630a4e0b2c07d81011196194c16388df23861c0cb0542cb8372239405885230a4a15dc33e867f0e06191432988cb08de219c45785390c460f0448a862b121d06e605881c5281a14940dc88cb0a460d2c058810d038a119447f810108d221b4406864d085619e41a082cb08121faa0dcc10d038a02c4399856f00ea194c95084071a5613d40dc890e869704340e2842b0cf202c423288ff0682148c29281010c9a121423787eb10da2034a0682cb81621b3c47e82df05960d2c216442b835201d20e2c1c511ca11c421581c511ca242c1a088e70056148c0c8850f112a1e9c8fc842d84fa23aa215c90b0682122c46584970fd6043403a80b10ca65024418810907b20a0ea708910838b0d041da9300821b239c1a0802b0a460714472810d1216129438888be821b0d04086890f05060fb43f54283838a04344878413106202c414188cb0682194c1da84bb27fa10ca209c3d70681043605882831196239c1a081c511ca158c329802b0ad2043424f87eb0d9634ac38187210e561cdc20886790aae062c6328f8711d6177446f410d816215a414188cb11ce0d040e288e50ac6194c29385230856237c16393fd021a11cc20989411e26155c2cd85890995071605882831196194c1a088e70a4a10b448781c5084250ec46f86a30d961b346f087eb11fa213c24f873e838b10b448780b10ade0a0c46588e7121606340e286831a5510b614188cb0682239c291855f080e242c252818d0902539a203c341016215bc3998d2b07da0f5c1f887eb1062244436480530976248c045428391ce0d04249963b10ce1e444268891107649ac47285231bc2237c210963d1215071605885230a4a1a8c36586cd0fd623f424d81530a1e138c43f888e837324fc1cf41ad8a2e05d40d640cf8c9a040441940b1819e02c447381b90852244a0dcc0b111ce033c438828311ca06e403a91ef106a2104203842311bd06e6058948311cd033e438828311ca02c4473890b019e06e44898559112620ec8f7948300e906e605888e71216033c14188e510e2107c44688de819f0a0c47288710e1a158405888e70946129c48980751a4a243c20f88df0bc618ac48a40b1850621c447280b112161c342168340816321c414188e501620d040e288cb0a1a1fac2b0809f0a4614941da91ef095216d441a883b09e615fc3c580f9118e31c447f84bb05d226dc9ff883103722b12058c871050623940e288cb0a1a1fac2b0809f0a4e148c03a8109078600f433c870f2386237c20d84f30afe316447f84bb05ce18cc4758ccb019e4e8c309873d178a24540588c890566297a286cd23122610261f6890f07de4ba448843c3821251020e2c1c50683348c48941c5805637ca0dcc32b09c206e40e2874b068254c49db83e5270d0d06293852507850a0e2b889130eb601d429385230a1a0a0c042840910a61e9c43885650856124401588cb122a0d0469a891103022fe2141c28311cd143628688de8eb715c428682830b6a21c239fc1531102138a388c83b031a31ca2dac8e711be244c2b284a9085515c6286828310e215c447388df0b6a109c48545b58a4637844278893280601d4253963c8a1b0a0c43888e70a1a1074489450d8a1a16d4216450d8842242a216c5230016128c91a4341810a37848f383408857378442494e6816341f403a88cb01624fda207c4e50efe259a141c8710506148c212842d085623ac46f89131216103c251884f112614342dac71108e30a1c33c43e180ca0a6c3d68158867f4b24909833e840f286c5f14173840e0f2422a817324a50c268d2830907da1cfa184c30907c60f8476a43099c2e44c2103c05b079501de3ed8077051e031a0afc11d16be11c45ac40a3940a0c24547815f0b6a081c5a18799018a018c003878127862bcc03d8b89023a375c0518e42840f057c063875b040e55aa2dac15f0612031c2da959b02be031c18485b517121e049e18af30ed22efc1b7807b151e047410c8373173e)) (q (ReplayFast.packedGroup 6 0x37748348a350ada13341b6829d8dc651e20c2c5771f8903e60148ddd20d24d7c81a803d0ada0b8c0fd8991205211c40434031806241b48318029030a3d7c01e8d23209a12446ee9069053a520c78f926b106a03e4164936b20510b269af9035131626447f0429da0d600c483681851ebe00a46919063209a12446ee906926be40d4143903f05da3a143238a350ada15940138589134216d20c2c031006e348c0c240ed80522cda01bc02920d2348c6ee403181da0ed40148b37044e28d2014c19d1a4640d40188f5f209a4ba48348029205200dc83687891a963f8201bd03500623d7c0148577006607eca4582c8805300c40148f5e80632674974803720da41a469180c504aa40d4353904d1a963f84018832527ee40a414e9062806f36c42bb807b006e4b9498788652a9e083452d86c90729021e81a856d25d228d41dc856d209a1624974819b0b6a4854742906d0d461b448318185004e159424886471ebe00f408393532356067c1a482090aa22ac431090610876021c33882ed11ba40fc13c9006810f021c82643b990d628d461083358b125442192c02926da3d7a014c02901890b260568fe0830b413483192e91d0a41b42b28185146a063e2b6818d8b1216d20c2c6a30dae07fc81a410b9a462c92056d02905c20c7c07e822f03fa0bf4056825d1d0a5364238814f0a7a208419a86a31a465532056c25920d240a4056906d0f1203b6691904c815b166418f81fd04ba02b481482fd05c2500482683d720b606145e840ad8aee02b412c803301da5004826849320c6194c4e1805324be12ec039858d27fa493ca2d40ed822e0ee47c840ada052092c7f0825920d2095481a8117015a03b4a00955081db095481a825920d2092c7f09029015a15dc83382fd05c2042c0768fe1206a40a417e80fd05c22b2c33d8e0d0c8a194c5ec82c920c6500440588b1209a1ee42848cd882173f8481a902905fa0b8409280ed017a1ab48328fd3064a4da401b905481db241c5e840ad822e41b452985788053095481a802904b2095408b873b04aa40d439080ec80530964125825520ce02b439b9067022e19540c782eb207e0a1414382791e3e06348359007005213b41a482db05ae042c099418f8caa419cb0592e5085640fc265818f20c6123c57f40ad822e02b404692e5085658d481f82eb031e2bf2390c11704b20954390873b815a15dc9cf472184b2348c39b85770caa1a0439084b312862aaa39bc25920d2348c826855f04963f84351825520da0bbc3c484a92052132c831855b13062322076c25920ca376c0768b331189084e38f82128e67159c2da472d80f652b40f54725806a1c46a108d8d07e6434a37ec67d2ae63662355c2ed05d63662341c66517c60c8c603464d812a1f4c64a8fac806b193401a90ce8c9b43943418d8c806b1934756803523ea46ea341c64d1d5a47d433cc25925f1197620784fe8c9b348c70290ce890f3f6c2438fc28c77486c61a463989ca2afa0c6c18d1e3d15162a585450b6911be2379164898b2d4454f806900f218e42628c01017a2fd433e86671e0913162628639953e2d44034863915a2129a31cca9f16a201a400484a6898b2d4454f806912aa16fc55292f517e20d1c262461b882216d230bd6252c51178e3ab853486af55ac7f68a1f13320d5a2eec2d50cba0b622decb05023e2a8a2dcc01725190af643d82bc8b6f054478745b58b7a11c42db4097a746025a29ec7df01f214f49cd444988e21aac1d0c5fd2bfd0cfe992838481d302fc07492dd267d07ae7bf81eb1a463df20f5c1eb07d6390a113c5890335084e394822883d70fa49748f848337084c2388616819719f45ba807b1b3101563368d98801300241178055136230cc4928373104901560cd822f0012001c02a80cb03d60dfc3c08aad06e625820f5c19b0012001c11791b10196186c3c0901b0741032e1178009000e066c60582268013066c3c082650f02066c0f580cb243e07341178125073a0dcc82f85890822002492940cb83361e0406582658bfa4772065c781045e032c9e186d7018a15b4931935f0b76162469683d483d7066c309822f223903de2b6926304c9032e0cd822f018a032c0f580f68193487c1ce81cd0191066e0cd8781045e0cfc31c8449000e18ec96682270c1e26c46198577129e1762224c33f045e0314224839308920cfc3c0921f039a2e3413c839c88931b5c117926320060034944822f07010cfe90d83390f024f0c1178449000e0cfca0d91c719150cfe117921b0892001c3c080c5067e589c93193c31a5a32da19fc3390ff20a1419f4449a43608bc93187812786031438e89a50d9a400c9af8b49052e447400680112512166c22495012bae37bc06382b10e4a0f522cdc2a904f21d42224c22f018a11241ea419b8bfa1e040cd82870739066e1179263033515c66f3924a88df11bc1f58cc48ac317f4286433197c20cc461c455997fe2dba293c133064114962388db10ad64222291c13f2ab1143e390872b045113ce09f81e300ca13ca286c4710c7913d637c927089e7116443a44e380d238fa265c47d27ba4852253c0c51d1504de01e960b25ca04da24fc3d91eb907060e0865310f91276329960a89371954b0544978ffe3d6c24d9050891709249dd403b80762b8a240c48107de0fb47814481a2b20fe476b447389b2) (q (ReplayFast.packedGroup 6 0xea326c33d08a63cca30dc5ff0c350b2634c82c88c37018c79942c98c9a30fc33081310c3619745638d1300f601e41644699a5ea30fa330cc3f0cc24bd463f46618cc21c0c32e4661ab3630fa32ec64d0e9e19f403d8d131b31193698f8c3e8c7b01ec68981ea8c3710b461f45ff801201da2dcd13710523fda1e4c3c9005d16464cf808f1b3114d638186fc8a370dbc34c44c58de21bbc3ca8c80892f116c90b445388a601a403389ca88a727d40328a80889b0f0439f844c88971ffc24b905287bb14d41ec83f121490eb614383ac87a30acc35c43ad88e218142d586c70d7614ec3ca86cb04fa49a455f860700f6030c181d4ad0431016e02d844b07a10886a398e010a864a620bbc3af1b8d04be0988177044201ec0478db100f2492c0978b0a84431b5c91b400f801e400a0bbc1e7026308844fb8b711506078c1818b5102460eb45ad8c150ae21dfc098836706de2b949618b6a82632dac0bb8ae50a3e2dac098830316e22d440bb8ae5044219b438194a119fe0314262837d1d9104c61818a8316e20eb45ad8b51064605dc572822113ee078c0918c150ae21dfc0f5813125362d849a982c1098a3a421d6cb6b03de48840bb8ae506fa08845418b7116a2048c181866d0e0619f46cc929b075a131476443ad86062d441b7836b15ca3cbc5b0430396d62dfc9728ae502ef4924541837316c22d441bf8b7f044227dc0f0811d075a05dc26784e5098a2dc45bb850b0e2656ca0bbc37f075a2d4408e837316c22dfc0f7822113ee078448d8503184e0c0c0bb8b5a875b2d4408e83ab8302032a110c42d16d50796348866080a3003400a8221128901362dc824b296900be028802f27460132017c02f00a315842dc404d82860134a5a402f828652d4017804d9386530c0268143143e52d48f88a291eae413c34b80331a962512017c051009a00bc0a194b504fa289c66491f10d6e09ac061827910d101462dc8143296a335c0d591fa809b0eac48f8a28805f050ca5a91f1005e0eac514804d138603142b0807300a20a146fb864c809b52d40a1802f00e6014466b804d03ca0a1413d828910d2270c3eb863d075a287a026d4b5028601349c541e5a886114c0f243ada96a0bac0ce8a2883cb510c7c983dd1f3d050e05b81e50286585c54d41e5a96a0ee41d695ed2b82352c09989c31452160c0a18439051a06a47dd8aa7086652b434192e503ca146c43284a90132106410694bc828752d41dc83ad2bda352ca72827d0ae6181414388690b22050c06145b9818a52d21d6c8e1296a352c77b8ad314510eae0ce94b484ef400c007800d08e22d242dc926325d217fc36b85fd051a0eac13b83ad0c2653141c545ff88e20d1c2b6847106a224e444c43ad8d860eb22f8cd25146916e6b0c83a108e20d1a2d0c7230c3511ce9c2826d08e5165e64288428b230d8c2cb8f588653348c2f883290b42111439c870486530ca43ba865d1acd0ca6709851d065253c49cb80530b2216843bc92e5249a25d493a853f17e24e2c46295cb098639d46618afe865314742dc83cd298a16442d08bf11c26493493a873f2c4e37a4709946124c617f413e8cc31bfa0ca22dcc2872c4e1cfc006825d258e17fa1e5c3c9079615342dc473f8b121cca39dc5870e651cde5a092748e430c8c4e746498c920b9c38787a281d703ac0068f948e0b0a2421844c389863ba2047c7a1011d1ae653480a28a47381c3a685228a4f149c19946a791ea2fa2347cfed180a287c334846e8d171584931467ba56e001a319c2e70c6506560ca94770e0919c62c985aa804f009c1db46579ede01ea322c36f0d15148e269852289e7135c27941ab801a06aa261c6ab1c390a7e2b6829e818f195c26140a3818e028a31bd2a9192518c631b87f68c4300f459e41bf8a0a06fa260c4d30981185e18f8db88bf73a646fa45db962a26b2294c77f0a5104460eb81108baf0a1c1cd45cf8396075c2f3457196da1e1c2b8930715cd15c60c085708b1b17ec68b45718ae22e0497a8b6c8ae32dcc5738a85023e1c0c06580bc898f117401444c599ee2a0a1cac0c5072a0df41bf85bf0b1a131430b83950ae2316c26381270246019c533457180f615c22c6c07b0b7e3f444bf8aa5024e15c66918b0a898b01ec33e83950b7e3a2c2628f051ca634b45ba44c58b7e3a2c1ca84c50ae25572242cb490c79120e241907120ee121482945799a2a241a1d5c5d70bb60eaa2a8c98511e514f61d58613298914d64fd8e9c8a1313949e544ed8d2e16cc1d444e38f0e07bc0d4853489272f9c5f6881115f9123e983807a88db150c2a686930dc107762d6863081334f4c04c81dc88cb389486b442d872a486a1ebcd7301110e5605b83948773346c06243958d1e41ea164c00909c503b62168028815b11b47ea40898ad216d2043c65508561a0201bc5750d722c9c8ed85cf0856196a014cd2300523954018c86b0053021c01b8d25072a00c404380ad005202245928057a8121534a88940700ae0682043cd23010d02b669180ed010f3d7c16480291bba41a4238824d04ae3f8481a8087015903e62ba86b881db03e40764137821204da07cc029059211c4692904d20ce15b49af829708ca40d47f0906d094603e41dc808720520bf45e841378ca604da1cac029146903b6076803f27ee00c2192d26314690b2669180310052) (ReplayFast.packedGroup 6 0x4942eb8607073a072c7d68759063218840468f97286e450a025d13f008e00a45a293bb1d9a3fdc003857d02622a9c022828904fa3cec80e80dd1b15011e01480fd009608c4023913f11f22a9c09882410406248476640478052025407e804b008e083c1c582310e3a432c0ea8b3a841f012c0624047808e012c1c04047847e012c36b8345225208fc12d8ecd008e08c48a0804b01fa00a417d82771b9e121413c8ff71e7640741198291041d08fe02580c50dc6012c07e930b001a012c9564231809603f470f802f0ace08c42f78631070d08c670f804b01fa0254014921b015d012e0178259009508a60148921050e096414282791fee450489f8f3b081a4072025c0fd005e11c40258257219608a4554838b03aa02540148b7d00f60e42114c0fd012a00a450f838b03ab02448a182ef05da0b8c7cb90ff2136520c08394410871012e017847122523b341178029052e0a2413e8ff71e76407406e804a81fb08c407e8257005d03f611482311c3e00a407e913f11f2075207ed129008e08c41d3809500524ab45a4935f073200340108f3b1f2e450c06e81af13da240c1198ff701d61f2484d82cd01fa202c3c987a50106407413c8f6d014d06be1cc914326be3e5c5a48f3b1c3e450417482f1213643fc0758279035e4072118c0950052432c15b823f1e7608c4766823d01ba00bc86592b7072226f2118c2b7005200cc11892ad28ba0d0a118d0cb005208c46a58ff6847f432c014827b050a00e4a4190ff15923e5c1758b4d047e4ab489f434391f22a9c09842b7a7460a3c8948029045e07dc0fc802f049a09647fb82151d9a513c3f187f110020adc13d87d7054e23cc15485b903a611da15bc0291e76037415b430f9ce627ca166c2fb061e26dc84d4229818a3b3204ac0952bed07565538241026102560ea8db100520ee4062824b25d23fdc553822904f60a1480e94f5012a0a445d7422983aa00a49748aa7227e03141258ff703f20ee486591411e765704206901d144e09e46e480950b05075606b80291c3e0a2413e8287219603ccae0907d203a0254125822f1fee53d40258291151a44a45c38bd306462e4a0d7cff70b92020c12f809f005241f406e823308be0a448948dfd13d5060e1748182834f030c1048162822329ec17782e31ea9031e01e8135020642ac27287e0800301ec28f8000809b048c0578111180a01347f680ab1eae0d5c0f58e1f0686031c2ff84a0818f4b9403e826302460da410c81c50d42311c09f959901b654a2026c1a7018e013469189b4834f04446028605024602bc69185ff1236187425081cb09ba476c7ba82c11cb60cec327404d824602bc04886cf0d7a07ac82794b91a4613946f493830099044669181230e0614d43368d990efe069c24d8110834f33fc2974111824619b46cc853503d6413c32789070af2072c48d80911a9632da000d2e5180a048c0008f6f0a69000605d92e5180a19b401e81e9035e0de42508d2726d650c4057930703aa1d6400082c11cb625b40dc40c7859a11f46238461143e55ac584822925ca04441318685018e305c18f81a6845342ac7738a1f2ad63014336849d1b3104468558ee7015e11e43bc82290156044428186051a46527c4a18091289a0f2c66b8cb682234b9403e90ab08c2133c7738a1f2ad62c242728c4708fa04fc256815b063e413c32781cb03ae04442908f29050e130a256d2e504c602bc3de87bf10e61f2c437896f0db612b472d84a10cc60cec1bd84c2859b42ac7738a1f09ca3d5c1ab82cd03d512865ce8fa5183d122601a81eb091212848774055824601522f1c26b1a4116c65f18dd716c916be65a8db117b916ae1d7803a84773f3411d800105e23dc22c8c07b0b2116a657e85a194de0c8c58345318a5e14c42c7c759185513f61cc8091044e00d4243c15103d5062e798818b21790ea633a8619075111a645c885087330e6413b825712f10e6636686710d9a15a42388347073216841eb442f807a0e3a14ac1d3039a178c27e40ad890e07aa048c0ad075a11c42348d23087210bc04886cb0a8a0a5420c858f0b261aca14ac0ad08e211a436583c1052a15a43a287790b55163e36580ad08e216aa292c60924524c0a056cd23015913b656f82af13bd0e7e0578028815b02b4365856906a2347c10843919d9a053c7cb435986b239ba113cd231d523a8c1f383d3006a089c7524273824a09cc2d8872c84e709cc092800f015e16b42d88263143e55ac093904f00f613b434b86dd2972250ca62964307a9066e8d8858f2c59022693a8dba801f003c9b08dce801f25cc044800f08e236c431a86110336527c214908925ea11c44bb808988e217f41c889730c2202246aa86e512e60e4423883510a4a24e21c8cdb1128e16a42d785fd001e1ddc238807910be184c307864d13563bcc6c28429071658141bf839080e3251c1cf400f8eee01c470f91dd0c7e183c308864d12d2348c219800f299501c62fc87770c7e183c30880710c9b253c04440718eee18fc8ee847112d2348c6d886e3086601c4a65461b89523b4a2ffc37b268d00ee53981ef2772199401d8c5b00ca17fc5948aff05922b8c03c8dd70b4648dc75486d71dd917fe16486650076316c08e959b135e131a01dd21b24920cf403d803b13ea17fc326403b86720cf418f807b0cca186c5a7864d06e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3d042c48335026616d20a8c15f01d73d141f780ea80af3c5c02b80eba5d238da02bc15f00c63cc40138f0f01d63c9c02b92151e8503ae17787b480af3cc40138f0f02be15940ff86a30585009e0af83b525d238dc0a88f4501223d2c02b899102be3cc40a88f4501223d2c2b292e91c6e00f42b683b50dc6009c41d88c707b23d0419a818f02661a8c3688c491e4e041c0cf82d5242a08240758ab105da10cc1438f36804f4ba40af81511e8a02447a58565004e38da0a8d2e904a638da031c063047e3d141388f4902a23cc4354815302aa3d2c7878c691c6d05461388f490ada08fc7a2935f28e63c3c0a88e3684e3018c11f8f450d4a1ab47a58f31102609c471b92d10b6d08fe11f82b902be0ed4138804726be4a6caaf423f80c60ae4351815f076a08fc968869d192d08fe03186a302be0ed411f8e37056e0b0e0c786e685730ae4787423f84b208fa15cc2b904e20ae4161809102be0ed4798814f047e38da161c06304e23cc464b814f04b238da138c15f04aa095c13842b982be031471b814f1e620fc47a4836d0dcd018e03192e902be018c133c3b5047f00bc0298029013247ea075cf4b02be0ed47a1895128fd015e25189511e8e015c373406382be0ed4031955e819f09240754063819e099c7a58e37047e3d1412b935f0dae19cc78780bd0ae24874178811d00c63cdc4cd89e6819f38dc798814f1e1e0adc95b82671c6e3cc40a78f0f056e3d2c23880f3057206a479b82ed0ada11c41268029058600f479b80cf02be0ed49fb895117c5033e01e927f2c6a033a161c287249a00f413e85f7143d0ae60af8f470946019452a803b14710ade0af8271876a557a133c15f047e3d141da80912abd08fe11f8f3102aa38dc0af80c504b20fb47a4425387de057a11fc15f047e0fbc71b423f82be0fb412d8f4882bf348c79d41438e3e1ca41d68411129e057a04ec09d0ba6383206bce1f04b902d622e82c8813302dc13880f320fa57040368d23028602d421c8099086502d605b80f320fa0ee46a582711a46050c11f804700da09f405a862f01ae099c0f6d6170a51035e13880d719323cd47f990d305221d4c3c240b5816e570407981ed0772352c1388d2302862f4c21694e51b622ad412980b50c79094e05b80f30772348c6d895c11a9609c40a18bd3085a2ad428f863c83db02dc07983b903da02dc83e80f300da09c41298529053b348c01741ed850e02dc079827120fa0a7469181432b8201b421c8099ac2e0f340f685130a96026420c429d856e0a7405b842d1b620a1c21a851f29e618f215bc0b7077203ca14ec0b701e60ee405b827104ce0a1c8744267808e115c05b842d2c2e0cc45594253816e585a11fc22f20f108f61d0835104ee3dac2b682791e9908ce93186e2831709ac4668818828f07dc0fc821708e5045608e836901b503de30d846e80df4f7423e8906809f1c7407b4047808e57dc6a7842d2bee031412a802900de013c6a5814702664ba405b81150d461a0c06b8f311fe2439c015857d0abe0edc41f88370f4e1e34a1685a7202a09f48744147822a03146a5825500de013c05b92e9076a035c0178bd324ea3cc4873802b0abe0edc41f87a7285a029c80a818104f201ec0c54115818a352c12a806f009e4ba41da8115028e00bc6a580c504aa2f4c93a8724828f139c5f893dd0cfa49d401784bb1dfd045697483b5005e031405b806d022a585ca624115a5d20314037806d009e02dca72825503f204541da90570d9212cc280901f2c1504565bc86df08da2abc37094f11a72105408a8653028d062e0c581ea84630d9c10392cb122d08a62a6858b28cd083e1c280c3043108161bd901683ab3acc75183591c6507067e48f62835f1a540e040ed959e00d2067c50d28f6033c8e380c3211603b4503418d916a0d82069d2db092d01ae2b585b4809718ac09840479a46010e03580470086034c1d1856d00960a5caff818c81a7011c03580d3008616242f5905e81a7010c06982572195034e021831f049a011c021806b01a60e8c10a84d929b2012c0fb82091bfa09ec13c8cc921fe1adc07ed2490185034e12994fa812b2d149dd82c280d7010c023802925d23b3403590cb04ae4d7c1b6848b035e3e5c89e8ff702a208cc53e406b808e010c974856d063e01ac9dd829c80d700a402192e91d9a08f40259141049a3fdc022809503aa083c89e90ff02aa0a1413c8f3b2466407406e82050f3a01aa04ac043049a3fdc23892e91d9a02540148a1f01fa0a1413c8f3b203a037406940fd863e08a2025c04325d23b3404a80291c3e0a2414390cb1e7643fc92480dd041e284a021c8f9008e00a4021804b18322a9a025c0fd1e76010c147913f0052012c118825504923b347fb80dd008a1c52118c043008e44fc6fe804b04f2432c87f820f17d206643e990f681fb09ec0238dfd0085012e0238029168a04c41208ecc808700a407e8aa72282012c117913f0086486c1248ff7046225ec80e42318572099c3fe42298c0e0e741cd858f1f59010e025802901fa2a9c04a804321fe0a1479d82291d9a037451f4043809600a404a8a1f03f2083c865825500863e5c17882e52286426c84281a48087010c8a182e71326426a07ec04b227e02540148e1f21960a1c87f80fd143e083e17682eb2286010c7cb40fd850e387c86580950052) (ReplayFast.packedGroup 6 0xe06023956a86db011c50f4361808e4fa21acc047188d0d460238b088693011caaa4343808e3fb2198c04714950cae02389ca8633011c4e742fd808e280217dc047142d0bae0238a1085cf011c50e42e5808e284a170c04713810b7602389d4859b011c4f942c7808e28c2161c04714550ae60238a2e856f011c4e24277808e275a138c04713fd09a60238a0c84cf011c5014259808e293212ac04713a5092e02389e0847b011c52b4211808e2952104c047147107fe0238a4e83db011c4df41c1808e282a0dbc04713b106c602389cc8347011c4e8419f808e29920cec0471441062602389de830f011c4f24183808e26ea0a9c04713cd052e0238a628257011c4e340ff808e290207cc04713d103ce0238a42816f011c51e40798cce0d6a023c0472bed014e58382b515be30240298b1900e62c7460984d714dd01ce34a8549081e13942b485ad07521a04329959480a72c6418f8e1f14de01940db8b1d09ca01ec58d94ad09ba070412d8e4e8067011c019807300a601e412c829c81332c248278c4709ae00d2040c2632ad6128409382dc80ff10049a24075a4ea30d401a404f80a600de023938a8007013c7638e1f1d4217f407f8081006e000c749807f012201d2027c5df01fe00dc0018e93009e3a8404c824d08e2397417e80b72492241c55a40b78ada15140c783c11c1a31dc5ea80b71a4a130a04cc56d013208cc6228acd1add026609882970295013e12b8277009d01fe10c859705c22a7a01bcebd00fe00dc75e80991cfe18b476383ad00e9026673f86231d7a18b476389f91a4631da01bc6231d7a00dc0408ec70c5a39fa040d35f1d4215b401e80031d2609f41448e7f052e02647388c8f013a3974691829105fa31dc6fe89fe806f01fc75e40039d7a00dc001807f805a18bc73f4003806e000c75e8e7f0c5a3b1c6918c770cae1cfa01bc003006e01fc9af8ea10ec611c40798c8f14321c845128621147d01fe0018189160100de001803d24c64ab4580400381fe000c01b80759a46387c75082191d920bbc2fe8e7f013209f414482971ce2323c63b8e5d052237f44fe4037800617f470f8091075a165c73f8b4920fa48dc00e40039d7a348c75b812b1a463adc76e803704323b2425480750846348c75b8edd1d9208642548ec71d7a47bc03a8401107e1e9c01b8503196238d473f8c8f0c5a1fbc05385e5010201fc0c385c501f20d2c44588970006094c75f40f99d8e3b2410c8ebd1a463adc8f78839115e00dc76e84a9106a01d473f862d0a721c242f285c50b8638d464787ef0102100443185031962094c75f846b09de12c42788885058d01d67638ebd1d6e054c75d40379d8e3af476181831d6e010473f80370c5a3afc07c841f1d7613ac5a4824d1cba09ec03a8e7081f315b407c403783063adc0208ec71d7a15b410c8e7f0c5a00dc07cce39036203cc64789e508e207ea01bc04120063a847618ec7006e3b243a1870d05de498c2388c00806f061407c8b27006e42720c1cec71d7a3b0c10c83b51dba129421c8e7f0c5a0c5413d8e7082a724b473f412b81220f9c76040b78aea19fa052c00f11f101b61ee909f21320f9474a4047816e011c04c92e90772348c6d483b91a464ba40178d4b018a01b4ae0921b17a607b493a408587f200b2024d0b1241100b6691802d224a01241448f38809301248899045222a441c01691250056038404280a50f3e09f442090191f8210f40cf91108093411488a802d224a07fc21284211e724484070827d20322c0401780c5133a092c6fe81b11e7e2fac7fa402d9602054c82285df204a441c580856304963fd40249019051a47fc148948311662b0c10c883d222600b41db8423094a4482024d04511f2177c8128b01049607e40198049218644540ff827b1e7210cc513823d01c2026c6ea872114490126024819d02562c02024c049224e204c07fcd231601012610882191b7a0e940168565095247bc41a823f0412430c70f8255224a068c79c80490306425447c9025019e001c0984049a8e6150c70f912504aa03fc88d91cd01062c5ca7185c906920a3c8ed930d212a01247fa423da22a07fc11e90448347068c892423f876a2c02104cd23220e08644a59095063e03fc104911b1e72352c13d89b8841308240ff9115047e4112129c57f086508fe177823d924e038447c8a188413411488a91ef107e1e9c3c2827d2031068e13d9025062a406207fc2091d8a03fc0ce90c281ff08f41048ec51a46441c8f7883b118e20d43ef802d0066125407f864703fe0bbc0d187b70ab60cac6a58ff50b824cd4888423d8aca084669191068413348c56a41ff813241120cfc841239a201c7e082910876589c7fa415f8bfa2572074c40101d1054e5a2802e81d72dec24884a91f65015e01c9002804323e497480eb02a24ba402b85fd0c4609a4345935f2006003401094ed04ee09e40a9853d031d054e021846f1da6382c73b415188e20e4a075d2e90ada11c42fe95ff047a498c10840578732112423893f10725009e02b8027056d018e9b4866e80af057c13380278ada009ca398e3702be0fbc1ec8f4506da3d02013c0571a9603ac7a58057049a009c7878e371e620bbc03189a3005103ae0af809101d5015e2b680571e96054433c8e3682a3057c04883ef1e89015e2b6815f00ae05449748e3707b2)) (q (ReplayFast.packedGroup 6 0x82c06780c9011600b41208221000d022e9af808a819f02c40288059025e20640c58297127502c60118399025e016c02892e5041601649318e1f030a204c2bb83090162032406782791bf9033e120828c81930e44353836b16ba0ad416140b184d60de440d405180b601649318023025e02c402883990172204c1848dfd04d60e64409812481731afc1cc8e1f123219dc30c850f0871014602c8051017224ec1d980c90eea33bc09940c980b202e41d9893b00a2016c011838504f24c6c15481d3019e36ca05cc12f00a209e42b684ea80a302c4028805b00b2498c0118e1f025e0a3413780c90da6400c2b6801101721cf464186ef0626190c6f780768173008c0589263025e387c028805b051a09ac02c80b9011503260118e1f01620a34135812f00b6016449d8c8300660492058c05b00b2008c70f80b106ce2d240c2827b1f8a24ec1d98c83055217b406f40b1830a016c097805100b2498c142808b94b201da028cf25018a02c4968805924c60c2402d812f0766032404584ab0eea014415440c980b20ecc49d92630612016c09783a316a646c41358cef024902c69af802280b701649318023025e29cc06483990d8649241cb81010b0a02c423b803d10c204141c7892f00b6040a058c1010c3e03240119249072e0e64097935d14e601649318f25020600ec058817f25110406011833901920404081c05924c603140119249072e00243c08a730472023c1ea4101a36216241d18c868193008c19c8781018a016493183092362166c01180590f0203149318309067246c41d1808b1412194c18491b1074652840f787c281171b6449d83b30d2a040202cd26300461b5c02c80c514e60024047807b01150166011812f0722031436786d724c601dc02c92e5041619b40ec4059825e01dc0118391018a1b3c36b926300f6016456f812701170b1465b4059800e30a40ec80cf099a12c2028c26b0249008e0dc8023025e073400e839100ee048c02881eb007a4dac03d9431026a4b940818a5b0c9e46c467e4051839a06e402c80c906421a5c028877f13c6139404541cd837203243c0921f039a0b145578a4714b906e606280230192498c96881b9155200240478cb6837304bc1c8801d00ee048c064926304450166062802301921d5c3b0865100b2136415681cd03ae487c0dc83b10aae149c2ba84f8837301641d180c90ec20ab40e99271039a192a02cc0590372008a111c0c5196d06e6328960a824b02e41c2824080b303243b0875f004604bc97281251aa219dca57807b003a0e44a568223166207aa011c2a50192256c640812f0046001c154826b005a09e413e8c831c35008e09782a501920164011820b12b61a5c02881b90722068600e805500ed0166064895b19020cb4152832706ca0c8409792e504160a8491d827904fa150c46b822b00b206821b2c0c91902256c193803d06ca0a941ce812f04f209f464183a701860906120802c873b0aac686854324750d9640c826b238e24c40bd810706c90c9e064895b19020c9c135931b03a634341b285430a9a4fac16c4327854a04bc1c880c912b6320419384c304f20cb63bf8ce8864f0b5416b8017285d0a96064895b19021e041ce89b1026709e467440c989da04cc3c080c8826713b426c82a502661d942c283270ad24154190872c826704bc00e82a5072213b415482ad04d6075c0998527095a2d7456f82cd2ade0452193c2a500f604bc1c889a5255a15b400884eb04d609e416d84c2854b04bc276818b07220074152832d064e149c30b888909410a9627682a5039a114415642a5825e13b40c582a5120e04cc250c1d7134a179a152c4ed054a0aa4228c12f22390a9606284ef0da213b40c5812f07220a942508b5d16ae0b041878e90854b1144152853e89df13bc27683a30dba0aa415681d3039a075c6f68321018a00d43ae92631b8913be972812f0ad2269434044ed825e0a5a275c9a50aa112c603682e9196d07ce09582af151905469748150825f17f4097800903e504be2fe862303e604bc90d43f186660d1c0628c530b7e0c3c758402d826209f49318279005a18ac884803307e2000a120c003048200b2256c0af04d6001c25092ad0022269416d44a1800e0e44062801d0cf609e427e84c2837300f449e801b03711276992807a836715d40d98d76892f3cf402b82432c19125631480288923049c10c448ba95a383c10c408181020db2165c689276e189c40f82ca81330d4413183e706da1d9c1a14047808e0262040c047010101d60238074873f011c1cf4485808e2852187c047061d025602380948003011c0004477808e16aa239c04709d911c602384a088db011c31d404d808e01320d3c047034d11ae023925c8077011c01d4453808e1a3a1abc04706ad07d602381f48893011c229407d808e01f221ec0471ef110d602389ee84c7011c131420b808e082a216c047210d107e023904e8833011c4f84415808e176a208c0471f5910360238cd687db011c7ab43e7808e301207ac04701e90f9602386c48173011c05c4163808e058a1eec04711e10f6602389ae879b011c59d43cb808e1e621dcc04714c10ede02388f68753011c6e943a7808e23ea1d2c04718b50e8602389988737011c5384393808e1d1a00ec04700390e460238ad0815f011c057438b808e396a1c3c04723e5) (q (ReplayFast.packedGroup 6 0x4924261803d013a011c39f8088808f032c2b38e1f00ea0a242fe8297019a0a1c26180b3007a027413e85f72492103c02340cb81be01d401980e11a4628b470f801d04fa032a070c033019d037e019827d1bfa033e6918308819b181433e85fd019a0eb452d8bb6819b387c55780c98efe14046b2407580ea037c70f89e3019206ec07040c980ea1de4064865501d903263bc8e1f006601d406f89e3243615cc70f85f3050e09f434f801105b61bd49438129155a074408d40118d3e004400d81fb043e251203ad2151c3e486c2b9827d050e01d42a686550cb24f3c39980cd05aa17747ac81c903a2074c264842f019103369e792152436004400d8107125e032693a80ce80eb0a1c2fe827d242a387c90d857305b20b5c087801100361d7c0fd892f019a13d403a92750191033e36f8489019d03d670f921a81c31c0491b8e1f01be278c07080ed246e387c06f89e301ea3b3c08985e923d21504167847e81eb387c23e8195019d03b691b8e1f01be278c297951f01c3144c213807b0cbe0ebc8f480ce81bf387c2b380df0d2e1dfc9e7853b0caa050c34040df8e66387c2c5873b0636072c2fe83c103ae179c2df873f12be0eb479792370a62109c2658acf00f605dc01a40cf9b8e03b2065c10d011503266918e1f006638a2050c0f70085025630f95ee811f0fb41b6408d85ca04ac191819c811700cc12e40798066360202dc033164901667dd84951ecd01462158740803b014400e924880a300241a3805100b20abc159813100b600cc964823280b7014402c82af056604c42fe805b27aa0074004808b0b1a428c30880788117014402c82af056604c42fe805b27aa0074179800916de00cc931808b012a0a62045cd73011a052203cc5771b2a19fa02dc05100b20abc15981510261016600e9249059a016402d839300f2003c079407980b60e4c992805100b611cc00e812b0726127428d82e480b7016400e800905e616fa02cc01d001201642b883b905e603fa02cc01d00b249241664059803a49242d7832f000e4eec931892109f10146028801d2492099a028c01d249201642fe805080b3016400ec0a1011e01e400e808b00b60dfc5aa40a180f200745a6837d15b9023e03c801d00b60dcc5a5408b82ce1bac03c80090ae200741b38a7d005a2d3a03cc01d06ce002402d837d06fe0dcc05e808b055e0bac17381b700f20b82045c01d00b6002405e837306fe0df41b38ae9170a2e3c54380798dd6059c01683a880b700742d740519e1a008c5d3402d8ede01e200ec02d264a00b4052801d00b60abc01680510bfa3c340118af080a3007402d82af06ce00240288bb117960dcc5488ba312aa04540b3813d027e2e645e08ab7099e153c3df87cb0616028a028c05b03c20074157802d06ce0cbc0458373011e2a4c5d2811d028204540b38b9b027e2f0c55b84cf0a9e1efc3e580510325023e1b9801d2b0a1dbc334832f011e23642d286b4811f078415787c50a9e2a2c2bd80a08117007402d802d06ce002421e8347011e105404588d90f8a1354064408f855e023c5c98669065e47dc06582bf102a0bd2047c32f0d12023c06588d92a1624a426786af0405032e3e280c9099e1abc06540c9855e153c546408f865e105404588d1102e033c9e0408b882a1dbc334832f0191016e004808b011e070406f805b06e6099a02dc26906ce016a06fc0a50059033e0fe80cb82a2001a047c02d011e032c052825481970024016801d011e032c0458955023a01a42d284e102ba1f1446c86b5014a0d22065c0a5033d023e004808f0163068c381807b0cfa0154108408f803a022c19786690ede023c058811d03be50fc20a8373057215ec0ff40b18cd2007419781f30ede0dcc15b81b10d0e02c446880c989aa4eca058c6eb071a208c141829302e1023e00e8009011e07cc05080af80f60e9429a408f803a0cbc004808f06e60d1c396408f811604743b78669003a0cbc3818009070a486c1a28ab7099e16940348160811700b400e80a501f200240a9876f030616940348499049500b600e8367015e0df41bf837307ca00b404582770562061a045c009076e1dbc334805b05620b1c375816706320d6c164405b85fa1bac0b381ed0ede19a41ad80a2805b00241db876f056a0abc57a81e1174215ec164401d803a016c057813106fa00b202dc01d00b62b7c9728379067e016e00e81e70bfa3c3457082dd00471164010401d8046486c00e81810796049c05280090195008e00483470302023c011405181c20082011c009003a02941d5401d801202bc1ca921b015d0026097801d015e486c097801d015e0f3400480f500a2047418f8339086a008c331805b06ce0dfc1b983e505ee106202dc12f003a016692480ae8047008c097801d015e29cc03d40239c3e008c097801d015e0f3400480f500a2047428d821907ca0da4102841880a304bc00e80af001204c4539802d95b60acc16e4023825e0074057800901ea0f341bf83e500aa00ea00ec0b1025e016c0288023072200749af92e50342082a00ec02d04f2016c0978023072202c402892e50416016493183b305520884184830d003a01dc8558054805b04bc02d805125ca082c067802301920e44058805924c6387c04583b3005a0a3440d82a9290617b41108496805b04bc011926300b2016c02880b125ca) (ReplayFast.packedGroup 6 0x8c5f4800f17da1dc40528847117a4f6c5c382e500ca4e8c1dd8be309ba0ffa052c2e5001e21e4443877f29524c1c5f3849315fa2f8c2308523123a2f9202cc05917c101c62cf877309c201c446188db037901c63d987c70536070c9cc405980462fa405e859f05ca2a6445d852d00ca2e1c5e78b41072216fc253402385ca076c0118be080a34b945f6404d85362a62007cbf3001e387c02692e5000a1dd42728f2900f6348c28e94230c8226d4332400f800a0144007815e80a3013428e805900260014004835100a205aa02cc51d1a464b940268005048a1992029cbe5295a04fc071404d814a013497280050a3a348c014824501690136052804d00ca4b941c3801306ce00141bd805306da11c408e838902ce0164207835909ae04fc0ac87bd0f7e0f1c3e580d903250166004831f0676036c09e838a80a7004c0288009000a014c4d480d1000a07e428e863704362caa029c00500e20022026c00925ca004c0028e9f04c6014402684cf09ae016402980718b5a16cc28e8b2a80a74b9400287751bd612f40298b2e80b300241d18b5304de07e4151405185022d4c013404da5ca002474f826300260dec1b380050e063ca41c18b11163e014458385a9009a4d52028c047001101366069218807752b402c4013800a004c70f80198a3a1d0a009c013000a1dd4262959e8027348c9248009000a147406292e50e86091470f85b1089239f2008ce8f05e238fa002c7750cee00ec28e8005012203340088d8f0e8216740ee86f30b1200240d784791a46120a008c005002219d433b86bb038a186404880130a3a00ec9728d2300f60132008c0050732486a002cd230cee01c40fd822d0026147401d877501ce014400280cd1b1e1d049389491009a02e413d82a8800b039c33b807103f600cc28e86750eea1af400280110e822ab406b40118022139423c40118ec21dd437a86cf0cee039c28e86750d7a0014972803b0066004c03881fb045a014437980e9002214fc05685a9015a1bd4078827b04ba52bc00c40e983e211fc07440f1836a31bc20940e9810203ea073c2850e6a0512038c039008219d433b80710d7a039c1098941004d039e28e8041007210e2038c51d019a10e2026c44b06da01341a84051a5ca01ea01dc101007612cc5f9403b8076140c33b86751282009c080877500a100ee0818071007619d433b861912720e0416480a31282082461881e1017e116c07480e71ef61ea40b3816910aa307461e82470a2a03c2074c6750cee24e4164803b04122504618845b0206078430c83810146009c04f86650a3a348c21b806501d1040e01d92e5163501c601d92e5278e383a009c6750cee24e4038801282031bd4391803b25ca040201dc0a50075040603d848a81ff00841cf40f98732089a00bc017035503de004839a815702ac00e40f58df60b92071c1e307c1018603080e281db1dbc0df40eb8d364152064c1d916160bc4580408f848608fc11d407984fe0c7c0a340478676051a018c0f5006219f4064803100f2009c2fe804700521cdc0474047806201e42fe8e1f21d6011c01480e186da0f9c3348342808f01e401380471c3e035430f83a327021f9c9d182ab083a13341408eff040e42f2064c0c9006201e470f83330cfa267c87540c980f2009c2fe822f04fa2d4c1cf403181ea1dfc06486030cae4c1c03c8033004e0e8c2fe839f050e348c0fb8031034e0c0a064c0c90efe17f470f85f50c060a5c30040c980f2009c02385fd0122032430f80f5073e038425f829c81c3011c0488e1f0115037e1778b0a80f3387c90d80df01c2011c03c80911a4600bc2b785fd1c3e1dfc27284bf0d7a083452d848f20aa34e45898b0b01961a0a070cf6f01bf19f403cc02701be3dbc03c828701c101e62fe80eb1a46387c03c40eba9e611741b040e18bfa159c233844d084a469a06fc0df00f603ac22e83dd074a0382075c07b0bfa387c31e8d130d560386143821881bf17f4044c2e508ba2fa2013c0270bfa181470f80eb0112493498f84e301c1022607585fd004e022419884850c0a348c70f80ed06c203dc33480df029503de86b83d307d60fa48708eb529f643e2076c5fd08ba30da075c0890c0a19f2044c0270bfa181469180471ede139432b80e101220222070c48503ea032c6cc866d01be052c22c8c6c81bf117422b8258819729d422e83a4804f00cc01385fd0196037c691820081bf181470f8287249a09f41448573008e17f44dc8d23005200cc02184310a56264c2ec80eb070208c411a40cb8052387c143924d006609f42b98027008e17f4210841d040226e4065801d06da07dc045809101be0054944902118ee0bb423740df8ba2387cada8dd502f1032e15482a7042a0a54a6540a19c7e127c7ad401980da0a2c00c82df283d009e0198289008e17f470f80270196024414b80292436348c02180a109ca241c27f9021011a1a0c06e809d215623b2050c0cb1a46387c90d8033031e028481040cb9a46032c01985fd1c3e00a400482010115032e01980471c3e139c589921b1ac1028670f92751c2600bc399873b0b160c5a04ec0330141022652d83c8808f033470f8047279e1a44349894c808f0a1c924827d019617f414f804725d2159c1e0873f11e60db403acd23168d011e06592e90512159c06680750bfa387c6918287052e)))) (q (q (ReplayFast.packedGroup 6 0xa48018993009a02cc2428097081e50c4a024051a9060a342b68d25012210cc513800901361e542d68993009a50a41d18ccb0dee0792026c9930df20632025c65704f200f4801921b001a15b42da85872b4e063c14b803d012217dca41802b1a4a28d4006843906860db42378595096900ae302803080430fac014401587ee00a2006c78304ca1584062800d11f215143c1802b0bfa31e4b0a801d0c2201ac6ef8d591469003647c804b002a00340108783005617f436092d30866172c6ef404b8042333c2b080c500120c92010c561018a012c3c1804d001a014c010804d001a01441ef85610012012c944905c809b1584062804b0042015c02684ff25a6533202bc1a5264e26ca029c7190aba3b7a028c561018a012c0048e888097133cb1c85130ac2031491b80210f060fcc1fa83db0096014438c8ceb078a3b8c22a890919e901462b080090042133c062804d09fe0c02026c7830a6e072cb1c8513005617f469d891d2512571c006801525a6377a025c783099e14dc0e58561018a00ac2fe8acf009615146a3806b06ee35646ef404b8ac2031469181a4808f0b34034812a80571584062802a808716048f4402b8056015c47c402b80561df4b0a88f90c2a0542015c8f90ac21a2c96c86e2803f09e46b5400b8016348c751400b803e3acc005851d0061002e005801f00623aca005c0591d6a3abc251801f1d661c0c0158e33001620ec449851103220a1c001402b803e0a24759401f80de007c75784a300e638cc015801f1d5e22fc41d8893076a014c2ef8e0304f2000c0c88510803f010ca41804d1d4e171c023801f076a38cc029804b24d63ad441c88af114a0142026c3b50086007c023842300963ad4719926b1076231c02989931d221924028404b809a012a023c01f076a011a00fc3b50bbe01cc02f8eb51c66010c00f926b04a620ec74888c70c920f0c0014073a906010a00fc043185a007a02fc1370085007e00f83b50bbe10ca00fc3b500a6026c0218ea9007a007c02681091fba017a00fc03d00a6177c0258eab0212007a02fc3d31d49007e04d801f18b2017c665404b81f2012a021c3b50086014c039805080870ed4021407383d63a8c719807324d620fc73e87a70fd23aa2021c1eb1d46010c75a84a923de20ec41c88c7115e0d74142800280971b8c7588e7d000e097402540739d4612a40218eb480a73a8c029806f9d6a016607c8eb107d23aa2029ce331cde3a8c4718eaf00b207ac02980591cde3a8c71988e30106172401585630bbe49ac71087ed03aa1fbc41a883902ce473405494e3056602fc22e835280b338cc73780830b923a8c25491ef1c421fbc41a91cd06ea538a029c6631d56264c1e18e910c66000a026ce331d4600ac73e8053008e013418a8e6e80a7188c3158eb1049a002414f404d9c663a8c023926b059220e4457804d1d6a47f4028c2790005013607c88f8808f3aac021c0f91625009e26e841680472f8c172805115fa078402c843b004e008c5f4845b0086027c0378bed0ee2254c5a6804d06da0374019807900a601cc023859901ea1394825407980f22f8a039c04d00a201bc02c843b15fa0b94021809f00460db401980dd17d207845f6877112a62d345f1845b00a6011c07a84e500e6095c77c40538cfa55cc778404d80de2fb4172802317d20164304845b0182014c42888c10f620132029c02317d201bc5f6877105ca014457e81e100b2030402983f901a5014e0118be90b3e02f402c82e500a22bf40f0806f17da1dc44a98b4d08b6030421d8a99295a014c071812d0bc101be0288afd05ca010c00780bd00b2008c5f481e10ee6254c5a6806f17c6136c2cf809f0876009c22d80c11a4614749e384370802091c292885706da037442283ff0776369454c814d0a5a2f3a021c04301122fb45f1805105ca008c5f4805908b62a64a56807b09ba18347da853509ca2f92044c05105ca008c5f4805908b61474a56807b1f6d010e0218be300a22bf402c843b004e0b940118be908b6141c28584a517ce2fb479486b3001e164c05e859f00f63ee2021cd2300b2008c5f482e508b6010a03cc4dd153101be17280590182008c5f48be525de215c46a843b09aa12e407a807906d901465f182e500462fa402c8a9900de065c05e80510c722f92037cb4d00a22f9454c802317d20b949728bed00de2f9c282851f0c7202f433e95730b3e22ec296806523362e1c5e78f0104b63ea2037c05117ca145c284851702ea4b940288be51532008c5f482e5017a19f445d852d00ca2e1c5e794d7029a264c8ed91ed081a1c2a028c06f00a22d32037c02317d24b945f6877105ca2a640f1895300b101469728bed00a22f9c257817d17b61bac1c4802317d21dc454c84d3027e0164304808908c201bc15e84b680df2a6402c82e50d0e1a3405e8bcf067601bc10b83fb170d02260118be925ca2fb43b8851702ea2a6402c860905ca13ec200824710b20d04343868d017a2f3c023836d09e5014602880bd00b210ec2748463095e2a6417292e503d2147c3bf8bed02e6141403283bd1dc2459c206847a80a32a640118be900b21824076805080b3008c0448be100b20b94007802317d22a6405285990b462d343bf8be309ba4c1ca5680ad170e0db405f80e300a604f42a4833b179d02b6a56807b2702083a052c2e51532) (ReplayFast.packedGroup 6 0x40657c8a9481fb19ac6cc83a5024e034c09182b514ce29b453c819914d5035e022859f00b102ee18f8059017614d40cf8c2f15b22ce415a80db0b2204f419b8c1a8093035c29a804881cb07bc3c380e5243d03ce06280b281cb0cf4070c0c5001202ca06ac257007102fe00b828c817729dc05e407187de434a022cd230a3a181400b8438808700f430f80d507460b442a3893c80830dec1b9800c80434b940218f6f0082067c26380208083011498f804325ca010407988bb0a5a11745d98c0f00e20c7c2ac8fa9168230ec2798c4a808b010c9728045098e095203fc0330165010e98f92e5014202fc0208abd01e63cbc07e8c3b00fe303c10b80bb157e315c1278043189502ee97280a1017e01fc60782170176147c07081ad007a4fdc8d9875f0639038607e92e5014201fc6078023099e03cc0208c3b08b618247978c230712261c4c48abd030231440b680e5027e312c31c814d1886553c07040e580ca03040f18441080e0f1c1a584050f821ea442e8443077e0564072811902421e3a03fd2e501e6010407e8c3b08b603043048f2f18460e2405d851f157a078c050828f017e08bc0c0813d0202040c03f8c510dda05b422081c702ca100c202882b10ba110ca27845f0fca4c4c1aa882f05820dc203fc4cf25ca2af409e80f30082116c060860903c606049b781ad0706045c01e832327ee056c78e807f0f79040e55f852d18ad040655e813d01e6010422d80c10c123cbc61180bb03c606040808c5126de06b41c1811706460b04b07881d0f8a216c0ad815707c6110a080cabd027a3cbc61183890a3e03cc0f181e902da071c203881d10ee4edc62b891b0c72310c267843f189503f69728f2f18460e2428f8abd0082028405f8b4107464c1ca548c0f03fa53547b7876d18a2133c62b86ed059604e2070c0e113261b52070c02325ca094462b405981ae366429a804900b20082069c3d1074902ce08580b301f602cc435802901c2095c06940e18602102c82e40b38166348c43540b3809602446918a35031e1b4405989c9244612ec29584f6816702cc01480e908ba0caa059c04b0052038469180b281c3024402580291d1e38fc6918e810952486c104845d01d102ce1f58f5b029e40c2031c005016600149b485190e560384031844528d65312070c41b005d003600680e081f7003470c40f9801a0fc204cc00d0131032e00680ca8003003400040f7801a11c207ac00d08d903c600681a681db003423540e9801a0b22073c00d02610366006839481af003468940d3801a372a066c00d052d030e0068262817f003410540b9801a107a05ac00d078102ce006956c815b003462940a9801a1042052c00d07d9028600683e6813f00344d24097801a313a044c00d07b1020e00685cc810300342c94079801a308203bc00d074101ce0068ab480df003407b406b801a0e2a034c00d07010186006835080bf00341a1405b801a569a02cc00d2901015e0068bae80a300345e3404d801a2e82024c00d180101160068ad68083003462a403b801a2f22010c00d1919005603d92e519e62afc33e401186ce008463582f100763d9c0198015002100ee12b8031a4c60066010805b25d200c400c81108063016c9748021003231ac028803101420bbc5194031801a09e414282970ada063c6fe8335184209d42998ab108660ca40184019801a15b412b8e19003216ea010c03b004200cc1834021a5d23a3c01d802120b100ee6cc803b17ae3a3c012804124c6400c117824d002e31ac81c8fe91e4609e40a78045201600a403080488077420c01980151d1d00e600685be802f02ec0068057002e15dc13d8039050a520c01d821900be004c026867f0ca6195403494910e5e0162034d6352959017e00b803927de005c14294830076086433e8607295900ee00b8039050a00ec9f7867d1b42181c061403b802e00e49f7800d050a09ec00b804d0026015ca41803b00b302ac040877b00c500ee0068289050a005c00985770cfe1954329827b009a00e4a4180590e5e4614126803a80af005c02b809100660bfc592404d802615dc02640579a460146019886a803316245a340178176348c142924900a20a2414280170032015c62f8c4280af0a24142827b002e014400c9483084649240148917001a0b2481e82192076412480291ef106a21047e0845b0411014614282890032520c142827b002e014469180fd1bc9014632d89c90852123200bc00d04f600e41428289290602ec02b81f900be01bc0348607295a014410c820f002e069c11b817b049a32041b1406980de520c142827b0176015c01c806b002e016403494ad0ec2083c0bd939c80d70034a41806a80df0034a418289050a09ec05d80570e7a004c034806ba4920d5a034c059055252b4124821724ea07aa02fc05f0026017c39e806900b20aa4a568dc7049207aa034c00d24920e0202fc00d0cca0b2402f805901460acc125823d0a360bea02fd4ad122e086202cc55504922b2202bc0bb2906276c00680f700ee0e443358d99024e2b7c0068b21056a0622029c00d04c60e041a1835f06d90146006836d02c61244131404da4d219fa025c00d052e00f4801948300563494048804b051a01340c7805124362a6c78583a308a50146015804b009a063c2f8404d801a520c146829701220144006803d255a)) (q (ReplayFast.packedGroup 6 0x2c011833b067a504407280188017003c019801703f207dc005802b0036348c2d6824d004a045c003806f1b760fbc0218029286202aa014cd2320623fbc01980d70522404c13c87d3193a009e55f80f0804b348c00780330016005c0f58025006a01b41f780291e5a03748184025801e00cc00581eb004a006c6918017004600ac0488019004e031c6a2944b19420bc406e8ca7005209e4091811d014e1e7c3d391cd107e22fc02b40278046486c03b401b8066003c00d8117000e01bc36f94150099006e00781eb0036348c00780330016005c81984f92a4602ec06e82790fa610b200dc00f03d6348c06d80230066003c81984f91146006c03b400fab36003a00dc2bb1866126c4d8400f810a003c00980230056006c0138033002e038c0468055157e168403d820f024e1a0a02ac00701221aac647401b801e008c01580bf04be004c0428599049a07dc00d80b9011a01cc02c845d248e182c038401b8efe00ac05f85b30d2e25149ee8907039e52e400d80930136113c041400f810a16cc691805504f209340fb80e3017a02ec0468073001e11741c28abf0d06001c048809c80ab008c04285b30b5a00cc13c8285049a07dc02a80b9016501563bf80451a461a5c03c93dd121a07440e585d50b9603ac9e78a35000e0152042c0db0a924e0c14e40599ea22af200ec01d067a016406982b31b320d24058819e80b301640744069801207dc0fc80170766021413c801300d252b4078821880d323a4044805580d2018402a80a0810b0ecc04280e580d2018402a80450141036e0458038804f036c0134067851e019a000c28f00010106147804081a70a3c0694053851e014a00ec28f00390036147800c81330a3c04c40e3828e009a070c28f01ed037e14780f481b30a3c07640d7851e09ca068cf69004d032e11b8026818f0b1401340c3842a009a060c28f018502e614780b8817b0b4c01340bb9bfa009a050c28f014102be23a8026815b17dc0134083851e020a03bc28f00ed02ae5fe80268153136401340a581a2009a035c28f00d5028e14780aa80d30a3c0344061851e018202fc28f00bd0256479802681130ab401340858552009a040c26d004d00fe6939431280600fc4ac8e110a8624bc1e74071a45a11a2036c06d029e00d202bd01329c64352028d18707ee3bf2016cc751cd61c3c016404d80160fe4038403b81020f5a01cc03901ca492406c921a804f009c130803a804f028c02b80271762167c0228bb30ee2099c54680650111009e0288027018e2eaa013c267010a2a340f1877f00ae11740268045004e2eca028c051010b13745464051808a2ecc011866d009a14d402b877104ce014455f8aef03c2142c1b7871b1f8e144c5d64051808a01345d980230cda366452d820d0a6a1dfc02b826708ba021427280950d7a024454681eb00ca0c8c5c994b9079e392c0d9802e804f04fc01387bd110601445d394a9260e2eb49708aee80a30304268404d951a028c09180228077013401d8045010a2a4c0728a9124360cdc0118a51151100ee02880e5008a2f2c134803b010a486c19b852d1735014602680a501ca01443b780a8814b01340728771015a07040f1931f15ee029401140ad8ee20134054c085263e486c011833714a209c457581e3014b15ec051404d809a2bb498f8b9c809b2e740528ba3008a2e940268773010a2a2c90d8023066e19a45c884df014502960728b9c812b1b3c0038d98810b0074079406f806a001c0f5406d82aa121a033c023014a02a41b9879a8097161c2e78228808749e42238432800f264c003807b0cae4c7ca818552800f486ca1889930046019c019807f007a01ec0f4816f0002010c691806d0096001a036c02300662644b13806c800f001c045800901f1019e02286570cf9011e04a8500800301a4000806080070214001403980de00e4033804680df038406283470666002a01cc2cd01ce117403786a3015a00e418780c51dd9022624c802280df15c47b782cd01ce11741668a7f01122d740578b6f15be50f40b3806f16ca047c18587cd0f9e1f043d781e30e0e009a057c571001e0b32044c08914fe15c405d8adf015e13745b240bb8efe411c272817c815f039c166845d01fe15c43bf82cd01ce117404486ff14fe01bc2f18023023a02bc071934d027604fc18f852716ce066c272895e815f0b3406094a916c502260448f2f15bd02265b48b6514fe01145b786e90ae201bc18780c509ba13045b384e51d1101c60058071006901b627c8c4105c601b2024c0df03b100b62408cf0805304ac014832b008a095407280ae80534c7c09540238046492c02480292492486c0d4804501ca19f405e802d0a3e02ec332808901d20cdc74b40498046492c0728045019603a428f8048805b035c0119249017a03f4011804505ce0b8498f8373036e0bac3758167005a0bea07ed5f50045036e13580be809301ec02440cb819602f406bc0e50045032e22e804505ce1a8c17d80cb263e008a065c0cb00f614d205dc04501ca016490d924906ce0dcc05d80fd01ae0e9429a82e681af01140728059243649241b98367017603f418f82b50b220cdc06b957315462c145ef8bd9027a047c06d40d7808a01643b98367063e366406b81010d121ac446888d3116e041408185bc820b2a5c08f8afa82071bac20486250e2d) (q (ReplayFast.packedGroup 5 0x2e691800b00660024001800711c228b4735800f00020034052924901a1003600092490019003e4c980028017002401180330006001c08b8d2318ea39ac176871100dd002600180070012002c01980cd019d002e0048003000e00f40008033004607e413c800f015a002c0088d23016a151406a85b51b76161c00b80132a1a010417194750449005e000806707f9004e00080de8023003c0058003007a07e413c80ad0066002400380010bf648dc006400f8006000400a803b0115002e01980090006001c03a40098002063c0fc80330006001ca0181a4800b36ac9c18081104d000e0018d230056005c00084390866018c33e40039a46001412b80030012002c0118033011e3d940089249001d004612481f703f2032c06180a9014a476c41340038012002c0118033002231ac65f825700050026005923704f2002c03f8009008a095c01980cf0176000400680d900a24662007ce6b0002003497280528013348c03f800b001209e4019800104ba0c2473593831ee602ec02085e88017008c019800501f6002c69180c8801700cc00280b3049207dc0fc8023000209e4005800f017602bc273400f86fa0dfc00e400b806600140598001001609e4019800501f602cc01180171a4600ac0008439005e2c2c0ec80bb05d2028c0068c7b0e621c9c188400b8016032a002c023005607e400b803300020014691824d031e10e4237800f18ee0bb417881ea801f00040c78d23003200cc23785b50b0e016c05a82790b2a025490d800c801300040fc80231a46006412680b504f20254004837300170dec1bc80988013093400080b503f209e404a85b5031e008c69180190a8a00cc0258e0d2436348c015800100be49d403580e103d63514a258a51058211947f2900c800b348c011803300922c4a000c00b000200240028d23013e025c04885690aae1624077400580160004004803324c62c8c51680050d9e036a005c0010012002c003800f018a4d7c1a6400f8016001c01e8001255a1b7a005c0230002002401840058d920014367938300ba589c24d960b23ee011a000c00b04ae006c0078001019e50c401b40018036003c01f800b0036013c00a803d001e0cf470f81f9145a506c000801318ea00b401080f08003003c005801b009e28b4011833d04f2000405d401b8016095c691800f11c2003c0058023067a0cec0198a2d03f207dc124801b000a007c0138c74803f0014331831f06ce09e405d806100d6028409e8087003e0de407086eb05820d3c407401f814201841b3807d0182007c08e82f9102a1f443e2864502ae019405b401b80d228b2007cd2300161b5c01780c7000e) (ReplayFast.packedGroup 2 0x7201140018007000200240198023000a348c0c780d507ae002c6dd8cc10609002e00081f9000a16d406a80b5001200ac05f8003007a012c10e91aa800b002401580bf03f2000c003803d0002002ca0a8015026e2b2c045800511c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32940 : (runProg 6 (evenMask 217) (s32940,get4 s32940 0) p32940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h36 h76 h82 h86 h88 h90 h100 h102 h104 h106 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s32940 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,Z7395,(R u1 Z3 1)⟩,⟨Z924,Z4801,Z924,Z924⟩,⟨Z1871,(R Z5585 u90 90),Z1871,Z1871⟩,⟨(R u86 Z2797 86),(R Z6639 u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z199 1),Z3729,(R Z7564 u88 88),(R u1 Z199 1)⟩,⟨(R u86 Z1111 86),(R (R Z4930 u76 76) u106 106),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2135,Z5854,Z2135,Z2135⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6796 u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z426 1),Z3984,Z7691,(R u1 Z426 1)⟩,⟨Z1350,(R Z5112 u90 90),Z1350,Z1350⟩,⟨(R Z2347 u111 111),Z6106,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3175,Z6880,Z3175,Z3175⟩⟩,⟨⟨Z671,(R Z4536 u32 32),Z7814,Z671⟩,⟨Z1542,Z5312,Z1542,Z1542⟩,⟨(R u49 Z2609 49),(R Z6395 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3297 127),Z7112,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z35,Z3581,(R Z7454 u104 104),Z35⟩,⟨Z960,(R Z4827 u32 32),Z960,Z960⟩,⟨(R u102 Z1958 102),(R Z5661 u32 32),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2855,Z6691,Z2855,Z2855⟩⟩,⟨⟨Z249,Z3774,Z7596,Z249⟩,⟨Z1167,(R (R Z4977 u76 76) u90 90),Z1167,Z1167⟩,⟨Z2152,Z5955,Z2152,Z2152⟩,⟨(R u127 Z3063 127),Z6818,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z473,(R Z4076 u76 76),Z7727,Z473⟩,⟨Z1396,(R Z5145 u32 32),Z1396,Z1396⟩,⟨(R u102 Z2394 102),Z6234,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3209,(R Z6956 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z704,(R Z4668 u106 106),Z704,Z704⟩,⟨(R Z1656 u88 88),Z5451,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2665,Z6455,Z2665,Z2665⟩,⟨Z3373,Z7136,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3642,(R Z7517 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z989,(R Z4857 u32 32),Z989,Z989⟩,⟨Z2001,(R (R Z5736 u32 32) u106 106),Z2001,Z2001⟩,⟨(R (R Z2910 u88 88) u104 104),Z6735,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3831,Z7639,(R u15 Z309 15)⟩,⟨Z1236,(R Z5031 u76 76),Z1236,Z1236⟩,⟨Z2224,(R Z6002 u104 104),Z2224,Z2224⟩,⟨Z3105,Z6834,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z529 15),Z4172,(R Z7752 u104 104),(R u15 Z529 15)⟩,⟨(R Z1442 u90 90),(R Z5211 u32 32),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2524 49),Z6302,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3227,(R Z7002 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4737 u76 76) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1783,Z5497,Z1783,Z1783⟩,⟨(R Z2699 u100 100),Z6526,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3434,Z7159,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3694,(R (R Z7539 u88 88) u104 104),Z141⟩,⟨Z1038,Z4901,Z1038,Z1038⟩,⟨Z2083,Z5823,Z2083,Z2083⟩,⟨Z2961,(R Z6772 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z369,Z3873,Z7659,Z369⟩,⟨Z1291,Z5065,Z1291,Z1291⟩,⟨(R u36 Z2262 36),(R Z6046 u88 88),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3122,Z6852,Z3122,Z3122⟩⟩,⟨⟨Z591,(R Z4428 u32 32),(R Z7779 u104 104),Z591⟩,⟨Z1496,Z5255,Z1496,Z1496⟩,⟨(R u49 Z2546 49),(R Z6362 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3254 127),(R Z7089 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4761 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1826 36),(R (R Z5534 u32 32) u90 90),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2755,Z6567,Z2755,Z2755⟩,⟨Z3500,(R (R Z7313 u88 88) u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3557,(R Z7408 u88 88),(R u1 Z12 1)⟩,⟨Z935,Z4810,Z935,Z935⟩,⟨(R Z1893 u38 38),(R Z5602 u32 32),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2814 63),(R Z6647 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3739,Z7568,(R u1 Z213 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z4953 u76 76),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2140,Z5867,Z2140,Z2140⟩,⟨(R u63 Z3025 63),(R Z6801 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4004,Z7695,(R u65 Z441 65)⟩,⟨Z1363,(R Z5120 u106 106),Z1363,Z1363⟩,⟨Z2358,Z6122,Z2358,Z2358⟩,⟨Z3188,(R Z6887 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z685,(R Z4551 u32 32),(R Z7829 u104 104),Z685⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5424 u90 90) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z6406,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3317,Z7118,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,(R (R Z7494 u88 88) u104 104),(R u1 Z40 1)⟩,⟨(R Z966 u81 81),Z4837,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1968 102),Z5700,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2871,Z6707,Z2871,Z2871⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3800,Z7611,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),(R Z4986 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2156,Z5970,Z2156,Z2156⟩,⟨Z3087,(R Z6822 u104 104),Z3087,Z3087⟩⟩,⟨⟨Z481,(R (R Z4095 u76 76) u106 106),(R Z7734 u104 104),Z481⟩,⟨Z1403,(R Z5175 u106 106),Z1403,Z1403⟩,⟨(R u112 Z2492 112),Z6250,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3214,Z6970,Z3214,Z3214⟩⟩,⟨⟨Z716,Z4692,Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5457 u32 32) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,Z6474,Z2678,Z2678⟩,⟨Z3392,Z7141,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R Z7521 u88 88),(R u1 Z100 1)⟩,⟨(R u82 Z998 82),Z4880,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2019,(R Z5741 u32 32),Z2019,Z2019⟩,⟨(R u49 Z2921 49),Z6739,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3848,Z7643,(R u79 Z334 79)⟩,⟨Z1259,(R (R Z5040 u76 76) u106 106),Z1259,Z1259⟩,⟨(R Z2238 u111 111),Z6011,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3109,Z6838,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z555 79),(R Z4200 u90 90),Z7756,(R u79 Z555 79)⟩,⟨Z1447,(R Z5222 u90 90),Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z6314,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3233 63),(R Z7019 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4743 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),Z5507,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2707 49),Z6538,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3451,Z7164,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3703,(R (R Z7549 u88 88) u104 104),(R u36 Z161 36)⟩,⟨(R Z1048 u22 22),(R Z4906 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2105,Z5831,Z2105,Z2105⟩,⟨Z2978,Z6777,Z2978,Z2978⟩⟩,⟨⟨Z378,Z3877,(R Z7671 u104 104),Z378⟩,⟨Z1298,(R Z5088 u90 90),Z1298,Z1298⟩,⟨Z2295,Z6062,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z6863 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4460,Z7784,(R u15 Z622 15)⟩,⟨Z1506,(R Z5263 u32 32),Z1506,Z1506⟩,⟨(R u113 Z2569 113),(R Z6370 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3261 127),(R Z7093 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4767,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u36 Z1830 36),(R (R Z5539 u32 32) u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6582,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3510,(R Z7319 u88 88),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7423,(R u65 Z21 65)⟩,⟨Z940,(R Z4814 u90 90),Z940,Z940⟩,⟨(R u102 Z1899 102),(R Z5635 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2837 127),Z6663,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3745,(R Z7581 u104 104),(R u65 Z227 65)⟩,⟨Z1130,(R Z4964 u76 76),Z1130,Z1130⟩,⟨Z2144,(R Z5899 u88 88),Z2144,Z2144⟩,⟨(R u127 Z3045 127),Z6806,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4028,Z7702,(R u65 Z450 65)⟩,⟨Z1371,(R Z5127 u32 32),Z1371,Z1371⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6143 u104 104),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3196,Z6897,Z3196,Z3196⟩⟩,⟨⟨Z691,Z4632,Z7839,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5431,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6430,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,Z7127,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R Z7502 u88 88),(R u65 Z63 65)⟩,⟨Z975,Z4846,Z975,Z975⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5725 u32 32) u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2880,(R Z6717 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u86 Z285 86),Z3814,Z7626,(R u86 Z285 86)⟩,⟨Z1189,(R Z4999 u76 76),Z1189,Z1189⟩,⟨Z2205,Z5985,Z2205,Z2205⟩,⟨Z3093,Z6826,Z3093,Z3093⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4116 u76 76),Z7738,(R (R Z507 u76 76) u106 106)⟩,⟨Z1410,Z5184,Z1410,Z1410⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6267 u104 104),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3219,(R Z6975 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z722,Z4704,Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5462 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2686,Z6494,Z2686,Z2686⟩,⟨Z3397,Z7151,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R Z7526 u88 88),(R u65 Z117 65)⟩,⟨Z1005,(R Z4884 u106 106),Z1005,Z1005⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5746 u32 32),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u113 Z2943 113),Z6744,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3858,Z7648,(R u79 Z343 79)⟩,⟨Z1277,(R Z5048 u76 76),Z1277,Z1277⟩,⟨(R u36 Z2244 36),Z6022,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3114,Z6843,Z3114,Z3114⟩⟩,⟨⟨Z580,(R Z4372 u90 90),Z7761,Z580⟩,⟨Z1470,(R Z5232 u90 90),Z1470,Z1470⟩,⟨(R u113 Z2534 113),Z6330,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3241 63),(R Z7054 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4749 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,(R (R Z5514 u90 90) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z6547,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3456,Z7168,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3713,(R Z7553 u88 88),(R Z188 u76 76)⟩,⟨(R u86 Z1057 86),(R (R Z4914 u76 76) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2121,(R Z5838 u106 106),Z2121,Z2121⟩,⟨Z2989,Z6782,Z2989,Z2989⟩⟩,⟨⟨(R Z401 u104 104),Z3881,Z7679,(R Z401 u104 104)⟩,⟨Z1307,Z5094,Z1307,Z1307⟩,⟨Z2319,Z6070,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R Z6868 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4484,Z7790,(R u79 Z646 79)⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z5295 u106 106),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u113 Z2573 113),(R Z6378 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3266 63),Z7097,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4772,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1834 36),(R Z5564 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2787 102),Z6594,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3521,(R Z7336 u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,Z7441,(R u65 Z27 65)⟩,⟨Z949,(R Z4823 u90 90),Z949,Z949⟩,⟨Z1923,Z5651,Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6678,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3763,Z7588,(R u65 Z238 65)⟩,⟨Z1142,(R (R (R Z4968 u32 32) u76 76) u90 90),Z1142,Z1142⟩,⟨Z2148,Z5931,Z2148,Z2148⟩,⟨(R u127 Z3056 127),(R Z6811 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z462,Z4048,(R Z7717 u104 104),Z462⟩,⟨Z1390,(R Z5140 u32 32),Z1390,Z1390⟩,⟨(R u102 Z2382 102),Z6158,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3200,Z6929,Z3200,Z3200⟩⟩,⟨⟨Z695,(R Z4656 u106 106),Z7847,Z695⟩,⟨Z1645,Z5441,Z1645,Z1645⟩,⟨Z2647,Z6445,Z2647,Z2647⟩,⟨Z3328,Z7131,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3635,(R Z7511 u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨Z979,(R (R Z4852 u32 32) u106 106),Z979,Z979⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5730 u32 32),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2906 u104 104),Z6727,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3826,Z7633,(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R Z5009 u32 32) u76 76),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2214,Z5994,Z2214,Z2214⟩,⟨Z3097,Z6830,Z3097,Z3097⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4144,Z7744,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1427,Z5192,Z1427,Z1427⟩,⟨(R u49 Z2510 49),Z6286,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3223,Z6989,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z730 15),Z4732,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5488 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2695,(R Z6507 u104 104),Z2695,Z2695⟩,⟨Z3418,(R Z7155 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R Z7530 u88 88),(R u65 Z128 65)⟩,⟨(R u82 Z1012 82),Z4889,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u36 Z2037 36),(R Z5817 u106 106),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2953 113),(R Z6765 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z356,Z3863,(R Z7653 u104 104),Z356⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5056 u76 76),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2252,Z6030,Z2252,Z2252⟩,⟨Z3118,Z6847,Z3118,Z3118⟩⟩,⟨⟨Z587,(R (R Z4396 u90 90) u106 106),Z7766,Z587⟩,⟨Z1480,(R Z5240 u106 106),Z1480,Z1480⟩,⟨Z2541,Z6346,Z2541,Z2541⟩,⟨(R u127 Z3249 127),(R Z7084 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4754 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1822 36),(R Z5520 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2743 113),Z6559,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3463,Z7304,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3721,(R Z7558 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z4920 u76 76),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R Z2130 u106 106),(R Z5845 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3012 u106 106),Z6790,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3885,Z7686,(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1314 u18 18),(R Z5102 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2342 u111 111),Z6090,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3163 127),Z6875,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4512,Z7795,(R u79 Z657 79)⟩,⟨(R u86 Z1534 86),Z5304,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6389 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7106,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z4782,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u36 Z1838 36),(R Z5572 u90 90),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u102 Z2793 102),Z6618,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3540,Z7359,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,Z7396,(R u1 Z4 1)⟩,⟨Z925,(R Z4802 u32 32),Z925,Z925⟩,⟨Z1885,(R Z5587 u32 32),Z1885,Z1885⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6642 u104 104),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3733,(R Z7565 u88 88),(R u1 Z200 1)⟩,⟨(R u86 Z1112 86),(R Z4934 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2137,Z5855,Z2137,Z2137⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6797 u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3993 u90 90),Z7692,(R u65 Z434 65)⟩,⟨Z1355,(R Z5113 u90 90),Z1355,Z1355⟩,⟨Z2348,Z6110,Z2348,Z2348⟩,⟨Z3177,Z6881,Z3177,Z3177⟩⟩,⟨⟨Z676,(R Z4544 u32 32),(R Z7822 u104 104),Z676⟩,⟨(R u86 Z1546 86),(R Z5418 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2610 49),(R Z6398 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7114,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z7458,(R u1 Z36 1)⟩,⟨Z961,(R Z4831 u106 106),Z961,Z961⟩,⟨(R u102 Z1959 102),(R Z5662 u32 32),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2859,Z6702,Z2859,Z2859⟩⟩,⟨⟨Z258,Z3793,Z7600,Z258⟩,⟨Z1168,(R (R Z4978 u76 76) u90 90),Z1168,Z1168⟩,⟨Z2153,Z5958,Z2153,Z2153⟩,⟨Z3071,Z6819,Z3071,Z3071⟩⟩,⟨⟨Z475,(R (R Z4080 u32 32) u76 76),Z7729,Z475⟩,⟨Z1397,(R Z5146 u32 32),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6238 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3210,(R Z6958 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z708,(R Z4672 u106 106),Z708,Z708⟩,⟨(R Z1657 u88 88),Z5452,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u36 Z2666 36),Z6458,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3375,(R Z7138 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3652,(R Z7518 u88 88),Z88⟩,⟨Z990,(R Z4858 u32 32),Z990,Z990⟩,⟨Z2002,(R (R Z5737 u32 32) u106 106),Z2002,Z2002⟩,⟨(R (R Z2911 u88 88) u104 104),Z6736,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3832,Z7640,(R u15 Z320 15)⟩,⟨Z1238,(R (R Z5036 u76 76) u106 106),Z1238,Z1238⟩,⟨Z2231,(R Z6003 u104 104),Z2231,Z2231⟩,⟨Z3106,Z6835,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z531 15),Z4180,(R Z7753 u104 104),(R u15 Z531 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5215 u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2525 113),Z6306,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3228,(R Z7016 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z735 15),(R Z4738 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,Z5498,Z1791,Z1791⟩,⟨(R u49 Z2701 49),Z6530,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3436,Z7160,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z158,Z3697,(R (R Z7546 u88 88) u104 104),Z158⟩,⟨(R Z1044 u22 22),Z4902,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2084,Z5826,Z2084,Z2084⟩,⟨Z2965,Z6773,Z2965,Z2965⟩⟩,⟨⟨Z372,Z3874,(R Z7667 u104 104),Z372⟩,⟨Z1292,(R Z5066 u106 106),Z1292,Z1292⟩,⟨(R Z2265 u48 48),Z6050,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3123,Z6853,Z3123,Z3123⟩⟩,⟨⟨Z618,Z4440,(R Z7780 u104 104),Z618⟩,⟨Z1497,(R Z5260 u32 32),Z1497,Z1497⟩,⟨(R u49 Z2547 49),(R Z6363 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),(R Z7090 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4763,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1827 36),(R (R (R Z5535 u32 32) u90 90) u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2774 u38 38),(R Z6574 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3501,(R Z7314 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3560,(R Z7410 u88 88),(R u1 Z18 1)⟩,⟨Z936,Z4811,Z936,Z936⟩,⟨(R Z1894 u38 38),(R Z5605 u32 32),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6651 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3741,(R Z7571 u104 104),(R u65 Z221 65)⟩,⟨(R u86 Z1122 86),(R Z4954 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2141,Z5868,Z2141,Z2141⟩,⟨(R u63 Z3036 63),(R Z6803 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4008 u32 32),Z7696,(R u65 Z446 65)⟩,⟨Z1364,Z5124,Z1364,Z1364⟩,⟨Z2367,Z6126,Z2367,Z2367⟩,⟨Z3191,Z6889,Z3191,Z3191⟩⟩,⟨⟨Z688,(R Z4552 u32 32),(R Z7831 u104 104),Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5428 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z6410,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3318,(R Z7121 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R Z7498 u88 88),(R u1 Z42 1)⟩,⟨(R Z967 u81 81),(R Z4838 u32 32),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1969 102),Z5705,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2872,Z6710,Z2872,Z2872⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3810,(R Z7615 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R Z4988 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2157,(R Z5974 u88 88),Z2157,Z2157⟩,⟨Z3089,Z6823,Z3089,Z3089⟩⟩,⟨⟨Z483,(R (R Z4096 u76 76) u106 106),Z7735,Z483⟩,⟨Z1404,(R Z5176 u106 106),Z1404,Z1404⟩,⟨(R u112 Z2493 112),Z6254,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3215,Z6971,Z3215,Z3215⟩⟩,⟨⟨Z718,Z4697,Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5458 u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2680,Z6482,Z2680,Z2680⟩,⟨Z3393,Z7142,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,(R Z7522 u88 88),(R u1 Z104 1)⟩,⟨(R u82 Z999 82),Z4881,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2022,(R Z5742 u32 32),Z2022,Z2022⟩,⟨(R u49 Z2927 49),(R Z6741 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3849,(R Z7645 u104 104),(R u79 Z335 79)⟩,⟨Z1260,(R (R Z5041 u76 76) u106 106),Z1260,Z1260⟩,⟨(R Z2240 u111 111),Z6015,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3111,Z6839,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z556 79),(R Z4328 u32 32),Z7758,(R u79 Z556 79)⟩,⟨Z1452,(R Z5223 u90 90),Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z6318,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3235 63),(R Z7021 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4744 u76 76) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),Z5508,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),Z6539,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3452,Z7165,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z162,Z3704,(R (R Z7550 u88 88) u104 104),Z162⟩,⟨(R u86 Z1051 86),(R Z4908 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2107,Z5835,Z2107,Z2107⟩,⟨Z2981,Z6778,Z2981,Z2981⟩⟩,⟨⟨Z380,Z3878,(R Z7672 u104 104),Z380⟩,⟨Z1300,Z5089,Z1300,Z1300⟩,⟨Z2300,Z6063,Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6864 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4464,Z7786,(R u15 Z631 15)⟩,⟨Z1507,(R Z5265 u32 32),Z1507,Z1507⟩,⟨(R u113 Z2570 113),(R Z6371 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7094 u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4769,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1831 36),(R (R Z5540 u32 32) u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6583,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3512,Z7331,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z7424,(R u65 Z23 65)⟩,⟨Z941,(R (R Z4815 u32 32) u90 90),Z941,Z941⟩,⟨(R u102 Z1900 102),(R Z5636 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2840 127),Z6667,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3746,Z7583,(R u65 Z232 65)⟩,⟨Z1133,(R Z4965 u76 76),Z1133,Z1133⟩,⟨Z2145,Z5903,Z2145,Z2145⟩,⟨(R u127 Z3049 127),Z6807,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4032,Z7709,(R u65 Z452 65)⟩,⟨Z1375,Z5135,Z1375,Z1375⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6147,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3197,Z6898,Z3197,Z3197⟩⟩,⟨⟨Z692,Z4644,Z7841,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5432 u32 32),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6438,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3325,Z7128,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3620,(R Z7503 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨Z976,Z4847,Z976,Z976⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5726 u32 32),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2884,Z6719,Z2884,Z2884⟩⟩,⟨⟨(R u86 Z287 86),Z3816,Z7629,(R u86 Z287 86)⟩,⟨Z1192,(R (R Z5004 u32 32) u76 76),Z1192,Z1192⟩,⟨Z2209,Z5986,Z2209,Z2209⟩,⟨Z3094,Z6827,Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4120 u76 76),Z7739,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1414,Z5185,Z1414,Z1414⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6274,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3220,Z6978,Z3220,Z3220⟩⟩,⟨⟨Z723,Z4708,Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5463 u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2688,Z6495,Z2688,Z2688⟩,⟨Z3399,(R Z7152 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R Z7527 u88 88),(R u65 Z118 65)⟩,⟨Z1006,(R Z4886 u106 106),Z1006,Z1006⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5750 u32 32),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u113 Z2946 113),Z6745,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3859,Z7649,(R u79 Z344 79)⟩,⟨Z1280,(R Z5049 u76 76),Z1280,Z1280⟩,⟨Z2246,Z6023,Z2246,Z2246⟩,⟨Z3115,Z6844,Z3115,Z3115⟩⟩,⟨⟨Z581,(R Z4376 u90 90),Z7762,Z581⟩,⟨Z1471,(R Z5233 u90 90),Z1471,Z1471⟩,⟨(R u113 Z2535 113),Z6338,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3242 63),Z7065,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4750 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1819 36),(R Z5516 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2733 113),Z6551,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3458,Z7169,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3716,(R Z7554 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1058 86),(R Z4916 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2122,(R Z5840 u106 106),Z2122,Z2122⟩,⟨Z2990,Z6783,Z2990,Z2990⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3882,Z7683,(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1309 u18 18),(R Z5095 u106 106),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2326,(R Z6074 u104 104),Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z6870,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4488 u106 106),Z7791,(R u79 Z647 79)⟩,⟨(R u86 Z1528 86),(R Z5296 u106 106),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6382 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3269 63),Z7101,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4773 u32 32),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1835 36),(R (R Z5567 u90 90) u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u86 Z2788 86),Z6599,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3524,Z7340,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z7444,(R u65 Z28 65)⟩,⟨Z950,(R Z4824 u90 90),Z950,Z950⟩,⟨(R u102 Z1955 102),Z5652,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2849 127),Z6679,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R Z7590 u104 104),(R u65 Z239 65)⟩,⟨Z1153,(R (R (R Z4972 u76 76) u90 90) u106 106),Z1153,Z1153⟩,⟨Z2149,Z5935,Z2149,Z2149⟩,⟨(R u127 Z3057 127),Z6813,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z465,(R Z4052 u76 76),Z7720,Z465⟩,⟨Z1392,(R (R Z5141 u32 32) u106 106),Z1392,Z1392⟩,⟨(R u102 Z2383 102),Z6159,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3201,(R Z6947 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z697,(R Z4664 u106 106),Z7850,Z697⟩,⟨(R Z1653 u88 88),Z5442,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u36 Z2655 36),Z6447,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3353,Z7132,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R Z7512 u88 88),(R u65 Z68 65)⟩,⟨Z980,(R Z4853 u32 32),Z980,Z980⟩,⟨Z1977,(R Z5731 u32 32),Z1977,Z1977⟩,⟨(R Z2907 u88 88),Z6728,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3828,Z7634,(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1205 u22 22),(R (R Z5010 u32 32) u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2217,Z5995,Z2217,Z2217⟩,⟨Z3099,Z6831,Z3099,Z3099⟩⟩,⟨⟨Z512,(R Z4148 u32 32),Z7747,Z512⟩,⟨Z1429,(R Z5208 u90 90),Z1429,Z1429⟩,⟨(R u49 Z2514 49),Z6290,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3224,(R Z6994 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z731 15),(R Z4733 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R Z5491 u106 106),Z1765,Z1765⟩,⟨(R Z2696 u100 100),Z6514,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3420,(R Z7156 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,(R (R Z7532 u88 88) u104 104),(R u65 Z129 65)⟩,⟨Z1016,Z4895,Z1016,Z1016⟩,⟨Z2040,(R Z5818 u106 106),Z2040,Z2040⟩,⟨(R u113 Z2955 113),Z6767,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z359,Z3864,Z7655,Z359⟩,⟨(R (R Z1286 u81 81) u90 90),Z5058,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u36 Z2256 36),Z6031,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3119,(R Z6849 u104 104),Z3119,Z3119⟩⟩,⟨⟨Z588,(R Z4412 u90 90),Z7767,Z588⟩,⟨Z1492,Z5244,Z1492,Z1492⟩,⟨(R u49 Z2542 49),(R Z6350 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),(R Z7085 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4755,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1823 36),(R (R Z5521 u32 32) u90 90),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2744 113),Z6562,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3465,(R Z7308 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3722,(R Z7560 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z4922 u76 76),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R Z2131 u106 106),(R Z5846 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3013 u90 90),(R Z6793 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z406,Z3886,Z7687,Z406⟩,⟨Z1341,(R Z5103 u90 90),Z1341,Z1341⟩,⟨(R Z2343 u111 111),Z6091,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3164 127),Z6876,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4524 u32 32),(R Z7802 u104 104),(R u79 Z658 79)⟩,⟨(R u86 Z1535 86),Z5305,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2594,(R Z6390 u88 88),Z2594,Z2594⟩,⟨(R u127 Z3294 127),Z7107,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4783,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 Z1840 36),(R Z5579 u90 90),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u86 Z2794 86),Z6619,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3542,(R Z7380 u104 104),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3551,(R Z7400 u88 88),(R u1 Z6 1)⟩,⟨Z926,(R Z4806 u106 106),Z926,Z926⟩,⟨Z1886,(R Z5600 u32 32),Z1886,Z1886⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6643 u104 104),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3735,(R Z7566 u88 88),(R u1 Z201 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z4935 u76 76),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2138,Z5856,Z2138,Z2138⟩,⟨Z3018,(R (R Z6799 u88 88) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),(R Z3996 u90 90),Z7693,(R u65 Z437 65)⟩,⟨Z1356,(R Z5114 u90 90),Z1356,Z1356⟩,⟨Z2354,(R Z6114 u88 88),Z2354,Z2354⟩,⟨Z3182,Z6882,Z3182,Z3182⟩⟩,⟨⟨Z679,(R Z4548 u32 32),(R Z7824 u104 104),Z679⟩,⟨(R Z1549 u90 90),(R Z5419 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2621 113),(R Z6399 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3299 127),Z7115,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R Z7489 u88 88),(R u1 Z37 1)⟩,⟨(R Z964 u81 81),Z4835,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1960 102),(R Z5690 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2863,Z6703,Z2863,Z2863⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3794,Z7602,(R (R Z270 u22 22) u38 38)⟩,⟨Z1171,(R (R Z4980 u32 32) u76 76),Z1171,Z1171⟩,⟨Z2154,Z5959,Z2154,Z2154⟩,⟨Z3085,Z6820,Z3085,Z3085⟩⟩,⟨⟨Z476,(R Z4092 u76 76),Z7730,Z476⟩,⟨Z1398,(R Z5147 u32 32),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6242,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3212,Z6961,Z3212,Z3212⟩⟩,⟨⟨Z710,Z4676,Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5453,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2667 36),Z6459,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3378,Z7139,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R Z7519 u88 88),(R u1 Z91 1)⟩,⟨(R Z992 u18 18),(R Z4876 u106 106),(R Z992 u18 18),(R Z992 u18 18)⟩,⟨Z2015,(R Z5738 u32 32),Z2015,Z2015⟩,⟨Z2912,Z6737,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z3842,Z7641,(R u79 Z328 79)⟩,⟨Z1241,(R (R Z5037 u76 76) u106 106),Z1241,Z1241⟩,⟨(R Z2236 u111 111),Z6007,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3107,Z6836,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z550 79),Z4184,Z7754,(R u79 Z550 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5220,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2526 113),Z6310,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3229,(R Z7017 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z737 15),(R Z4739 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1808,Z5502,Z1808,Z1808⟩,⟨(R u49 Z2705 49),Z6534,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3437,Z7162,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3699,(R (R Z7547 u88 88) u104 104),(R u36 Z159 36)⟩,⟨(R Z1045 u22 22),Z4903,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2096,Z5827,Z2096,Z2096⟩,⟨Z2972,Z6774,Z2972,Z2972⟩⟩,⟨⟨Z375,Z3875,(R Z7668 u104 104),Z375⟩,⟨Z1294,Z5070,Z1294,Z1294⟩,⟨(R u112 Z2274 112),Z6054,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3124,Z6854,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z619 15),(R Z4444 u106 106),(R Z7781 u104 104),(R u15 Z619 15)⟩,⟨Z1499,(R (R Z5261 u32 32) u106 106),Z1499,Z1499⟩,⟨(R u49 Z2549 49),(R Z6366 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3257 127),(R Z7091 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4765,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1828 36),(R (R Z5536 u32 32) u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6575 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3503,(R Z7315 u88 88),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,Z7411,(R u65 Z19 65)⟩,⟨Z937,Z4812,Z937,Z937⟩,⟨(R Z1896 u38 38),(R Z5606 u32 32),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),Z6654,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3742,Z7577,(R u65 Z225 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z4955 u32 32) u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2142,Z5872,Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R Z6804 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4020,(R Z7698 u104 104),(R u65 Z447 65)⟩,⟨Z1366,Z5125,Z1366,Z1366⟩,⟨(R (R Z2369 u38 38) u48 48),Z6130,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3194,Z6891,Z3194,Z3194⟩⟩,⟨⟨Z689,(R Z4624 u106 106),Z7833,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5429 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6411,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,Z7123,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R Z7500 u88 88),(R u1 Z44 1)⟩,⟨(R Z969 u81 81),(R Z4842 u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1970 102),Z5706,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2875,Z6713,Z2875,Z2875⟩⟩,⟨⟨(R u86 Z281 86),Z3811,(R Z7617 u104 104),(R u86 Z281 86)⟩,⟨(R Z1180 u88 88),(R (R Z4991 u32 32) u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2159,Z5978,Z2159,Z2159⟩,⟨Z3091,Z6824,Z3091,Z3091⟩⟩,⟨⟨Z484,(R Z4100 u76 76),Z7736,Z484⟩,⟨Z1408,Z5178,Z1408,Z1408⟩,⟨(R u112 Z2496 112),Z6255,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3216,Z6972,Z3216,Z3216⟩⟩,⟨⟨Z719,Z4699,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5459 u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2682,Z6486,Z2682,Z2682⟩,⟨Z3394,Z7144,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R (R Z7524 u88 88) u104 104),(R u65 Z115 65)⟩,⟨(R u82 Z1000 82),Z4882,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5744 u32 32),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u49 Z2932 49),Z6742,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3854,Z7646,(R u79 Z340 79)⟩,⟨Z1273,(R Z5042 u76 76),Z1273,Z1273⟩,⟨(R Z2241 u111 111),Z6018,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3112,(R Z6841 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z557 79),(R Z4344 u106 106),Z7759,(R u79 Z557 79)⟩,⟨Z1465,(R (R Z5224 u32 32) u90 90),Z1465,Z1465⟩,⟨(R u113 Z2531 113),(R Z6322 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3237 63),Z7031,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4745 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),(R Z5509 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2727 113),(R Z6543 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3454,Z7166,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z173,Z3706,(R (R Z7551 u88 88) u104 104),Z173⟩,⟨(R u86 Z1052 86),(R Z4909 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2108,Z5836,Z2108,Z2108⟩,⟨Z2984,(R Z6779 u88 88),Z2984,Z2984⟩⟩,⟨⟨Z390,Z3879,Z7674,Z390⟩,⟨Z1301,Z5090,Z1301,Z1301⟩,⟨Z2312,Z6066,Z2312,Z2312⟩,⟨(R u63 Z3140 63),(R Z6866 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4468,Z7788,(R u15 Z634 15)⟩,⟨Z1510,(R Z5266 u32 32),Z1510,Z1510⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6374 u88 88) u104 104),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3264,Z7095,Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4770 u90 90),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u36 Z1832 36),(R (R Z5541 u32 32) u90 90),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2781,Z6590,Z2781,Z2781⟩,⟨Z3517,Z7332,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,(R Z7427 u104 104),(R u65 Z24 65)⟩,⟨Z943,(R Z4818 u90 90),Z943,Z943⟩,⟨(R u102 Z1901 102),Z5644,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2841 127),Z6674,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3749,Z7585,(R u65 Z233 65)⟩,⟨Z1135,(R (R Z4966 u76 76) u90 90),Z1135,Z1135⟩,⟨Z2146,Z5907,Z2146,Z2146⟩,⟨(R u127 Z3050 127),Z6808,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,Z4040,(R Z7715 u104 104),Z455⟩,⟨Z1388,Z5136,Z1388,Z1388⟩,⟨(R u112 Z2377 112),Z6150,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3198,(R Z6918 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z693,Z4648,Z7845,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5436 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6439,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3326,Z7129,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R (R Z7505 u88 88) u104 104),(R u65 Z65 65)⟩,⟨Z977,Z4848,Z977,Z977⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5727 u32 32),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2886,Z6720,Z2886,Z2886⟩⟩,⟨⟨(R u102 Z288 102),Z3817,Z7631,(R u102 Z288 102)⟩,⟨Z1201,(R (R (R Z5005 u32 32) u76 76) u106 106),Z1201,Z1201⟩,⟨Z2211,Z5990,Z2211,Z2211⟩,⟨Z3095,Z6828,Z3095,Z3095⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4136 u90 90),Z7740,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1418,Z5190,Z1418,Z1418⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6278,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3221,Z6979,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z727 15),Z4724,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1712,(R Z5481 u106 106),Z1712,Z1712⟩,⟨Z2691,Z6498,Z2691,Z2691⟩,⟨Z3412,(R Z7153 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R Z7528 u88 88),(R u65 Z126 65)⟩,⟨(R u82 Z1010 82),(R Z4887 u106 106),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2029 u111 111),(R Z5751 u32 32),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2947 113),Z6747,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3860,Z7650,(R u79 Z346 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5054 u76 76),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u36 Z2250 36),Z6026,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3116,Z6845,Z3116,Z3116⟩⟩,⟨⟨Z585,(R (R Z4380 u32 32) u90 90),Z7763,Z585⟩,⟨Z1473,(R Z5234 u90 90),Z1473,Z1473⟩,⟨(R u113 Z2537 113),Z6339,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3247 63),(R Z7082 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4751,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1820 36),(R Z5518 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2738 113),Z6555,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3460,Z7170,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3718,(R Z7556 u88 88),(R Z190 u100 100)⟩,⟨Z1063,(R Z4918 u76 76),Z1063,Z1063⟩,⟨Z2125,(R Z5841 u106 106),Z2125,Z2125⟩,⟨Z2992,Z6784,Z2992,Z2992⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3883,Z7684,(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1310 u18 18),Z5099,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2327,(R Z6075 u104 104),Z2327,Z2327⟩,⟨(R u127 Z3154 127),Z6871,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4496,Z7793,(R u79 Z648 79)⟩,⟨Z1529,(R Z5297 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2575 113),(R Z6386 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),Z7102,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4777 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1836 36),(R (R Z5569 u90 90) u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6603 u104 104),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3525,Z7350,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3578,(R Z7446 u104 104),(R u65 Z32 65)⟩,⟨Z951,(R Z4825 u90 90),Z951,Z951⟩,⟨(R u102 Z1956 102),(R (R Z5656 u32 32) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2850 127),Z6682,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3771,Z7592,Z244⟩,⟨Z1154,(R (R Z4974 u76 76) u90 90),Z1154,Z1154⟩,⟨Z2150,Z5943,Z2150,Z2150⟩,⟨(R u127 Z3061 127),Z6815,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z471,(R (R Z4068 u76 76) u90 90),Z7724,Z471⟩,⟨Z1393,(R Z5142 u32 32),Z1393,Z1393⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6162,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3203,(R Z6948 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z702,(R Z4665 u106 106),Z702,Z702⟩,⟨(R Z1654 u88 88),(R Z5443 u32 32),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u36 Z2661 36),Z6450,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3357,Z7133,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3639,(R Z7514 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨Z987,(R Z4854 u32 32),Z987,Z987⟩,⟨Z1978,(R (R Z5733 u32 32) u106 106),Z1978,Z1978⟩,⟨(R (R Z2908 u88 88) u104 104),Z6732,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z300,Z3829,(R Z7636 u104 104),Z300⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5011 u32 32) u76 76),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2219,Z5998,Z2219,Z2219⟩,⟨Z3100,(R Z6832 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z518 15),Z4160,(R Z7749 u104 104),(R u15 Z518 15)⟩,⟨Z1438,Z5209,Z1438,Z1438⟩,⟨(R u49 Z2515 49),(R Z6294 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3225,Z6995,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z732 15),(R Z4734 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1770 36),(R Z5492 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2697 u100 100),Z6521,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3432,(R Z7157 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,(R Z7534 u88 88),(R u65 Z130 65)⟩,⟨(R Z1021 u88 88),Z4896,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u36 Z2049 36),(R Z5820 u106 106),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2956 113),Z6768,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z365,Z3866,Z7657,Z365⟩,⟨(R Z1287 u81 81),(R Z5059 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u36 Z2257 36),Z6038,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3120,Z6850,Z3120,Z3120⟩⟩,⟨⟨Z589,(R Z4420 u90 90),Z7770,Z589⟩,⟨Z1494,(R Z5247 u32 32),Z1494,Z1494⟩,⟨(R u49 Z2543 49),(R Z6354 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),(R Z7086 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4756,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u36 Z1824 36),(R Z5530 u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2745 113),Z6563,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3467,(R Z7309 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z194,Z3724,(R Z7562 u88 88),Z194⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z4923 u76 76) u90 90),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R Z2133 u106 106),(R Z5850 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6794 u88 88),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3976 u76 76),Z7688,(R u1 Z414 1)⟩,⟨Z1343,(R (R Z5104 u32 32) u90 90),Z1343,Z1343⟩,⟨(R Z2344 u111 111),Z6094,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3165 127),Z6877,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4528 u32 32) u106 106),Z7804,(R u79 Z660 79)⟩,⟨(R u86 Z1540 86),Z5310,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2598 49),(R Z6391 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3295 127),Z7108,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z917,(R Z4799 u90 90),Z917,Z917⟩,⟨(R u36 Z1842 36),(R Z5580 u90 90),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6631 u104 104),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3545,Z7385,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3553,(R (R Z7404 u88 88) u104 104),(R u1 Z8 1)⟩,⟨Z934,Z4807,Z934,Z934⟩,⟨(R Z1892 u38 38),(R (R Z5601 u32 32) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,(R Z6646 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z206 1),Z3738,Z7567,(R u1 Z206 1)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z4952 u76 76) u90 90),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2139,Z5866,Z2139,Z2139⟩,⟨(R u63 Z3024 63),(R Z6800 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4000,Z7694,(R u65 Z440 65)⟩,⟨Z1362,(R Z5116 u32 32),Z1362,Z1362⟩,⟨Z2355,Z6118,Z2355,Z2355⟩,⟨Z3185,Z6885,Z3185,Z3185⟩⟩,⟨⟨Z682,(R Z4549 u32 32),(R Z7826 u104 104),Z682⟩,⟨Z1553,(R (R Z5420 u32 32) u90 90),Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z6402,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7117,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R Z7490 u88 88),(R u1 Z39 1)⟩,⟨(R Z965 u81 81),Z4836,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1967 102),(R Z5691 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2866,Z6706,Z2866,Z2866⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3799,Z7604,(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),(R (R Z4984 u76 76) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2155,Z5966,Z2155,Z2155⟩,⟨Z3086,Z6821,Z3086,Z3086⟩⟩,⟨⟨Z478,(R (R Z4093 u76 76) u106 106),Z7731,Z478⟩,⟨Z1402,Z5167,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6246,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3213,(R Z6964 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z715,Z4684,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5456 u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,(R Z6467 u104 104),Z2669,Z2669⟩,⟨Z3380,Z7140,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R Z7520 u88 88),(R u1 Z92 1)⟩,⟨(R Z996 u18 18),Z4878,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2016,(R Z5740 u32 32),Z2016,Z2016⟩,⟨(R u49 Z2920 49),Z6738,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,Z7642,(R u79 Z331 79)⟩,⟨Z1256,(R (R Z5039 u76 76) u106 106),Z1256,Z1256⟩,⟨(R Z2237 u111 111),Z6010,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3108,Z6837,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z551 79),Z4188,Z7755,(R u79 Z551 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5221,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2527 113),Z6311,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3232 63),(R Z7018 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4740 u32 32) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1809,Z5506,Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z6535,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3439,Z7163,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3701,(R (R Z7548 u88 88) u104 104),(R u36 Z160 36)⟩,⟨(R Z1046 u22 22),(R Z4904 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2104,Z5830,Z2104,Z2104⟩,⟨Z2977,Z6776,Z2977,Z2977⟩⟩,⟨⟨Z377,Z3876,(R Z7670 u104 104),Z377⟩,⟨Z1295,Z5071,Z1295,Z1295⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6058,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u63 Z3125 63),Z6855,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4448,Z7783,(R u15 Z621 15)⟩,⟨Z1500,(R Z5262 u32 32),Z1500,Z1500⟩,⟨(R u113 Z2568 113),(R Z6367 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3259 127),(R Z7092 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4766,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1829 36),(R (R Z5537 u32 32) u90 90),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6579,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3506,(R Z7317 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7422,(R u65 Z20 65)⟩,⟨Z938,(R Z4813 u90 90),Z938,Z938⟩,⟨Z1897,(R Z5607 u32 32),Z1897,Z1897⟩,⟨(R u127 Z2834 127),Z6655,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3743,Z7578,(R u65 Z226 65)⟩,⟨Z1129,(R (R Z4959 u76 76) u106 106),Z1129,Z1129⟩,⟨Z2143,Z5883,Z2143,Z2143⟩,⟨Z3042,(R Z6805 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z449 65),(R Z4024 u106 106),Z7700,(R u65 Z449 65)⟩,⟨Z1369,Z5126,Z1369,Z1369⟩,⟨(R (R Z2370 u38 38) u48 48),Z6131,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3195,(R Z6894 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z690,Z4628,Z7836,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5430 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6423 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3321,Z7125,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3602,(R Z7501 u88 88),(R u65 Z62 65)⟩,⟨Z970,Z4843,Z970,Z970⟩,⟨(R (R u102 Z1971 102) u104 104),Z5707,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2878,Z6715,Z2878,Z2878⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3813,Z7622,(R u102 (R u86 Z283 86) 102)⟩,⟨Z1188,(R (R Z4995 u76 76) u106 106),Z1188,Z1188⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨Z3092,Z6825,Z3092,Z3092⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4112 u76 76),Z7737,(R (R Z506 u76 76) u90 90)⟩,⟨Z1409,Z5180,Z1409,Z1409⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6262,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3218,Z6973,Z3218,Z3218⟩⟩,⟨⟨Z721,Z4700,Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5461 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2684,Z6490,Z2684,Z2684⟩,⟨Z3395,Z7146,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R Z7525 u88 88),(R u65 Z116 65)⟩,⟨Z1004,(R Z4883 u106 106),Z1004,Z1004⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5745 u32 32),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u113 Z2940 113),Z6743,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3855,Z7647,(R u79 Z341 79)⟩,⟨Z1274,(R Z5045 u76 76),Z1274,Z1274⟩,⟨Z2242,Z6019,Z2242,Z2242⟩,⟨Z3113,Z6842,Z3113,Z3113⟩⟩,⟨⟨Z579,Z4368,Z7760,Z579⟩,⟨Z1469,(R (R Z5228 u90 90) u106 106),Z1469,Z1469⟩,⟨(R u113 Z2532 113),(R Z6323 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3239 63),Z7033,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4748 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),(R (R Z5510 u32 32) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2731 113),Z6546,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3455,Z7167,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z179,Z3708,(R Z7552 u88 88),Z179⟩,⟨(R u86 Z1053 86),(R (R Z4910 u32 32) u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2109,Z5837,Z2109,Z2109⟩,⟨Z2986,Z6781,Z2986,Z2986⟩⟩,⟨⟨(R Z400 u88 88),Z3880,Z7677,(R Z400 u88 88)⟩,⟨Z1304,(R Z5091 u32 32),Z1304,Z1304⟩,⟨Z2318,Z6067,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z6867 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4472 u32 32),Z7789,(R u79 Z645 79)⟩,⟨Z1519,(R Z5267 u32 32),Z1519,Z1519⟩,⟨(R u113 Z2572 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3265 63),Z7096,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4771,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u36 Z1833 36),(R Z5563 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u86 Z2783 86),Z6591,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3519,Z7333,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7431,(R u65 Z25 65)⟩,⟨Z948,(R (R Z4819 u90 90) u106 106),Z948,Z948⟩,⟨(R u102 Z1905 102),Z5650,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2846 127),Z6675,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3756,Z7587,(R u65 Z237 65)⟩,⟨Z1136,(R (R Z4967 u76 76) u90 90),Z1136,Z1136⟩,⟨Z2147,Z5915,Z2147,Z2147⟩,⟨(R u127 Z3051 127),Z6809,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,Z4044,(R Z7716 u104 104),Z459⟩,⟨Z1389,Z5137,Z1389,Z1389⟩,⟨(R u112 Z2378 112),Z6151,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3199,(R Z6925 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z694,(R Z4652 u106 106),Z7846,Z694⟩,⟨Z1644,Z5440,Z1644,Z1644⟩,⟨Z2645,Z6442,Z2645,Z2645⟩,⟨Z3327,(R Z7130 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R Z7509 u88 88),(R u65 Z66 65)⟩,⟨Z978,(R Z4851 u32 32),Z978,Z978⟩,⟨(R u102 Z1975 102),(R Z5729 u32 32),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2896,(R Z6724 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3823,Z7632,(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5006 u32 32) u76 76),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2212,Z5991,Z2212,Z2212⟩,⟨Z3096,Z6829,Z3096,Z3096⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4140,(R Z7741 u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨Z1425,Z5191,Z1425,Z1425⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6282,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3222,(R Z6985 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z728 15),Z4728,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1737 u38 38),Z5486,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2694 u100 100),Z6502,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3417,(R Z7154 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,(R Z7529 u88 88),(R u65 Z127 65)⟩,⟨(R u82 Z1011 82),(R Z4888 u106 106),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u36 Z2036 36),(R Z5752 u32 32),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2952 113),Z6764,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,Z3861,Z7651,Z353⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5055 u76 76),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u36 Z2251 36),Z6027,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3117,Z6846,Z3117,Z3117⟩⟩,⟨⟨Z586,(R Z4392 u90 90),Z7765,Z586⟩,⟨Z1478,(R Z5236 u32 32),Z1478,Z1478⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6342,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3248 127),(R Z7083 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4753,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1821 36),(R Z5519 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2739 113),Z6558,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3462,Z7171,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3719,(R Z7557 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1075 u81 81),(R Z4919 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2128,(R Z5844 u106 106),Z2128,Z2128⟩,⟨Z3002,(R Z6786 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3884,Z7685,(R (R Z404 u88 88) u104 104)⟩,⟨Z1311,Z5100,Z1311,Z1311⟩,⟨Z2328,Z6082,Z2328,Z2328⟩,⟨(R u127 Z3162 127),Z6873,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4504,Z7794,(R u79 Z656 79)⟩,⟨Z1530,Z5300,Z1530,Z1530⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6387 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3292 127),Z7104,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z4781,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u36 Z1837 36),(R (R Z5570 u90 90) u106 106),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u102 Z2791 102),Z6610,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3536,(R Z7355 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3579,Z7450,(R (R u65 Z34 65) u81 81)⟩,⟨Z952,Z4826,Z952,Z952⟩,⟨(R u102 Z1957 102),(R Z5660 u32 32),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2852 127),Z6686,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3773,Z7594,Z247⟩,⟨Z1155,(R (R Z4976 u76 76) u90 90),Z1155,Z1155⟩,⟨Z2151,Z5954,Z2151,Z2151⟩,⟨(R u127 Z3062 127),Z6817,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z472,(R Z4072 u76 76),Z7726,Z472⟩,⟨Z1394,(R Z5143 u32 32),Z1394,Z1394⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6166,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3208,(R (R Z6952 u88 88) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z703,(R Z4667 u106 106),Z703,Z703⟩,⟨Z1655,(R Z5447 u106 106),Z1655,Z1655⟩,⟨(R u36 Z2664 36),Z6454,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3372,Z7134,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R (R Z7515 u88 88) u104 104),(R u65 Z70 65)⟩,⟨Z988,(R Z4856 u32 32),Z988,Z988⟩,⟨Z1989,(R (R Z5735 u32 32) u106 106),Z1989,Z1989⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6734 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3830,Z7638,(R u15 Z308 15)⟩,⟨Z1235,(R (R Z5029 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2223,Z5999,Z2223,Z2223⟩,⟨Z3101,Z6833,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z519 15),(R Z4164 u106 106),(R Z7751 u104 104),(R u15 Z519 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5210,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2518 49),Z6298,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3226,Z6997,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z733 15),(R Z4736 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u36 Z1772 36),(R Z5493 u106 106),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2698 u100 100),Z6522,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3433,Z7158,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3690,(R Z7536 u88 88),Z139⟩,⟨Z1023,Z4897,Z1023,Z1023⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5821 u106 106),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u113 Z2958 113),Z6769,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z366,Z3868,Z7658,Z366⟩,⟨Z1289,(R Z5062 u32 32),Z1289,Z1289⟩,⟨Z2258,Z6042,Z2258,Z2258⟩,⟨Z3121,Z6851,Z3121,Z3121⟩⟩,⟨⟨Z590,Z4424,(R Z7777 u104 104),Z590⟩,⟨Z1495,(R Z5251 u106 106),Z1495,Z1495⟩,⟨(R u49 Z2544 49),(R Z6358 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4757 u32 32),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1825 36),(R Z5531 u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2753,Z6566,Z2753,Z2753⟩,⟨Z3498,(R Z7310 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3726,(R Z7563 u88 88),(R u1 Z195 1)⟩,⟨(R u86 Z1110 86),(R (R Z4926 u32 32) u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2134 u106 106),(R Z5851 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6795 u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z3980,(R Z7690 u104 104),(R u1 Z415 1)⟩,⟨Z1349,(R (R Z5108 u90 90) u106 106),Z1349,Z1349⟩,⟨(R Z2345 u111 111),Z6098,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3166 127),Z6878,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,(R Z4532 u32 32),Z7807,Z669⟩,⟨(R u86 Z1541 86),Z5311,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2607 49),(R Z6394 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7111 u104 104),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z922,Z4800,Z922,Z922⟩,⟨(R u36 Z1843 36),(R Z5584 u90 90),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u102 Z2796 102),(R Z6635 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3546,Z7389,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32940 ok32940)
