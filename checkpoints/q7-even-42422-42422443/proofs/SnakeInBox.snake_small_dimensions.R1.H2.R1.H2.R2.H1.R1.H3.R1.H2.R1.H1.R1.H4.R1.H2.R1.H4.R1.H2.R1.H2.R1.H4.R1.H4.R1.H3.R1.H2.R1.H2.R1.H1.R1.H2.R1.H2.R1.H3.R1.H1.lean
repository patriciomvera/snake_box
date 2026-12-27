import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s36893 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 12348489764) (lf 90117)) (node (lf 8486322024707295297670) (lf 774711497837576208) (lf 972886377337913414) (lf 8486322024707295297670)) (node (lf 12322920488879339945998) (lf 138555109113976) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2007157) (lf 1099008064269221996) (lf 2007157) (lf 2007157))) (node (node (lf 11275411590) (lf 105564055535632) (lf 134148203970596) (lf 11275411590)) (node (lf 11142328850567594819598) (lf 1116988373152940056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215052822) (lf 666607518017028104) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812360920) (lf 9002839845076273135624) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10182981046451145187332) (lf 1134999476013858856) (lf 127555697705016) (lf 10182981046451145187332)) (node (lf 136351858475176) (lf 9150449837458353291292) (lf 136351858475176) (lf 136351858475176)) (node (lf 843811) (lf 891794096455729172) (lf 843811) (lf 843811)) (node (lf 2056383) (lf 7305676342096147333132) (lf 2056383) (lf 2056383))) (node (node (lf 270351) (lf 107214866874426) (lf 8560172056890246201400) (lf 270351)) (node (lf 11806492703664705601568) (lf 864785693971841068) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136355080093864) (lf 882803389875388466) (lf 136355080093864) (lf 136355080093864)) (node (lf 3326247) (lf 8707610881700160389140) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3309933) (lf 97862709297188) (lf 1597575)) (node (lf 128105521160329) (lf 917520) (lf 1098993765584699474) (lf 128105521160329)) (node (lf 8043744303020015894674) (lf 9150449853951027707962) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513108) (lf 666607517815701512) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13624500363) (lf 1597464) (lf 7231970444888118886438) (lf 13624500363)) (node (lf 133602945163411) (lf 864793387331960856) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106603545) (lf 945830694914506760) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315707) (lf 891787499184635912) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 13087653934) (lf 127556503011396) (lf 14429642887)) (node (lf 138001260109979) (lf 8043555127638289121320) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 108864469516324) (lf 1990851) (lf 1990851)) (node (lf 2105537) (lf 801717705660317708) (lf 2105537) (lf 2105537))) (node (node (lf 1564823) (lf 117660831105102) (lf 1044936275599786040) (lf 1564823)) (node (lf 1663171) (lf 11677581358) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 1098983324787834936) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 6936804515414115024916) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 1044938474622779428) (lf 4630683653)) (node (lf 129204361732267) (lf 1135043453861691408) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672078421) (lf 963875880890449984) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 6789149491433807593480) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 774708756574732316) (lf 108863060230186) (lf 5301739535)) (node (lf 135802102669491) (lf 117655261069336) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 9396019212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 9003074032256896827400) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 14228414548) (lf 118761349382226) (lf 10537361547)) (node (lf 68723839311901) (lf 9297978760649094119464) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 12819185706) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 882782498953134092) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 117658683834454) (lf 8560235109484052758588) (lf 352291)) (node (lf 7047012421) (lf 116560447045686) (lf 7047012421) (lf 7047012421)) (node (lf 16980484269) (lf 1098986074036666436) (lf 16980484269) (lf 16980484269)) (node (lf 3293509) (lf 9002893894868871446548) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 945866977925742628) (lf 13355786375)) (node (lf 33538124849165) (lf 954855485616750616) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311307415701) (lf 138546787516494) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775554793) (lf 118756383326216) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10403094675) (lf 1134996726765027356) (lf 8707773023381373927466) (lf 10403094675)) (node (lf 66524816023607) (lf 116558702215196) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846287716380) (lf 76972190040076) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153060609204256956) (lf 909804095509135372) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 85835946946058649289785356) (lf 954870335600754742) (lf 8707709977384637136946) (lf 85835946946058649289785356)) (node (lf 9298023808194401632412) (lf 102266124582956) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16577781959) (lf 13154115652) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 1044912086343974924) (lf 3490077) (lf 3490077))) (node (node (lf 56628540137479) (lf 94560952975376) (lf 7969939303522319876164) (lf 56628540137479)) (node (lf 99740291233317385788735498) (lf 12885819456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 972892981051457618) (lf 1990771) (lf 1990771)) (node (lf 3457359) (lf 828753594659684388) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 155655) (lf 3293533) (lf 13556596772) (lf 155655)) (node (lf 57727112241189) (lf 11543085072) (lf 1062958370959097926) (lf 57727112241189)) (node (lf 63228026183699) (lf 7896071254737473241142) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936103172250681444) (lf 7231754255613330292744) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 2885787659) (lf 116561319460880) (lf 7231889380094826070054) (lf 2885787659)) (node (lf 131403384938639) (lf 639000) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 12818907144) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302006923448) (lf 8560136001704948105224) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 954848892909928580) (lf 819749701120606252) (lf 108864268189756) (lf 954848892909928580)) (node (lf 33539064487979) (lf 1134992876326469660) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 972858889748545556) (lf 1892581) (lf 1892581)) (node (lf 1153058960071049406) (lf 103363488743436) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 188431) (lf 1135014320964337722) (lf 891813887463702584) (lf 188431)) (node (lf 869299194305118368) (lf 1116987273641574444) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315742795) (lf 105015306584114) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 101165002326036) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3441009) (lf 891813885987192868) (lf 1335443)) (node (lf 1044936279962468488) (lf 1116992771199516688) (lf 1098997064119582808) (lf 1044936279962468488)) (node (lf 1744981) (lf 1135009369001164858) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 747672307484622856) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9887652990688889487364) (lf 107214866432024) (lf 882796792604295206) (lf 9887652990688889487364)) (node (lf 1089973376418857106) (lf 963875879145439256) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120901717) (lf 74773166784520) (lf 8120901717) (lf 8120901717)) (node (lf 9298289549712696230074) (lf 8560199052099731406856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 954870335063883822) (lf 115462009143366) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 102265856147496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 118760074313764) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 7231952416195958210572) (lf 3227907) (lf 3227907))) (node (node (lf 2214830105) (lf 136352529055822) (lf 7748515319844572790844) (lf 2214830105)) (node (lf 15369674949) (lf 7822239238048180518958) (lf 15369674949) (lf 15369674949)) (node (lf 13429788193594314408036) (lf 891820491177246788) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277117) (lf 828743701471100948) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 945863679390810148) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 837755296490422296) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327403610133) (lf 1135012667536048192) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150697582724241866934) (lf 8560036922513145774088) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 878301993364799516) (lf 11409260586) (lf 11745222791)) (node (lf 100617327796375) (lf 1135043453861691416) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 860290892316508172) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245805) (lf 7231790286609372577804) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111123) (lf 14631067738) (lf 134154512400466) (lf 14698111123)) (node (lf 106115557187741) (lf 954855485617061928) (lf 106115557187741) (lf 106115557187741)) (node (lf 1099008067021611204) (lf 909820589593149482) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3277077) (lf 7969885229540465754124) (lf 3277077) (lf 3277077))) (node (node (lf 1466531) (lf 1135024766928781398) (lf 9002983988851651575868) (lf 1466531)) (node (lf 7047012361) (lf 138550679928886) (lf 7047012361) (lf 7047012361)) (node (lf 7584211047) (lf 108858027245638) (lf 7584211047) (lf 7584211047)) (node (lf 3227975) (lf 8560181044298291658772) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355901063) (lf 13086425104) (lf 1062960569982205988) (lf 13355901063)) (node (lf 103915460059277) (lf 11543085080) (lf 103915460059277) (lf 103915460059277)) (node (lf 972894631594852500) (lf 981901274516242516) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905775456441) (lf 134149546344456) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161207443) (lf 11275624488) (lf 107764085456946) (lf 14161207443)) (node (lf 35737953443865) (lf 138548935098396) (lf 35737953443865) (lf 35737953443865)) (node (lf 778327) (lf 1098983321835044876) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 1044912086343516172) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186389) (lf 100066497790006) (lf 8560181060790966075442) (lf 103914386186389)) (node (lf 532543) (lf 117659287601196) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 13556768842) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 765693303332306964) (lf 3473695) (lf 3473695))) (node (node (lf 96218610196615) (lf 116553869885456) (lf 972885277826285636) (lf 96218610196615)) (node (lf 1663117) (lf 14362001486) (lf 1663117) (lf 1663117)) (node (lf 7718199347) (lf 1062964973599031378) (lf 7718199347) (lf 7718199347)) (node (lf 3195219) (lf 972868784883023908) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 15570108452) (lf 1106053)) (node (lf 31338833158153) (lf 11677319184) (lf 9003074066341757288518) (lf 31338833158153)) (node (lf 102158438020455122562727954) (lf 9298113876334496874550) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250566740) (lf 666607514057605128) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9597722763) (lf 10939662352) (lf 108862791794726) (lf 9597722763)) (node (lf 1071961176664227982) (lf 917528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108004270019068102) (lf 828737104602660872) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389615675) (lf 7969876220142187741192) (lf 8389615675) (lf 8389615675))) (node (node (lf 116558702747780) (lf 954857689941966892) (lf 127555966140476) (lf 116558702747780)) (node (lf 94905178124558541550600218) (lf 9298275991627431346204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 1062930883168428052) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 115458116829196) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 963877535526600768) (lf 909828285973217336) (lf 1319067)) (node (lf 1153027620231119008) (lf 9150539918246993887276) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846266603) (lf 882810542673657912) (lf 16846266603) (lf 16846266603)) (node (lf 3506479) (lf 111060607123476) (lf 3506479) (lf 3506479)))) (node (node (node (lf 872488965) (lf 3539313) (lf 101161244229668) (lf 872488965)) (node (lf 32438747504683) (lf 1135012667535654928) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972369429) (lf 981890277923471424) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 882780298319003656) (lf 8121147447) (lf 8121147447))) (node (node (lf 11610988683) (lf 116561319460888) (lf 972868785151868966) (lf 11610988683)) (node (lf 65424767508519) (lf 116553870327832) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384981) (lf 1098983321566609416) (lf 14564384981) (lf 14564384981)) (node (lf 68727732019293) (lf 972852292477452296) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 84628054144109948558278664) (lf 12483584058) (lf 129755660517446) (lf 84628054144109948558278664)) (node (lf 35738222026797) (lf 117659019165736) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 129749620613156) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 7969822179145682452492) (lf 3350935) (lf 3350935))) (node (node (lf 4362346521) (lf 963886881576763476) (lf 9002893916859104002108) (lf 4362346521)) (node (lf 1630279) (lf 864786791201767470) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590572) (lf 945863686705791044) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440961) (lf 7231970434992514236436) (lf 3440961) (lf 3440961)))) (node (node (node (lf 882786900221427845) (lf 3391869) (lf 1062957271447273508) (lf 882786900221427845)) (node (lf 8633913991695749628042) (lf 85769423388696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 1117009263874179150) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305946681) (lf 8560054936911655288840) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1224996691971784716) (lf 89620667285532) (lf 7453313361573549899818) (lf 1224996691971784716)) (node (lf 7010591510958326464662) (lf 7895981168451274506268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 137453651968154) (lf 891789698409218060) (lf 137453651968154) (lf 137453651968154)) (node (lf 141304224719037) (lf 747674506507878412) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286173) (lf 16912769148) (lf 134154915053656) (lf 1286173)) (node (lf 139100906021021) (lf 9298122875837170237480) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986798663) (lf 1062954526829281322) (lf 7986798663) (lf 7986798663)) (node (lf 3408153) (lf 9002902897670079692812) (lf 3408153) (lf 3408153))) (node (node (lf 10773348921001831055364) (lf 1135026965952036954) (lf 7453376426261984362564) (lf 10773348921001831055364)) (node (lf 7047159817) (lf 117660227125306) (lf 7047159817) (lf 7047159817)) (node (lf 16040943791) (lf 945866978798223434) (lf 16040943791) (lf 16040943791)) (node (lf 3162443) (lf 8560235087493820203028) (lf 3162443) (lf 3162443)))) (node (node (node (lf 22541666230281) (lf 94568939094032) (lf 1044950569250865188) (lf 22541666230281)) (node (lf 103365704237196) (lf 963864884028997656) (lf 103365704237196) (lf 103365704237196)) (node (lf 1098997070629994644) (lf 9150566962934502342742) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 141303956283577) (lf 6936804508817045258248) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7748434236364146507923) (lf 878304193193394216) (lf 129754318340146) (lf 7748434236364146507923)) (node (lf 11511308765289750265880) (lf 7822257242551085383708) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2105505) (lf 860280997248581652) (lf 2105505) (lf 2105505)) (node (lf 909407) (lf 7231871351402665394188) (lf 909407) (lf 909407))) (node (node (lf 103914654638221) (lf 864793393975787578) (lf 7969840217733447778360) (lf 103914654638221)) (node (lf 1581247) (lf 138550008840236) (lf 1581247) (lf 1581247)) (node (lf 7584161833) (lf 1564764) (lf 7584161833) (lf 7584161833)) (node (lf 3195173) (lf 909808493555646484) (lf 3195173) (lf 3195173))) (node (node (lf 100617059360903) (lf 10469212176) (lf 1098986069003305028) (lf 100617059360903)) (node (lf 1941701) (lf 117661971955796) (lf 1941701) (lf 1941701)) (node (lf 16443662547) (lf 1044953867785855064) (lf 16443662547) (lf 16443662547)) (node (lf 3342675) (lf 846770192460890148) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 882803388063301668) (lf 1597573)) (node (lf 10920940896786378440712) (lf 638992) (lf 9003056054142271029322) (lf 10920940896786378440712)) (node (lf 118211795902611) (lf 864793388271534138) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028069) (lf 7231790284410349322248) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476787339) (lf 138551552344080) (lf 129753513033766) (lf 11476787339)) (node (lf 11289920813158002606098) (lf 963870381587218456) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108003719927611542) (lf 891787499385962504) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980599019) (lf 9002893888271801679880) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 1116987276527599660) (lf 111063828348996) (lf 5838921751)) (node (lf 103916399583387) (lf 7084324435803647606824) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 1564708) (lf 1892515) (lf 1892515)) (node (lf 2105597) (lf 129751768203276) (lf 2105597) (lf 2105597))) (node (node (lf 1269911) (lf 1135012670153392192) (lf 8707809059874974351416) (lf 1269911)) (node (lf 614467) (lf 9298276000423524368428) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 909832140437930040) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 127553281785876) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3309941) (lf 882808885621522468) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 1117009263874179088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158341) (lf 8043735284817523802176) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 972852292208590856) (lf 16712130791) (lf 16712130791))) (node (node (lf 11611119757) (lf 10939662360) (lf 9003074048749571244070) (lf 11611119757)) (node (lf 93696104730989123407855638) (lf 138546787237912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354006221012) (lf 860280996711710732) (lf 136354006221012) (lf 136354006221012)) (node (lf 70926889492573) (lf 1062924286098636808) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3959660571) (lf 12885450816) (lf 13556744266) (lf 3959660571)) (node (lf 68723570860077) (lf 138549740404776) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 945847187588923430) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 9002839847275296391180) (lf 3293453) (lf 3293453))) (node (node (lf 1581217) (lf 1117009268907638868) (lf 9002902924058358759484) (lf 1581217)) (node (lf 117661100425350) (lf 9298276001523035996206) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906726061) (lf 107758515617860) (lf 15906726061) (lf 15906726061)) (node (lf 3547567) (lf 7748515297854340235284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 972886377069330468) (lf 4765048839)) (node (lf 59926403964965) (lf 11274616856) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470319301) (lf 1117010363385823310) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950812216) (lf 107761266884616) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3422724115) (lf 963859940924637212) (lf 8560172049193664806954) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 100066027552796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 972854491232067596) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 828739301008506892) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 33537050976269) (lf 878307492667850806) (lf 129757942218856) (lf 33537050976269)) (node (lf 139100905906333) (lf 7084333445201925619756) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638257863) (lf 12819300408) (lf 15638257863) (lf 15638257863)) (node (lf 3522841) (lf 9002956940865608237068) (lf 3522841) (lf 3522841))) (node (node (lf 30239321546759) (lf 138551552344176) (lf 8560181070686570725444) (lf 30239321546759)) (node (lf 12175328519692063694914) (lf 12885540928) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657386792662171752) (lf 1044946171204460618) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293515) (lf 1044916484390486036) (lf 3293515) (lf 3293515)))) (node (node (node (lf 92368171745412) (lf 100066497314832) (lf 1044953867785797668) (lf 92368171745412)) (node (lf 1062952877763674252) (lf 11677319192) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 47834326425623) (lf 1135043453861691504) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956185305) (lf 7969822176946659196936) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 83418980732527781374738436) (lf 963862690173468712) (lf 111063023042616) (lf 83418980732527781374738436)) (node (lf 136902151184553) (lf 864776895597117468) (lf 136902151184553) (lf 136902151184553)) (node (lf 942181) (lf 860288693830090772) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 9002758782482003574796) (lf 2105583) (lf 2105583))) (node (node (lf 846764701413228692) (lf 954870335869190202) (lf 7453367412465659838520) (lf 846764701413228692)) (node (lf 1581121) (lf 7084387488397454164012) (lf 1581121) (lf 1581121)) (node (lf 136355080093924) (lf 15838576735) (lf 136355080093924) (lf 136355080093924)) (node (lf 3326245) (lf 1044916484390027284) (lf 3326245) (lf 3326245))) (node (node (lf 6715398561535624495238) (lf 981870486713761808) (lf 909835982554611782) (lf 6715398561535624495238)) (node (lf 129755929673868) (lf 14362214486) (lf 129755929673868) (lf 129755929673868)) (node (lf 16846315731) (lf 127550328922204) (lf 16846315731) (lf 16846315731)) (node (lf 3473751) (lf 972870983906312228) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 12616957988) (lf 155653)) (node (lf 1384489) (lf 11274616848) (lf 8560262136579375169606) (lf 1384489)) (node (lf 12322920488879339913230) (lf 7084387493895012302902) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329415253) (lf 5460866824533992112136) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11275411588) (lf 107215269134352) (lf 1062977062656868388) (lf 11275411588)) (node (lf 96218744414351) (lf 12214255640) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 105012487553032) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360888) (lf 7231970428395444469768) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117108525670547) (lf 1135014319756378152) (lf 129754720993336) (lf 117108525670547)) (node (lf 1116998273120780456) (lf 9298023790048298139676) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942187) (lf 909808494965243924) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 7969759128750899150860) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 1116994973108994106) (lf 8707746009480191049784) (lf 778273)) (node (lf 11806492703664705568800) (lf 9150449846254446313516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136355080077480) (lf 891817741525762098) (lf 136355080077480) (lf 136355080077480)) (node (lf 3424553) (lf 93468420816916) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1204363) (lf 3342701) (lf 1044932977064558628) (lf 1204363)) (node (lf 101166412513416) (lf 16643981328) (lf 8707908153360427843666) (lf 101166412513416)) (node (lf 8929188018558074372242) (lf 9298023806540972556346) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982863588) (lf 8559955857719852957704) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7453250302387237781643) (lf 100066497314840) (lf 7305757421183091310630) (lf 7453250302387237781643)) (node (lf 837769598262853778) (lf 102262098051096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120901719) (lf 972882532000006152) (lf 8120901719) (lf 8120901719)) (node (lf 16846250203) (lf 8560181037701221892104) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 878301994572759086) (lf 129755526299716) (lf 14429905047)) (node (lf 138001260044443) (lf 774711502401011752) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 108858027065380) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 8707664920497642422284) (lf 3162371) (lf 3162371))) (node (node (lf 1564815) (lf 119857706909774) (lf 1062950674377703480) (lf 1564815)) (node (lf 1728707) (lf 116559910174766) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 882808887433527356) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440955) (lf 7231952420594004721684) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 1062952873400696868) (lf 4630814725)) (node (lf 129205167038635) (lf 774704900767711256) (lf 129205167038635) (lf 129205167038635)) (node (lf 51133264076821) (lf 9150548936441364922432) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 6936723444023752441864) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723143) (lf 10940022812) (lf 111062083518506) (lf 5301723143)) (node (lf 101717107859607) (lf 1117010363385823256) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 860285394758287372) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 666609713080860684) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643867) (lf 14228676692) (lf 14093615186) (lf 12550643867)) (node (lf 68723570745373) (lf 7822284270745919422504) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443613413) (lf 860288695306485802) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 8560172032700990390284) (lf 3490065) (lf 3490065))) (node (node (lf 417827) (lf 117660831318102) (lf 9002956967253887303740) (lf 417827)) (node (lf 4765294601) (lf 117659958689846) (lf 4765294601) (lf 4765294601)) (node (lf 1135037413930598572) (lf 909835982755938374) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342661) (lf 7748524305053594992660) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 972888576092618788) (lf 11208351879)) (node (lf 59927477723173) (lf 92366493253656) (lf 59927477723173) (lf 59927477723173)) (node (lf 134704738771093) (lf 1135043453861691470) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905775554777) (lf 9127559176) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12013707411) (lf 1135014318951071772) (lf 8707836073776157229098) (lf 12013707411)) (node (lf 31339772715033) (lf 117658213859356) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492372788973043740) (lf 1044912086343999500) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056891) (lf 945832893064970252) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280084) (lf 963877534855512118) (lf 7305793456577180106802) (lf 85837127663781805736280084)) (node (lf 1135011022429847708) (lf 105564659515436) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577781927) (lf 13289119814) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 1062926485121892364) (lf 3522845) (lf 3522845))) (node (node (lf 88859811084653856798556166) (lf 196624) (lf 945863680062013508) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 136352327729216) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986913395) (lf 115461539463250) (lf 7986913395) (lf 7986913395)) (node (lf 3490127) (lf 882796790993436708) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155659) (lf 3342685) (lf 14093533220) (lf 155659)) (node (lf 31338833174537) (lf 954857684640038928) (lf 1098987168514932806) (lf 31338833174537)) (node (lf 102158438020456222141603906) (lf 864791191529979958) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250681428) (lf 7305541231908302716936) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5033271307) (lf 117658683621392) (lf 101166210285606) (lf 5033271307)) (node (lf 855780147877691534) (lf 14227767320) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 9127583752) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854496202495295672) (lf 9002857859474782650376) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 116558702747794) (lf 837764099630121004) (lf 115461338054716) (lf 116558702747794)) (node (lf 32439015923739) (lf 954848890426392604) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 81370236551188) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 107761535320076) (lf 8658067577) (lf 8658067577))) (node (node (lf 778263) (lf 105564055650368) (lf 8560181064089500958776) (lf 778263)) (node (lf 1153027620231151800) (lf 1135001672419491884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742763) (lf 1044940128856637490) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 103364025614356) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3457393) (lf 909828284765110308) (lf 1597587)) (node (lf 1044936279962468488) (lf 864793387331960848) (lf 8707908156658962727000) (lf 1044936279962468488)) (node (lf 51133264076883) (lf 9298276008120105762874) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982748884) (lf 9127100424) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 9887652997285959254020) (lf 107215269134360) (lf 7969903258232626429990) (lf 9887652997285959254020)) (node (lf 8929061901273685835922) (lf 105560632983576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973385241) (lf 1044909887320743944) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 945830694713180168) (lf 2072701) (lf 2072701))) (node (node (lf 48929945329673) (lf 107214061568046) (lf 118760544075846) (lf 48929945329673)) (node (lf 9224227824150619963546) (lf 105564391079976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 118753631862820) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 7305739392490930634764) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 138549404860494) (lf 7969876248729490063420) (lf 2214830097)) (node (lf 14295801989) (lf 819750797209681966) (lf 14295801989) (lf 14295801989)) (node (lf 110016824881924623630630956) (lf 891820484734795844) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3350935) (lf 8560117993903508357140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 972885277557686308) (lf 10000375941)) (node (lf 8633913991695816810658) (lf 864776894657298456) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327672045637) (lf 9298276011418640646208) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 93467615510536) (lf 2039929) (lf 2039929))) (node (node (lf 95667109314694) (lf 837759151358033948) (lf 127554758180906) (lf 95667109314694)) (node (lf 135801968418983) (lf 92369446043676) (lf 135801968418983) (lf 135801968418983)) (node (lf 137453652033738) (lf 846753702135431180) (lf 137453652033738) (lf 137453652033738)) (node (lf 139105067245757) (lf 7748299120674179547148) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627467) (lf 14631329882) (lf 14496268376) (lf 12550627467)) (node (lf 139101174472891) (lf 1134999473396236328) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 972882534281707562) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 891789698207891468) (lf 3293461) (lf 3293461))) (node (node (lf 10773096719422698307588) (lf 119857707090010) (lf 1044938474623041596) (lf 10773096719422698307588)) (node (lf 7047159877) (lf 105565599039546) (lf 7047159877) (lf 7047159877)) (node (lf 7584211023) (lf 1044943972181205062) (lf 7584211023) (lf 7584211023)) (node (lf 3293511) (lf 8707754996888236507156) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 89620666875920) (lf 1098989367538040868) (lf 13356032135)) (node (lf 130304812884139) (lf 819749693805658136) (lf 130304812884139) (lf 130304812884139)) (node (lf 1098997070630109332) (lf 1117009263874408532) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905775325369) (lf 7231925392399170682888) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013756563) (lf 13087604776) (lf 108863597101106) (lf 12013756563)) (node (lf 66524816023593) (lf 7896026204447548293148) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 105013292859412) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 1062926485121433612) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186381) (lf 107214598438966) (lf 909824987438334002) (lf 103914386186381)) (node (lf 516155) (lf 119858310889516) (lf 516155) (lf 516155)) (node (lf 7584161895) (lf 14094426194) (lf 7584161895) (lf 7584161895)) (node (lf 3490079) (lf 9932406804) (lf 3490079) (lf 3490079))) (node (node (lf 127005338443943) (lf 7516389392) (lf 8560262135479863541828) (lf 127005338443943)) (node (lf 15906463941) (lf 917582) (lf 15906463941) (lf 15906463941)) (node (lf 111830139851395719213236274) (lf 1062964968028889170) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3227987) (lf 91265639432228) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138821) (lf 3228003) (lf 15838576676) (lf 1138821)) (node (lf 57728185999397) (lf 12214255632) (lf 972888576361168970) (lf 57728185999397)) (node (lf 102158438020456222074355730) (lf 963870383332311094) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028083) (lf 81372987424776) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403029131) (lf 13087146000) (lf 111061815083046) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 16643981336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 972895731106496662) (lf 882810539452432392) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8255332411) (lf 882780299929878536) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237015) (lf 963864889196724268) (lf 129754989428796) (lf 1237015)) (node (lf 103916399648939) (lf 94569274638376) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 1098983322371915796) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 118756651761676) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 981890282822516800) (lf 8707773031077955321912) (lf 1319063)) (node (lf 1597507) (lf 9150548925446248644652) (lf 1597507) (lf 1597507)) (node (lf 15906726059) (lf 882806688410271800) (lf 15906726059) (lf 15906726059)) (node (lf 3162419) (lf 115458653700116) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 1044936275599491108) (lf 1409359877)) (node (lf 32438613270539) (lf 117653516173328) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132995625029) (lf 105560633098304) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798679) (lf 891787497707962376) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293049477) (lf 117658683621400) (lf 8707836071577133973542) (lf 95118293049477)) (node (lf 30239992635415) (lf 117653516173336) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043093) (lf 860268902083624972) (lf 136903762043093) (lf 136903762043093)) (node (lf 68727732019261) (lf 8560262102494514708488) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 84628054252200188107210772) (lf 13087752250) (lf 134153707094086) (lf 84628054252200188107210772)) (node (lf 35738222026781) (lf 119858042454056) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 12819152934) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 828739303424589836) (lf 3178765) (lf 3178765))) (node (node (lf 4362346513) (lf 981901280086278228) (lf 7969885255928744820796) (lf 4362346513)) (node (lf 5839118407) (lf 864786793483468846) (lf 5839118407) (lf 5839118407)) (node (lf 13429788193594314358828) (lf 945863680263340100) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3473729) (lf 846758099980615700) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1098986069003108388) (lf 1105927)) (node (lf 1417261) (lf 1116978477548142616) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 1135023662652096590) (lf 119311307530437) (lf 119311307530437)) (node (lf 66527500640313) (lf 97865662087176) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1224996691971784712) (lf 107212853329948) (lf 9002839863767970807850) (lf 1224996691971784712)) (node (lf 9076653869361651925158) (lf 95667980976156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 909804096918732812) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224653501) (lf 765688905285795852) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15944730714125) (lf 16913031292) (lf 15570108508) (lf 15944730714125)) (node (lf 106115557073053) (lf 1134999473396514856) (lf 106115557073053) (lf 106115557073053)) (node (lf 6912794663) (lf 1062942977796333610) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 7969903243938975268876) (lf 3424537) (lf 3424537))) (node (node (lf 10773348923200854310916) (lf 136350381572208) (lf 7748524331441874059332) (lf 10773348923200854310916)) (node (lf 1477237858288320520) (lf 12483166266) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16040911023) (lf 972888583004946506) (lf 16040911023) (lf 16040911023)) (node (lf 3195211) (lf 9002956945263654748180) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1677860873) (lf 107213926793232) (lf 1062964968028782628) (lf 1677860873)) (node (lf 129754989961386) (lf 94565516541976) (lf 129754989961386) (lf 129754989961386)) (node (lf 1761367) (lf 1117010363386036310) (lf 1761367) (lf 1761367)) (node (lf 136905641238745) (lf 7231952413996934955016) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1220629) (lf 92369916117032) (lf 103366441533496) (lf 1220629)) (node (lf 106115288719529) (lf 837755300114546716) (lf 106115288719529) (lf 106115288719529)) (node (lf 17181638816) (lf 12819005460) (lf 17181638816) (lf 17181638816)) (node (lf 115457138689183988937637950) (lf 7748380185467472363532) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386137229) (lf 102265520767034) (lf 846777891189915704) (lf 103914386137229)) (node (lf 1564859) (lf 7084369473998944649260) (lf 1564859) (lf 1564859)) (node (lf 8121032745) (lf 778332) (lf 8121032745) (lf 8121032745)) (node (lf 3227941) (lf 945837291111481364) (lf 3227941) (lf 3227941))) (node (node (lf 127005875364007) (lf 837755296490422288) (lf 8707908145663846449220) (lf 127005875364007)) (node (lf 1613965) (lf 119860995244116) (lf 1613965) (lf 1613965)) (node (lf 16443662515) (lf 1062968272133914712) (lf 16443662515) (lf 16443662515)) (node (lf 3359063) (lf 882798990016725028) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 891810587452260388) (lf 1138823)) (node (lf 101716168335497) (lf 14227767312) (lf 972892974407680082) (lf 101716168335497)) (node (lf 133605092909203) (lf 7822284280641524072506) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028053) (lf 7305577260705321746440) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624270987) (lf 107212852920344) (lf 134151559610406) (lf 13624270987)) (node (lf 11289920815357025861650) (lf 100063074762776) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777753) (lf 909832137216704520) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 7453376393276635529224) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 1116999921515298860) (lf 115461874925636) (lf 12282159251)) (node (lf 138001394393259) (lf 774711500119310376) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 778276) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 134149814779916) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269903) (lf 116559171977294) (lf 9002956965054864048184) (lf 1269903)) (node (lf 680003) (lf 100067235512366) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 972882535221231672) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 129752305074196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3342709) (lf 891816085010481188) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 1135023662652096528) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 46734814781461) (lf 954868681635692608) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 74772964999176) (lf 16712130775) (lf 16712130775))) (node (node (lf 774704907278172292) (lf 13087146008) (lf 101166478721066) (lf 774704907278172292)) (node (lf 93696104730989123407757334) (lf 963886874261880856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 765688908842614796) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 1098953083654471688) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 13087801408) (lf 127556905664586) (lf 6107144219)) (node (lf 68723570860061) (lf 7084369471799921393704) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 972868785353195558) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 8707709956493916209164) (lf 3326221) (lf 3326221))) (node (node (lf 1335331) (lf 1135023667417153620) (lf 7969903270327254335548) (lf 1335331)) (node (lf 126457193447558) (lf 102266795671606) (lf 126457193447558) (lf 126457193447558)) (node (lf 16980484325) (lf 1044942872669577284) (lf 16980484325) (lf 16980484325)) (node (lf 3178821) (lf 7969876226739257507860) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 108857825738788) (lf 9597689991)) (node (lf 33538124898317) (lf 819747494782369816) (lf 33538124898317) (lf 33538124898317)) (node (lf 117112149942421) (lf 1135024762163740750) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643491687329514818043960) (lf 108860778528776) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5570207763) (lf 963877533110681628) (lf 8707746001783609655338) (lf 5570207763)) (node (lf 1515577) (lf 102265050841116) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 972882532268441612) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975676) (lf 846753699786424332) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51129237020685) (lf 100066497511478) (lf 134155988795496) (lf 51129237020685)) (node (lf 864795044787617948) (lf 9150368781461153497132) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15638257831) (lf 12819333180) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 972854491500707852) (lf 3375389) (lf 3375389))) (node (node (lf 56628540153895) (lf 1135043458626453624) (lf 8707755023276515573828) (lf 56628540153895)) (node (lf 12175256455500754599946) (lf 116561118134336) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657395039200723052) (lf 1062960575552520266) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342667) (lf 1098959680724238356) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9195012228) (lf 107214597963792) (lf 1062968266563715108) (lf 9195012228)) (node (lf 129754989961356) (lf 819750793317302296) (lf 129754989961356) (lf 129754989961356)) (node (lf 65426780905495) (lf 860264503768612872) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303956185273) (lf 828737104401334280) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981046451145187346) (lf 981891932425502760) (lf 115461069619256) (lf 10182981046451145187346)) (node (lf 105565532897448) (lf 7822284264148849655836) (lf 105565532897448) (lf 105565532897448)) (node (lf 827459) (lf 882810540257738772) (lf 827459) (lf 827459)) (node (lf 2105535) (lf 93467883945996) (lf 2105535) (lf 2105535))) (node (node (lf 846764701413228684) (lf 963872585778118714) (lf 7748515317645549535288) (lf 846764701413228684)) (node (lf 11806208975238779568160) (lf 7822257251347178405932) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1117020816129425576) (lf 16376127604) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162407) (lf 1062930883167944724) (lf 3162407) (lf 3162407))) (node (node (lf 8486322024707362447522) (lf 85769423388688) (lf 8560199086184591867974) (lf 8486322024707362447522)) (node (lf 61028197556295) (lf 138552827412566) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 129749620613212) (lf 16846315699) (lf 16846315699)) (node (lf 3490135) (lf 1044928579017981988) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3244381) (lf 13153894436) (lf 286725)) (node (lf 31338833174565) (lf 954855485616750608) (lf 8707836089169320017990) (lf 31338833174565)) (node (lf 1728595) (lf 7822257256844736544822) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 630578717038575624) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1138699) (lf 10939383824) (lf 1099005860212703268) (lf 1138699)) (node (lf 131403384971431) (lf 12482723864) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415315) (lf 74773166325768) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 7305757404690416893960) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117108525670533) (lf 11544059948) (lf 134152767569976) (lf 117108525670533)) (node (lf 136352328261800) (lf 954848888547295260) (lf 136352328261800) (lf 136352328261800)) (node (lf 942115) (lf 945837291984273428) (lf 942115) (lf 942115)) (node (lf 2023615) (lf 97865930522636) (lf 2023615) (lf 2023615))) (node (node (lf 221207) (lf 1116999922454822970) (lf 9002893914660080746552) (lf 221207)) (node (lf 106115557171361) (lf 9298023798844391161900) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 945860937054306354) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 6789167512429386874900) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3285391) (lf 846777889042399268) (lf 1335435)) (node (lf 127555698237606) (lf 16912449552) (lf 9003056058540317540434) (lf 127555698237606)) (node (lf 8929206032956583854226) (lf 963872580610670650) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863572) (lf 8707529810309797806088) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1155085) (lf 107214597963800) (lf 7305793449980110340134) (lf 1155085)) (node (lf 1089973376620322978) (lf 1135009369000722456) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5973401625) (lf 972852292678778888) (lf 5973401625) (lf 5973401625)) (node (lf 16846250171) (lf 8707754990291166740488) (lf 16846250171) (lf 16846250171))) (node (node (lf 963870385950048390) (lf 878304193596047406) (lf 134153572876356) (lf 963870385950048390)) (node (lf 7010609527555859234970) (lf 9150359772062875484200) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 111057050353700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 9002812825677532119052) (lf 3187075) (lf 3187075))) (node (node (lf 855771900466610318) (lf 119859854393422) (lf 1098979471933538360) (lf 855771900466610318)) (node (lf 1613893) (lf 11677859886) (lf 1613893) (lf 1613893)) (node (lf 68727060930661) (lf 103360469106748) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506491) (lf 7748461254658811691028) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 891820483057057828) (lf 9463472261)) (node (lf 102816082649227) (lf 10469212184) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327403610181) (lf 9298122889031309770816) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 7305658325498614562824) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 13087506460) (lf 115460130095146) (lf 5301985295)) (node (lf 135802102669479) (lf 136347495825432) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 801717705861644300) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 81373255860236) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 14362632278) (lf 127557442535506) (lf 14698127515)) (node (lf 11658900734477227884572) (lf 9150449844055423057960) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15906676933) (lf 882810541734133802) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 8707745985290935238668) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 1117010368419266646) (lf 972880879779774524) (lf 1368227)) (node (lf 7047159879) (lf 12214730806) (lf 7047159879) (lf 7047159879)) (node (lf 1957999) (lf 945864786217418822) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 7969885233938512265236) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 10939293720) (lf 111056849027108) (lf 13355835527)) (node (lf 59926403915789) (lf 1116985074618007576) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470204565) (lf 9150548947436481200212) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554745) (lf 127552476479496) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161191059) (lf 774711505823563816) (lf 101167015591986) (lf 14161191059)) (node (lf 66524279136297) (lf 10469900316) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567320846287667228) (lf 1062954524816015372) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1056887) (lf 972854491231846412) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280076) (lf 981884785264377910) (lf 882803389674061874) (lf 85837127663781805736280076)) (node (lf 1135012671898615964) (lf 11543363628) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 15503777959) (lf 13288333382) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 1098955282677727244) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120682653817520134) (lf 100059182202896) (lf 8560235113882099269700) (lf 88859811120682653817520134)) (node (lf 1663173) (lf 138551351017536) (lf 1663173) (lf 1663173)) (node (lf 7852679251) (lf 115455097012306) (lf 7852679251) (lf 7852679251)) (node (lf 3539279) (lf 891803990382395428) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 14496235556) (lf 286739)) (node (lf 57728185999399) (lf 1116987273641295888) (lf 8707908146763358076998) (lf 57728185999399)) (node (lf 102157552558725185994768402) (lf 9150449851752004452406) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724918087124272316500) (lf 8559919828922833928200) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5033287691) (lf 117660831105040) (lf 103365233573926) (lf 5033287691)) (node (lf 1071961176664260774) (lf 14362001432) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415255) (lf 860285394489851912) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056315) (lf 7305793433487435923464) (lf 2056315) (lf 2056315))) (node (node (lf 116558232961156) (lf 864785697394393132) (lf 118759872987196) (lf 116558232961156)) (node (lf 67623924949035) (lf 1116978477548830748) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 1044916484390510612) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 108861046964236) (lf 8658067569) (lf 8658067569))) (node (node (lf 778255) (lf 107215269249088) (lf 8707755016679445807160) (lf 778255)) (node (lf 9445602264933595545760) (lf 7896161321232462676012) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181262891) (lf 1044932977064927282) (lf 7181262891) (lf 7181262891)) (node (lf 3408175) (lf 107762072190996) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 945857082320945188) (lf 7158066364012550996100)) (node (lf 127555698237576) (lf 105558351282192) (lf 1099005860212703324) (lf 127555698237576)) (node (lf 48933972369477) (lf 954868679756595264) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 801715503818375176) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049483) (lf 10939383832) (lf 7969939287029645459494) (lf 95118293049483)) (node (lf 1499191) (lf 1116998268757737496) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 1062954524547579912) (lf 66526426865689) (lf 66526426865689)) (node (lf 68727732084845) (lf 8560235080896750436360) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 48932092846101) (lf 12215148598) (lf 13288308806) (lf 48932092846101)) (node (lf 9224227823600260169882) (lf 11274928168) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 6376095780) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 7453313345080875483148) (lf 3293443) (lf 3293443))) (node (node (lf 4362346525) (lf 138551552344142) (lf 882808887232200764) (lf 4362346525)) (node (lf 15369543813) (lf 9150404811357684154414) (lf 15369543813) (lf 15369543813)) (node (lf 13429734148749317144620) (lf 909834889686761540) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3375425) (lf 8707691946493453205524) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 107758314094628) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 954848888546885656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995510293) (lf 981901273039798350) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077785) (lf 7231889363602151653384) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035172900632860393480) (lf 878304192388087836) (lf 129753781469226) (lf 10035172900632860393480)) (node (lf 135801968418967) (lf 94568469331996) (lf 135801968418967) (lf 135801968418967)) (node (lf 120410617757850) (lf 882810539720867852) (lf 120410617757850) (lf 120410617757850)) (node (lf 139105067180221) (lf 666609716838957068) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698373275) (lf 1335408) (lf 127557845188696) (lf 14698373275)) (node (lf 103916399599773) (lf 954855487496159272) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047274567) (lf 105014769713194) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 8560181039900245147660) (lf 3326229) (lf 3326229))) (node (node (lf 10773348923201055662114) (lf 119859854573658) (lf 1098981670956793916) (lf 10773348923201055662114)) (node (lf 5973254153) (lf 12482887738) (lf 5973254153) (lf 5973254153)) (node (lf 7584210991) (lf 1062958370959122502) (lf 7584210991) (lf 7584210991)) (node (lf 3375433) (lf 7969939277134040809492) (lf 3375433) (lf 3375433)))) (node (node (node (lf 7305658333200028598407) (lf 107212852920336) (lf 972892974139195428) (lf 7305658333200028598407)) (node (lf 130303739125901) (lf 864785690750451736) (lf 130303739125901) (lf 130303739125901)) (node (lf 9002984002601856041108) (lf 1135023662652325972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303956283625) (lf 7305712368694143107080) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161240211) (lf 819747502097350696) (lf 11946131506) (lf 14161240211)) (node (lf 66524816023577) (lf 9150404801462079504412) (lf 66524816023577) (lf 66524816023577)) (node (lf 2105561) (lf 81370236092436) (lf 2105561) (lf 2105561)) (node (lf 1007727) (lf 1098955282677268492) (lf 1007727) (lf 1007727))) (node (node (lf 88521223348365) (lf 1116999922186387510) (lf 8707908135768241799218) (lf 88521223348365)) (node (lf 516151) (lf 11543642156) (lf 516151) (lf 516151)) (node (lf 8121098345) (lf 14497079384) (lf 8121098345) (lf 8121098345)) (node (lf 3522847) (lf 828743699055018004) (lf 3522847) (lf 3522847))) (node (node (lf 100616656707719) (lf 136347495104528) (lf 9002983993249698086980) (lf 100616656707719)) (node (lf 13624713357) (lf 16643981390) (lf 13624713357) (lf 13624713357)) (node (lf 16577896691) (lf 1098993770618060882) (lf 16577896691) (lf 16577896691)) (node (lf 3277139) (lf 1044926379994693668) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3260771) (lf 16375513124) (lf 1204357)) (node (lf 57727112224777) (lf 12482723856) (lf 1044946171204436042) (lf 57727112224777)) (node (lf 120410953392339) (lf 1116992771199991862) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641320661) (lf 6789068426640514777096) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11476770955) (lf 136352529055760) (lf 118758396592166) (lf 11476770955)) (node (lf 1466419) (lf 16912449560) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 882780300131205128) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8255135803) (lf 8560172030501967134728) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 981879287706239020) (lf 134153036005436) (lf 3691192343)) (node (lf 103916399648923) (lf 6715389554328785485864) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 91265840758820) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 9395994636) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 107215269527616) (lf 7969939296925250109496) (lf 1319055)) (node (lf 565315) (lf 1116987273641852972) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 891817741928415288) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 118757188632596) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483101701) (lf 3178869) (lf 1062950674377408548) (lf 2483101701)) (node (lf 58827831877675) (lf 119852807864336) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327672045651) (lf 1116998268757852224) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 909801896485879816) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537246853) (lf 117660831105048) (lf 9002983976757023670310) (lf 10537246853)) (node (lf 65424633258023) (lf 119852807864344) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 666609717040283660) (lf 16711885015) (lf 16711885015)) (node (lf 68727731888189) (lf 8707836055084459556872) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 84628054252200188107210760) (lf 12885426211) (lf 115462277578826) (lf 84628054252200188107210760)) (node (lf 68723839311931) (lf 11275206696) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 882796792805621798) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 8560117989505461846028) (lf 3244301) (lf 3244301))) (node (node (lf 12953329821) (lf 116559172206676) (lf 891816086486958140) (lf 12953329821)) (node (lf 98531217821735768159698950) (lf 9150449847353957941294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980484331) (lf 972885284470063172) (lf 16980484331) (lf 16980484331)) (node (lf 3506497) (lf 9002857866071852417044) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 909835981346619428) (lf 2617319431)) (node (lf 33538124898341) (lf 1134992876326060056) (lf 33538124898341) (lf 33538124898341)) (node (lf 134704738771155) (lf 981902372551442510) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950943320) (lf 101164197019656) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1224996691971768328) (lf 954852741669879836) (lf 8707709972986590625834) (lf 1224996691971768328)) (node (lf 9076653869361651925142) (lf 783712102304301084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 945832893065191436) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 9395535884) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51129237069845) (lf 837769597188259894) (lf 15838576732) (lf 51129237069845)) (node (lf 139101174472877) (lf 9298275998224501112872) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040927463) (lf 1098983323848310826) (lf 16040927463) (lf 16040927463)) (node (lf 3473689) (lf 945832893736435724) (lf 3473689) (lf 3473689))) (node (node (lf 1368103) (lf 136352529055856) (lf 7969885260326791331908) (lf 1368103)) (node (lf 1477237858288304136) (lf 136351925076026) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 131407344877742) (lf 972888576562495562) (lf 131407344877742) (lf 131407344877742)) (node (lf 3244363) (lf 972858889547218964) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2751602697) (lf 1335312) (lf 1098993765584617508) (lf 2751602697)) (node (lf 129753983303820) (lf 1116987273641295896) (lf 129753983303820) (lf 129753983303820)) (node (lf 48934106587207) (lf 1135024762163953750) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641238713) (lf 7305739390291907379208) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46731190542357) (lf 107213658636328) (lf 107764488110136) (lf 46731190542357)) (node (lf 136902151184567) (lf 9150422815860589019164) (lf 136902151184567) (lf 136902151184567)) (node (lf 843877) (lf 9932890132) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 747674510131773452) (lf 2105595) (lf 2105595))) (node (node (lf 6936696433977169445004) (lf 107214866595898) (lf 8707709980683172020280) (lf 6936696433977169445004)) (node (lf 1564855) (lf 7822239236948668891180) (lf 1564855) (lf 1564855)) (node (lf 136904835915945) (lf 15570821224) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260709) (lf 972858889278357524) (lf 3260709) (lf 3260709))) (node (node (lf 127005338427527) (lf 864776894657298448) (lf 9003056050843736145988) (lf 127005338427527)) (node (lf 1941645) (lf 14227996756) (lf 1941645) (lf 1941645)) (node (lf 16577880275) (lf 1062968266563772504) (lf 16577880275) (lf 16577880275)) (node (lf 3408215) (lf 891806189405683748) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 909824986230177828) (lf 1204359)) (node (lf 128105521160359) (lf 14362001424) (lf 9002984000946279481426) (lf 128105521160359)) (node (lf 133605361344659) (lf 7896071256936496496698) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641205973) (lf 7748299118475156291592) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11476885643) (lf 94568939094040) (lf 828753597075750950) (lf 11476885643)) (node (lf 102816619585683) (lf 1116992771199516696) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973401685) (lf 909801897895477256) (lf 5973401685) (lf 5973401685)) (node (lf 16980598971) (lf 7748524298456525225992) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 1135001675037114412) (lf 118760409858116) (lf 14429642899)) (node (lf 138001394393243) (lf 7822194198753371848744) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925315) (lf 107764957872164) (lf 1925315) (lf 1925315)) (node (lf 2105593) (lf 7231925394598193938444) (lf 2105593) (lf 2105593))) (node (node (lf 1564827) (lf 116561319460942) (lf 8560262128882793775160) (lf 1564827)) (node (lf 1614019) (lf 102266258800686) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 1044936275599810616) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 134150351650836) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 972880879511109668) (lf 4630618117)) (node (lf 102816082665643) (lf 1135026961187029008) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158293) (lf 9150539929242110165056) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 1044909887320260616) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171471) (lf 136352529055768) (lf 103365502009386) (lf 1171471)) (node (lf 101717107957927) (lf 1117009263874179096) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 9395757068) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 8707908112678497615880) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 1335374) (lf 129755928952906) (lf 6107389979)) (node (lf 35738221912093) (lf 7896026211044618059816) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906709733) (lf 1044926379995160614) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 7305793435686459179020) (lf 3375377) (lf 3375377))) (node (node (lf 303139) (lf 981902377450422358) (lf 8560199080687033729084) (lf 303139)) (node (lf 1035945575395639430) (lf 105565330604086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590573) (lf 1062957277017636932) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227973) (lf 882786896999645204) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 1044943972181000228) (lf 10134560903)) (node (lf 59927477723179) (lf 864783491727163416) (lf 59927477723179) (lf 59927477723179)) (node (lf 134704470319253) (lf 119854284357710) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445145505848) (lf 111059801817096) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570453523) (lf 981874339434151964) (lf 8560181056392919564330) (lf 5570453523)) (node (lf 35737953558569) (lf 105563585773596) (lf 35737953558569) (lf 35737953558569)) (node (lf 1567320846287716436) (lf 972854491702034444) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1153060609606910140) (lf 882782497342259212) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 51131384569877) (lf 107214598160438) (lf 134156257230956) (lf 51131384569877)) (node (lf 1135012671898730668) (lf 9297942734051098345516) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16040911047) (lf 12617244732) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 8707836057283482812428) (lf 3391773) (lf 3391773))) (node (node (lf 30239724199943) (lf 85763786211344) (lf 9002902928456405270596) (lf 30239724199943)) (node (lf 12175328513094792527882) (lf 117660629778496) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657395039200723048) (lf 1062960569982378058) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3359055) (lf 9003056024455457079316) (lf 3359055) (lf 3359055)))) (node (node (node (lf 92368171745412) (lf 102265520603152) (lf 127550328897572) (lf 92368171745412)) (node (lf 1433647) (lf 864786790262095896) (lf 1433647) (lf 1433647)) (node (lf 103366625961301253300994070) (lf 630578720997998600) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303956054201) (lf 8560117987306438590472) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10182981044251920580612) (lf 107213658914856) (lf 118759604551736) (lf 10182981044251920580612)) (node (lf 1116998273120780456) (lf 7896071240443822080028) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 876647) (lf 882786897200971796) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 6936741460621285212172) (lf 2056439) (lf 2056439))) (node (node (lf 846763051944411276) (lf 981886984287633466) (lf 7969876246530466807864) (lf 846763051944411276)) (node (lf 11806492703664705601592) (lf 9297996777246626889772) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 128108541542568) (lf 16375513183) (lf 128108541542568) (lf 128108541542568)) (node (lf 3211559) (lf 1098959680723779604) (lf 3211559) (lf 3211559))) (node (node (lf 8486285992611741450374) (lf 1116978477548142608) (lf 945864779573641286) (lf 8486285992611741450374)) (node (lf 43435743043599) (lf 16643981424) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 1062977062656868447) (lf 16309182643) (lf 16309182643)) (node (lf 3539287) (lf 1098971775351734308) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 90119) (lf 3277149) (lf 13288128548) (lf 90119)) (node (lf 22542605918217) (lf 1134999473395925008) (lf 1044943972181180486) (lf 22542605918217)) (node (lf 50033618231379) (lf 7896044233139708969014) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389332) (lf 76974940848136) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1006739467) (lf 13086867472) (lf 1099008059235991588) (lf 1006739467)) (node (lf 131403384971407) (lf 12885426200) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 747672311309844488) (lf 119311441748119) (lf 119311441748119)) (node (lf 9187586568371679461560) (lf 7969840191345168711688) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85771907383428) (lf 13087637548) (lf 107764756545596) (lf 85771907383428)) (node (lf 1531963) (lf 963856087936253980) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 972882532805312532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 101164465455116) (lf 1958079) (lf 1958079))) (node (node (lf 221199) (lf 1135009371618508858) (lf 7969885253729721565240) (lf 221199)) (node (lf 141300197728441) (lf 954857684640317484) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449976939) (lf 972882534818578482) (lf 7449976939) (lf 7449976939)) (node (lf 3309867) (lf 97866467393556) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3375473) (lf 882806686598234148) (lf 1597579)) (node (lf 127554691580040) (lf 864791188308672528) (lf 1044953867785830488) (lf 127554691580040)) (node (lf 8929206034056095482002) (lf 1116994970223247418) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498644) (lf 9002677715489687502856) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 24740957921293) (lf 102265520603160) (lf 7453367402570055188518) (lf 24740957921293)) (node (lf 1089971177395601554) (lf 105558351282200) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526426882073) (lf 105012488011784) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846119099) (lf 9002902895471056437256) (lf 16846119099) (lf 16846119099))) (node (node (lf 31338296188949) (lf 107214061289518) (lf 111063962566726) (lf 31338296188949)) (node (lf 9224227824150620029098) (lf 100066832859176) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 115455096930340) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 6936804511016068513804) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 13087146062) (lf 7305793462074738245692) (lf 1318945)) (node (lf 11953940565910645915652) (lf 7084369475098456277038) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930605) (lf 1062952873400983612) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178813) (lf 7969822183543728963604) (lf 3178813) (lf 3178813)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 909834881834975268) (lf 10000343173)) (node (lf 129205167055019) (lf 819740897712504856) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972254741) (lf 1116998268758130752) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 7453232278088559411208) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 819744752848519196) (lf 118758665027626) (lf 11745222795)) (node (lf 135802102669463) (lf 138546787516440) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855771) (lf 860288693293219852) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 6789068428839538032652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 14362894422) (lf 129756465823826) (lf 12550627475)) (node (lf 106115557187757) (lf 9298023796645367906344) (lf 106115557187757) (lf 106115557187757)) (node (lf 16443547845) (lf 882798991828877354) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 7748524300655548481548) (lf 3178773) (lf 3178773))) (node (node (lf 1400995) (lf 1135024764781297750) (lf 8560262131081817030716) (lf 1400995)) (node (lf 5973270537) (lf 136351656640566) (lf 5973270537) (lf 5973270537)) (node (lf 7584211051) (lf 972886383981690950) (lf 7584211051) (lf 7584211051)) (node (lf 3211591) (lf 891794096254402580) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 117658683621443) (lf 1044946171204288548) (lf 11208417415)) (node (lf 59927477723149) (lf 1134999473395925016) (lf 59927477723149) (lf 59927477723149)) (node (lf 1098997070630109380) (lf 9298122900026426048596) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775456473) (lf 129751499767816) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013723795) (lf 878296496611885096) (lf 103366038880306) (lf 12013723795)) (node (lf 66524279136281) (lf 136349911810076) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 1062926485121916940) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 76971988254732) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 981891933365026870) (lf 8560172053591711318066) (lf 86322065875085)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266164902) (lf 13557555274) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440927) (lf 8707908114877520871436) (lf 3440927) (lf 3440927))) (node (node (lf 100617059377319) (lf 105557411430416) (lf 9002956971651933814852) (lf 100617059377319)) (node (lf 1941707) (lf 14227767374) (lf 1941707) (lf 1941707)) (node (lf 7852679219) (lf 1044950569250971730) (lf 7852679219) (lf 7852679219)) (node (lf 3162451) (lf 909818389160312868) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 753700) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1135001672419213328) (lf 9003056051943247773766) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 9298023804341949300790) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798484) (lf 8707493781512778776584) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5033517067) (lf 119859854393360) (lf 107763280150566) (lf 5033517067)) (node (lf 1071961176664260750) (lf 14630469656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211661586583) (lf 860288693024784392) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 7748515291257270468616) (lf 8389615707) (lf 8389615707))) (node (node (lf 954848892909928580) (lf 94568939372588) (lf 12617220156) (lf 954848892909928580)) (node (lf 94905178124558541550665770) (lf 1134992876326748188) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876163) (lf 1062954525352886292) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 111060070252556) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 963875884313002048) (lf 9002902921859335503928) (lf 86441664369572614215221262)) (node (lf 1153027620231151776) (lf 8043735273822407524396) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040960235) (lf 1062954527366152242) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 108861583835156) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3506545) (lf 972878680487821348) (lf 1089541)) (node (lf 1400875) (lf 1116998268757737488) (lf 1099008059235991644) (lf 1400875)) (node (lf 64327403610195) (lf 963875879145553984) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147479) (lf 828737101985251336) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246859) (lf 13086867480) (lf 8707809049979369701414) (lf 10537246859)) (node (lf 31339772796967) (lf 1135012667535654936) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 1062924286098661384) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084797) (lf 9002956938666584981512) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 48932092846089) (lf 13087719478) (lf 127556637229126) (lf 48932092846089)) (node (lf 1548349) (lf 116559507521576) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 127550328922148) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 7748461250260765179916) (lf 3318163) (lf 3318163))) (node (node (lf 2214797329) (lf 963886879429279828) (lf 8560172059089269456956) (lf 2214797329)) (node (lf 1026937276495052932) (lf 7822257252446690033710) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788193594314407980) (lf 909834883244310596) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3408193) (lf 9002839851673342902292) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 1044942872669356068) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 963856087935844376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045589) (lf 116555749425230) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 7305676339897124077576) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224988445433233416) (lf 864780749122306076) (lf 7231952432688632627242) (lf 1224988445433233416)) (node (lf 135801968320663) (lf 7822194192156302082076) (lf 135801968320663) (lf 135801968320663)) (node (lf 137453652033690) (lf 882782499154460684) (lf 137453652033690) (lf 137453652033690)) (node (lf 141304224719085) (lf 8559955859918876213260) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618171440365453450) (lf 1597552) (lf 129756868477016) (lf 8043618171440365453450)) (node (lf 139100906021037) (lf 9298113868637915480104) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047274535) (lf 93464864456746) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 8707754992490189996044) (lf 3375385) (lf 3375385))) (node (node (lf 88255274378863047984037892) (lf 1117012567442522202) (lf 9003056046445689634876) (lf 88255274378863047984037892)) (node (lf 7046995977) (lf 116560715481146) (lf 7046995977) (lf 7046995977)) (node (lf 7449731119) (lf 1098987173548294214) (lf 7449731119) (lf 7449731119)) (node (lf 3490121) (lf 945837291782946836) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122313) (lf 107213658325008) (lf 115454895603748) (lf 1122313)) (node (lf 130304812884109) (lf 954857684640038936) (lf 130304812884109) (lf 130304812884109)) (node (lf 1098995421161226388) (lf 9298276022413756923988) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956283609) (lf 8560090965708674318344) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161436819) (lf 837761900606865448) (lf 127555295051826) (lf 14161436819)) (node (lf 66524279021593) (lf 7084387479601361141788) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777825) (lf 747678908379611156) (lf 1777825) (lf 1777825)) (node (lf 974959) (lf 91268860657676) (lf 974959) (lf 974959))) (node (node (lf 103914654638229) (lf 1135014320695902262) (lf 7305757431078695960632) (lf 103914654638229)) (node (lf 516143) (lf 136350985551916) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 14496292952) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 882786895388770324) (lf 3178789) (lf 3178789))) (node (node (lf 127005875314855) (lf 138546786795536) (lf 1044942872669552708) (lf 127005875314855)) (node (lf 15906463885) (lf 16912449614) (lf 15906463885) (lf 15906463885)) (node (lf 16846332147) (lf 118753631895640) (lf 16846332147) (lf 16846332147)) (node (lf 3293523) (lf 11408850980) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 846774590507466788) (lf 1335429)) (node (lf 57728185999369) (lf 12885426192) (lf 1098989367538188362) (lf 57728185999369)) (node (lf 133605092925651) (lf 9298276005921082507318) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576213) (lf 6936642379230459625480) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624254603) (lf 138549404860432) (lf 127554489745446) (lf 13624254603)) (node (lf 63225878470707) (lf 864791188308672536) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108004270018969750) (lf 891817738707189768) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980599027) (lf 8707745983091911983112) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 94568939651116) (lf 108864805060676) (lf 5838675991)) (node (lf 138001394393267) (lf 6862963506918730334248) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 516132) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 127552744914956) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564833) (lf 1116999922857476160) (lf 945857082992246840) (lf 1564833)) (node (lf 581699) (lf 1135001672419770412) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 891813887665029176) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 9932865556) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 1098979471933243428) (lf 4630585349)) (node (lf 58827831894059) (lf 981901273039798288) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132995624981) (lf 1135012667535769664) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 945830694041714696) (lf 16712130803) (lf 16712130803))) (node (node (lf 11610988677) (lf 119859854393368) (lf 1062940778773053478) (lf 11610988677)) (node (lf 65424633159703) (lf 7516831768) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885013) (lf 76972189581324) (lf 16711885013) (lf 16711885013)) (node (lf 70926889558125) (lf 1044909887320719368) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269787) (lf 12886237248) (lf 118760812511306) (lf 1269787)) (node (lf 33539064438813) (lf 136350717116456) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 909818390569893926) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 8707691942095406694412) (lf 3260685) (lf 3260685))) (node (node (lf 1319069) (lf 116561319690324) (lf 8560181066288524214332) (lf 1319069)) (node (lf 126458200121538) (lf 9298023799943902789678) (lf 126458200121538) (lf 126458200121538)) (node (lf 139104127639725) (lf 972885278027612228) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522881) (lf 7305793440084505690132) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 945864778902454308) (lf 4764803079)) (node (lf 24741897609229) (lf 774711497837576216) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 117655261069390) (lf 119311307530389) (lf 119311307530389)) (node (lf 113643749955258445950943288) (lf 103363220307976) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1204243) (lf 954870333855924252) (lf 7305793452179133595690) (lf 1204243)) (node (lf 9076653869361651826838) (lf 9150368772665060474908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 945832893937762316) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975724) (lf 801717702841630732) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51129505521677) (lf 878304194132918326) (lf 16375513180) (lf 51129505521677)) (node (lf 139101174472861) (lf 95669054717996) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577798375) (lf 12819251250) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 8707809035685718540300) (lf 3490073) (lf 3490073))) (node (node (lf 30239724216359) (lf 138549404860528) (lf 891820484533469252) (lf 30239724216359)) (node (lf 1663051) (lf 138550948364346) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 111057050501194) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260747) (lf 9002983966861419020308) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2751668233) (lf 1597456) (lf 118753430536228) (lf 2751668233)) (node (lf 1062952877763674252) (lf 1135001672419213336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426781003847) (lf 9298276023513268551766) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641107641) (lf 7748461248061741924360) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10182728842672787832836) (lf 954870334661230632) (lf 108863999754296) (lf 10182728842672787832836)) (node (lf 136901614297257) (lf 9297996768450533867548) (lf 136901614297257) (lf 136901614297257)) (node (lf 876645) (lf 860285395295158292) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 8707610877302113878028) (lf 2105591) (lf 2105591))) (node (node (lf 720662262378037388) (lf 954865386523361338) (lf 7305793459875714990136) (lf 720662262378037388)) (node (lf 1564847) (lf 9297978762848117375020) (lf 1564847) (lf 1564847)) (node (lf 136904835899561) (lf 15839256684) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 81370034765844) (lf 3309861) (lf 3309861))) (node (node (lf 127005875298439) (lf 954848888546885648) (lf 9003074065242245660740) (lf 127005875298439)) (node (lf 15906414733) (lf 138552693194836) (lf 15906414733) (lf 15906414733)) (node (lf 16577880243) (lf 1098997069152944216) (lf 16577880243) (lf 16577880243)) (node (lf 3424599) (lf 909820588183601188) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3260781) (lf 972875381952888868) (lf 1335431)) (node (lf 128104447402121) (lf 14630469648) (lf 1044950569250947154) (lf 128104447402121)) (node (lf 8929206034056162730178) (lf 864793390553235514) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461525) (lf 7969660047360073564168) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13624369291) (lf 1335320) (lf 8560118003799113007142) (lf 13624369291)) (node (lf 133603213631667) (lf 1135007169977434136) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882133) (lf 945860934235734024) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315739) (lf 7969885227341442498568) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 11678277678) (lf 13154091076) (lf 12282159239)) (node (lf 102816351084699) (lf 7895981175048344272936) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 107758515421220) (lf 1925283) (lf 1925283)) (node (lf 17249018049) (lf 7453286323483111211020) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237135) (lf 117658683621454) (lf 8707836081472738623544) (lf 1237135)) (node (lf 1630403) (lf 105564793733166) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 1062954527768805432) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359035) (lf 7231925398996240449556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 103360267517988) (lf 2483200005)) (node (lf 96218878664843) (lf 138546787516432) (lf 96218878664843) (lf 96218878664843)) (node (lf 51133264076869) (lf 9298113881832055013440) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 91268592222216) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 138551552344088) (lf 107763548586026) (lf 3154255887)) (node (lf 101717107957911) (lf 1135023662652096536) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 12818939916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 9003056017858387312648) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 1597518) (lf 134153975529546) (lf 10537361555)) (node (lf 68723839311917) (lf 9150404808059149271080) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443580645) (lf 1062940778773078054) (lf 16443580645) (lf 16443580645)) (node (lf 3440913) (lf 7748515293456293724172) (lf 3440913) (lf 3440913))) (node (node (lf 319523) (lf 981902379597906006) (lf 7969939299124273365052) (lf 319523)) (node (lf 5973270597) (lf 12214452278) (lf 5973270597) (lf 5973270597)) (node (lf 15906676909) (lf 1062957271447494724) (lf 15906676909) (lf 15906676909)) (node (lf 3260741) (lf 8560172037099036901396) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 1062958370958917668) (lf 11208302727)) (node (lf 59926403964941) (lf 92364211552280) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704738771141) (lf 1117012562409111630) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955257345633878072) (lf 115457848393736) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10134659219) (lf 1116999920441557020) (lf 8707755008982864412714) (lf 10134659219)) (node (lf 35737953558553) (lf 10469621788) (lf 35737953558553) (lf 35737953558553)) (node (lf 1567303803656110108) (lf 105012756447244) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1139548161054703804) (lf 891789696731217932) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 51131384569869) (lf 954863187500105782) (lf 8560136024794692288562) (lf 51131384569869)) (node (lf 1135012671898730652) (lf 100067101294636) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911015) (lf 13154902084) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 9002983962463372509196) (lf 3473693) (lf 3473693))) (node (node (lf 56628540203047) (lf 92361661284368) (lf 909834883042984004) (lf 56628540203047)) (node (lf 12175328519691862294538) (lf 119859653066816) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200706664) (lf 1098989372571549770) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3440975) (lf 11140382756) (lf 3440975) (lf 3440975)))) (node (node (node (lf 92368171745412) (lf 107214866432016) (lf 129749620588580) (lf 92368171745412)) (node (lf 11142328850567594852366) (lf 95662746484760) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151126) (lf 860268901815189512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136904835801273) (lf 8707691939896383438856) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10182981046450943836164) (lf 1116999921246863400) (lf 12348784696) (lf 10182981046450943836164)) (node (lf 136352328261814) (lf 864776897878818844) (lf 136352328261814) (lf 136352328261814)) (node (lf 942183) (lf 891817739512496148) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 7231889365801174908940) (lf 2056431) (lf 2056431))) (node (node (lf 846764701413179532) (lf 102265521045562) (lf 882806688208945208) (lf 846764701413179532)) (node (lf 96718788228421268288241696) (lf 7822284272944942678060) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117020816129425576) (lf 882810542271004722) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309863) (lf 91269397528596) (lf 3309863) (lf 3309863))) (node (node (lf 8486322021408760414342) (lf 1134992876326060048) (lf 8560235114981610897478) (lf 8486322021408760414342)) (node (lf 12322920488879339946054) (lf 16912449648) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9224480056519836713138) (lf 1099005860212703295) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3391835) (lf 11945787428) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p36893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef61cf83bc87770e7c1dd43b7873e0eda1dcc39f077110961d1842487170dc41c5438986e20e229a4c39f26914c5e0e39316a5df06d497752bd83924af294ac375252916ce0e285b2a6bf14fc311535da02a1144802475390861d4a9adc0e5021d4d6628a86228f07210c3c147fb901e1fea3cdc8430f354d5e03181a4a6ab050c0ba53538f8220e29a8c1b5071d4d3e3a58838a69b158c2ad8682a6971c2414481a4a69301ac2b283bca68f0324063802ca68b3e5c88781591e293f367e6842f089211147dc4fcd9f9a10f421c8fba9f9b3f3422891e0a6871a6c36d44238746108a9a0c13902c51d8e3dc8762a64b04f434a8407097d2cee34e8326952f4c948248f6f086e41321d7c049075d2106421884094b72a5c59d8a5d05c2296a59dc2ed05ce2cea54bc2ef05ca0bac54b533f8ab615ea99ec05f008e01e27e0cfc123da10c48f34fdb9fb647c421d9220967f1bdc37e86d6884717f42114a65967e299299dc141015a05d28e1cfb5238610ec8d84c0da24a3e7421d9148884703bc2114b4587421674292432986e60ca23c4c7ab0f112cfe5a282e905be2cfa5a2cb4505c63032532ca9d14ca0b74556533981ca109299bc019004201e299ad32f26614cce00e8078a663017c0ff532f8ac6157c384532d847a0c9a14cc1c305314cae1338ed4a6530e8c0728422a64f1a741945325a6463dcc2198f76a647113421d906ea6430e8c211531f873e15641dd5269838a156c0fd478ba4d21e2a98ec0bf05010cae1b9832aa6370dcc34e832aa633050c0bd53178b3a0284127429186ee0a4298ac371036a0e22989c28d2407174c2e88524a3d70704044823aa3ab480c8f583c923a91e1612f8784a4070f3c1e1920287231c841c853119f12395409590fca61f4c3c9888bbd05da2f1a988c2df05ce2f8a987ca9315060b84543530d8dfa1bd4344530b807a4c12984c1c1011e08ea983c6250be211a2982c533074d1e16299858b072a0704044803d04761e141d347c1901a1f023a5c80d0e954c0e177860ca603150c36a8622a5ff0e540ad928b25761f0c3a6c7ab0e993aee7558ebb08723a4a97ed2fd089e10dc75752fd9d5610f475d52fb8a26145435452538aca494a97cc53d0ab64b3297bc7010dfe1bf40f982d9033e0a4a0fac7010dfe07d4149438d86e21c840dc838ca5eb1c6c36e52f38e4206e41c752f18b9a0dbc05f827ea5df0d5c38d838ea5db17342d385daa5d71c3c1bf468b8a6200d434552658a624992974d2670edd4b9e2f3844901b203f414c87930e8d4b9696687170e114b8e334867b0e114b8604782388f27212c3c952df9f1a04ac88e52dda5ba14e429a91f6a5bb41442989052a5b74014103908ea5b303bc21342b986da0ae296bc39f00ca0ef296ac7ad25a7216c3c552d19ed6081c7bf475d90a61d72967c5dd24d21f72966c6990d2e1492965c5950ba907f60e281fca4a7071492952c986e21c7c17a8390a58f0dc41c852c58a7e19d42bd52c38d361b72960c04b01c200b295fc3730d4e1c2295ec5fd01de0a9a0bfc5ed0a4a18e4313417d82fa06440bf52ad8a0e4ab42d852bb88a2036407f52b98a5e0742345c1bd04c6074a343c68b0dee1a1a95bc81d0ee54ad63f9885b0e9d4ace10a923ca5631aec2d852af8a1e14241dd52ad9036212c40852ab8d76113c30752a9809201ea94bc1bd00764a5a953c5890b594a962c5825f0b594a8e05d816702da0692950c31903494a7e2d8929d8f7a207641e881ca53705c405d529982d60692949c6bd0c1d1e1694987848e571cac41b860ea52f09940e952958c8e048c16a47d18fa24a4e42587baa523056c055528f8fa2212c3b741cf807a070412b853b039d4a3600d801300f54a2e29b804108a20e9a944c5fb0d4e0aa2943c43d01b603fa942c53903a54a0e323812309294a0607f927f8eea1d264128748a4fb19843368708a4f7045c317813524f3197493bc757101e211a93ac463021549ce0ca819305221c0c16b527186da045431882bb0cba1e6442d883e82231a6c267410b822200540854083812a02ea040c08300220202937c57924db199c33c87088b67156c10e82c300ce07fa2d7c5b309ee16ba923c0e1020d1b862c485b081c3038406f81a4851f0ddc14746df8dbe1bd437047818392491a398c7310f011f2e40687caa4d71bcc2ee885924d3216c41347c590961f42392c7250f89499e4258784800b0014000858b0471499635e85b08fdb02ec01181068f8f1cac3f647278e4e1f1a3c3c72f0f0d498e2d8884d8fa2212c40d47d98e1a17723bec84d0ef90a2e1bb828a8e5f1cbc3ec526188c2497a3bdc84b0ef5497e1ce83aea4bb039422b810e8e8320b43a0525b823a04840165259823e046c016438f86e20e3a92bc145099d495605f80d2a4a701ac0ff5251869206d41c7438186d20e02315c0e3054d1896315850d0c49493e77d82652199493676a901304be3fba925c1c505060922924c2651e35491e07185f3054d49160c9819902f5490e0ca819b02f54906225843323353a7e1e083cf07963a7a91fc2bd05fd48f60de81cea477071428a829f040148e637d86f502860ca291bc06300ce069291ac04b021d3f3e216843f1f9d380e91a8e03006200d47614e03a46a384401d8e02a46b00cc01c803f1c0948ce133825d1df548c612e82631fdd) (ReplayFast.packedGroup 6 0x2f40c385dea74303cc098536b814e4ef297fc71527412f1e14582910ba2093a1c8c39117f92cde3a9873e8723288c1978391275a2f8a1c8d2ff15ce288c0d58b3706e20d2c1c88bd515260bcc1b58139178e2fb408a807309d603043b4874126d54ef605f823101a24bc4969873ca77709042cf53b986fe4ede9ba8134a76b496416b53b1818a100a9d6cae727161ecc41587b50fc61d0c38a81ad2761134e35384d2a7570ecc31a811909014bfe5fe8c0115ce2cdc9d68b6f06ca169c39081b9258e0b6c1798a93178e0db408a8a2303521c349d58bed030e01cc2e592ff01a54eb6600870d15ce0cbc9d68be3035a288c9c593b38f6a1ecc3a187e310564ec69b58bed0b964ebe0608403079217729d6cb370e4206e4963834705b60bcc5ea8a93178e0dac09c811514464eae0d48bed00e613ac06087650ea604d424d84f2a75302fc9d3c381270603429d2c5cd27414e8e11e828ea7434e2c9bb85da90af1b1c3b1c76310ad4e7e09e869506213c0e781826521c54e761288274a737017c0fe53978ab607f29c3d38307014dce0a284d0a697172c20053138276136434784c0966f2cdc197931326960d5c9c38be2a6970cbc5fe8b3726262b9c9b98be327161ecc41587b50e861c540d686ab2696288c2b880750bba176406a8587272b14d4132929727274adc2d8537395ce2cdc5fe931326960cbc1aa834b16de2f5409c8a230ae24e5c03a873d0e864e4c3cf882f0dc60c4412c85d8a6272cdc6009313272949c634892710b9a08c441392d30f3e4dcc13f5313865e4e1c5f1835314462dbc03a9313273306bc5495397944606ac03a936aa72b2b9c5fe8c010e1a2cdc511857100ea4e4e0d5936b17da1d0c2e5882f0bb94e460a686a709a14e3e07a8162a71b1c0c24b45df862208bc14745d98bbe1b9c2ec538b835a4e2638a8380a70f288c5fe8bed00ea06cc38a80c1270b0e0406993838e861ed29c0c15b1f314dfe29f857ea6fb20ac2ee537b8d3613429bcc5cb0766100a9bbc7b710611d763ae8750a6274c4c5fe8bed0ae2169c06093690bbd4dd63ab87b487a70ecc1e95373830e0c429b8c04526df4c9403e536d82761a3c20384bea6d7034c0608beca6d34be406953678fba1cf29b2c5cf05014d8e06992f90bb94d2e59b8a9300ee020471553358f8e1efa996c20f20211e263c4876ca65706d4963532580b601740d2531d801e1daa989c70d17f920660c78818a60b034497fc5db25f31d1441852ed803601e2975c37107214b9e06080d2a5c3401429b9014a57710e47c652b981de17f415452b18022007408752ab86ee4d2a951c04b25454a6e1bb9312a50b071499a527b83864b9a939c4a724f53f067e68fc0a4e31c34976525585ce49c2532c5312555296e29892b090c7139c992486184c64caa42fc36f263921761bb932c90b7296c5324859838a4be2429c36925d521461ca93049097010497f48438b1a4b8241ec19724e520b601f9284901f06f495c480d808a4a6a400c0412575072e0de81ca87070da41c1427f86de09fa11dc1c1047508e60e0823887c30e641f047b98366495215dc36d057507960df81e483c706fc0f1428186de0a021eec39907b90c3e1b5830e83a306f40e841cd837a07320e9c1bd03a50a6e0e1829a86ff0da41bf437d86d20df21bdc36906f50e9e1ca83a6881f0e6c20743b5872e0ed2205c39b0815104e1cd8412881b0e6c20644c189ce1302200c4eb08011d9e3dc87668f6f1ee43db47598f721d623a2c7b90e89063e407818e8ec3203c3b047e3901e1f8a3e7c80f10011d0e40787428f57203c3e74757901e1d5a3bcc7ab0ef11cee3d5873a8f2f1eac3cb400f901a003a404c80d10111ce640687388fdf20343f7482b905a20aa3f0c82d0fc11e3e416878e8fef210c3fb45eb90a617aa41bc85310a11ffe42987fe8f43214c3d0481590b62052396c85b0e591fce42d87f28fbb216c3ee479f90b61e7a3ccc85b0f3120964128836900f209440347a9904a1ea23cec8250f39201641e88048fab20f43ea4735907a1cd2408c84b10211c8e42587228fcf212c3f346f390c61bca419c85d0de5206643086f2902f217c379481590b21bca2f5c8330bd5141e40a85069027204c28348119022141a3b6c8190a0d1dae40b8506831f1dac0c747698ed2063a3b3c76d031d1d963b3818e8e5b1d940c7400f8e5a003a394c729001d1c8e391800e86230dac18844bf89ce12fa23fc4e908fd11f6274847c890313a424043ff89d60ffa201c4eb08050f6e1cc83da87bf0e641ef43d987320f62208c39b08213f3e2238fce96770dcc59d43af873a0eba1c8c1b907214cc60e29330968b071c5a2532786e64c9a99cc3a326714c262c6930883eb03240fa52d98bfa4b62945c39525154a5e29a9296a6c306dc27952af80c24aba944c1c9251149862a09260851b0ddc146429386ee0a4a124c1c7049109360e3824c8497071c12543e387420f8a315c1c90c550b4e1ba82d285af0dd416b42d986ea0b6220fc3a3083d0cb61b9832c864f0dcc193432586e60c920ffc1c503fd07ee0e281fa84030714100424f838e093a925c09924950a8e0e482a2854f072415344278746109a210c3a3084107e60e281f885a30dd416842d586ea0b52928c37324a10aae0e482aa854b072415242a983920aa2128c1c704a1)) (q (ReplayFast.packedGroup 6 0x432a8fc2a50546145400e82009aff0dcc1ba8dc129c235faa8ec09504a1546e04480a8aa331c041b9870706ea0ddc12995190a26167c100801b049154661b9837704a609641258d40aa2f144c100551586e60ddca89c59d01420942a88c035101d361ea588a649b0b179c2f28d8708a63612a87c76f039933ae01a803319d55436391876f03a1542e29c81d093cb279417089e6aa131fbc3bb5507801e1ddaa82c37506ee540e2b2806b04015406289801b040153fe29a81d3256e1b82a2ec08b28ba02aaa7ec08b29dd53ee24194f980c20ef2a7bc08f0b1a0f7aa7ac08b015553ce3e083a6a9e305443558360a9df1ddc39c80aa8c131dd44128608974f2e9c1738a7ca9db0dcc1ba94eb81de17f415554e9809e49822d5c81d0b55311e62382e71815539e1b98377299153961b9837727814c0e2f380d929ca0a643ca87930e9620d498180fca9cb0b8c17294e381fa4d3c30654e18be60a92a6fc33317ad537652d94db95ce02aaa6cc0890155535e011810ca9ab1aac31447358e6a1dca9fbc04f27ed534e33b82fea9a3150492f54cf8be2533629f8626a9972b7456d833515d1532604a8248a98f056c57054c581b614e4a61c03f01fa49fc0e854c189064ca2a5fc483297b15641de54bb8bd2037420754b9808e1174a5bc0e5021952d62a3845f075d4fde2a393f6a967074c30694b1904a1dd2a57c6ab02a20d7aa56c04f24bd52ae2a383aea953179c30654a78daa0d72a52c541075d528e2f89338a943528416e82e3150d528652c82df1655527e1ba837105f552761ba837700be07e2a4dc36b0d222052a4cc7990f59525e38a93a783664e9a20dc5150776106aa4ac1c7038a0a3220dc41b09314fae2fd93ea8d8f1a443635407805a4d1ca035493807e072aa48c6170c3e480aa47c28f052209040f58524a91b18bc2518654a91717342ee53ef818a4fbaa44c14d0d4e133aa43c7170c361a12a42c71d0d09520e38e9360a7074e0c1c154818e3217041a786dca8ff191416c547d8e3a13caa3dc353071d51ce17c9472a8f31de43b65477a25e0f0c890547584224042a39c71f258d215e19d8856a8e33954880821520011d7e415875ea58302540e392c0a8df18c41738656a8db129c92a546b85ce045431882baa8d33c5c1329010a8cf3c1c132900096ab15b45aa5465a01a453c1328f12a8c7048c24c546181da03a40d2407f809201faa2fc17b2632050412752ed80264bb2a2ec4d907bd516e1b98143034951660a1832aa76701cc9d9545783ce0a4aa2ac2571a31514e8018f0904ae42f2a28c331273f08c49cf544f82de0382a26c3110f421ebaa25c0952893164c1264bd586a22f52a23c3590b8202e413d544582864c9aa21c4650c4d51062f98626a81f06dc98c45838d2a503a2c0c5810a12160aa1fcf9702e63c52a1ec045017550ee20a8494a85f50bc0a482a2a873150c311543780aa0792a1ac28b033e0b62a19c073026950be95e942f054950c62cd824ea5130aa494485fd099d50be2fd84cea85b011c03d542b82360b42a14c0b9069a4c62a13c13f020605daa12c1692649508e07182a2a843048c24b541f884e11baa0ece67078644c25fec7dd0fe62ff4201541ba68e0a42a0cc3a3074213322efc5c50bbd505e37f8290a81f08c4978940f06214e662e5873d0e861f744179398a82b011c03d875d803a041a0b0c75d02c1504e38681ab0b4e029c9824a9395261f7a3f2c7670fc94d9e9b380d2a8230bcc96386f70df250123b1c76302c9503e3d0878c90af04e4348885702c91d963a98764a81b012c041540b8ec61b12a04c04b0175501e11f828ea807079c146828b0e06500aa02c1e70522500e0cf82d6a78f0d1c9e354018e761f0a394c7d50e514ffe38086dca7fb4c3c87953b7a76e0e0a9f6c37327d94fee023932500594fe63a987b107054fde232925ea7eb038c08653e58a16146c31353e1870205943b087b4a79f030406853c7a79e08f41c78191032a4f1a9d1c6ff27454f7e0ca838ea78704e49e153d7827e050401653c386764f0a9d9c11502694e6620183c50bb930060a2817a97fb1bbc2404be38ae201d49b14bd582864c6a5b7c6f70dfa1b72573c73b1045288e128827887234f5c5b7839125e62f8c5738a2327322ff49f093df0e2a0e449d983f527120cc419f8bd5279630029efc39125e62f8c0db93df1e114f5e57380b907224bcc5f18bfd14464e649eb93e4a7e708c485e53f18c7e1c229f7c5cf08014fb6350832927d717dc38453e98b9e09fa9f3c3cb220d4f9660093e38b8209ea9f0c71515ce06dc5118391014a4ecc1c093dfa6320cc45ea53dd80c201ea9edc59b04a14f66352832aa7af1c5457381b714460e449d9838126320cd45ea53d58e461dbc0e953d386821c3c1c053cd817e0342573d3cd15cd4f4615e828aa79f08f437a86f90656066c9d153cd94460e449e692f317c54f365fe81ab07221c549d99389067a0ccc1a08b6f17aa30042e093cb8d3a4f2638c86dca78f4e8c9e2c6ff06554f0e3488310a783164c12553bd8a8e497a9d6c3810d8e2fb641b87ae95271fdc240439197fa0e441978a9306ae2f8c511871503664eb2549ca23273230049de8bfd0b4e1c345f685cb0182176c4178a930e864efe03980d2a77b2ff4600870d07220cbc5b7835317c64eb69d993888bbf) (q (ReplayFast.packedGroup 6 0x33cc184837316c22a1407a80b915b536d63898659070636c63db88489b5b01149ee4da985361e5c3b64da18e260e0a5bec34116f9366e07f87490f7e0e9a64fc04b193d36562858d858a3618826bfc37306ea0dc45dd8bbd06662b6264fc17324b931fe25e84108e631b54137835c86cf1cc43e1408d811a346217ec77b03c5023614a808d0a7614e46bf408d9abe34cc63f8cf31aea023432594ed05fa114494587bf104a18342f28d6a811b53b4046843b08a20d9c6f6408d811a327c67dc04319d5327e67d82aa811b023417ec3671af502361b98375011a1784152408d86ea0dc417e82db008653b4101822103a202343ba8c9f104a0f0c6e28559098237a45328de2811b07443b787e701b602342f284e9081d358e653923c811b02340e8430384420dd41b8867f0605130629e857886cf0dcc1ba94e0811b179421e80db07360aac0df83670ede1ddc3ba87e70e9620942078411250e03f4306860f094e18bc08b868f09b204ec0d4870b0cba49cc42380550f9e063c391808d0981351621e85e5252534ce1b98375284534a60ef82371021341e0e88cfb840a356253dc2e105da29ea67cc37306ee5472675cca703a131fe1b98375284631fa656c4390c19328e030942c98ff328c6568cb319d60f3c63f4ceb86e60dd4151801d1963011403d4cad9946010c1558209101e1ddc3e0928b00860aac104880f29da0dcc1ba8cad29c237b2656c7770f8210ec1d34ca7a9e61dda651d4ed1b620e6c66682ab0a9e08240df837306ea0ddc1519423054a008c67d85e10a3600fc128880f1a8a1dbc408858b0b1a36f41f78dac99370dcc1bb85932a39325e132923c991f162c52d4c7b811612f41ef43eda56e16b2155cc9707e60fb41558d191a66080c10a8c9a87db0aac1f68c8f1a3214bc91e876f0eee1dcc3e28739103a31ec1f68c97191e3464155852f197e0f946b38d710dc21624a2e4c7b9aee0fc464b43ed87da325a3fcc2591a810fb61d28d191a661fe41f68c7a8ff334cc12987f91a32095c6a04c9ba93a322264bcd5f055634cca828c938782358a63dcd3304a61fe468c8cb904b231ea1f6c3f707da546463d4c8f9a3200ec0218cbf07e6357a641c12d01f90aae1558d7489f7017ca1642ab9a32320c699837506ee156c100801124d2080c10e821f2a0a325c155853b0a7214d463d81cb0eee13ec67d8c7f1a0e33e263dcd3304a61fe46af8d771a820fdc12b8cbe89f734cc641837506ee49a41558539191e14d429d84fb043e325c0de855b0402007402980112a0a1dbc3bb8d291962324c656872307ee0fac63d808b1935323e1ba837724d2087410f8ca7191d0aae1ba8d3306ee49a410f8c83192e080c15581d0992f00fc6758c7e85570aac6418d3306ea0ddc2ad8201002249a410e821f2a0a1ddc3a58d85192e31fc01f8ca29b2317c49904cff8a7e117c92f4cb181b2036ca9b8c8c994732c429f8c7f191e3644649925f0852117c22c8ca3193e04b467f4d91991e0efca994d859a665414a978d3319060aac3bb8ca706ea0ddc675855b04020044a828d299a0e37046da8da89a0f1d2c2a0925f1a0e0f1c6b14d079a5210a46fb8d0708b204a467f8de09a5310a422f84531a2637b40948cff81b603f2653c37506ee49a42ad820100220874a828d951b4214fca808d91078e497c22f8d9a8557320c1ba8d3306ee49a41018ca719d607446418ca70eee1f0467f8775104a0dd4699837724d208746948d910a820dd4699837724d20874a828d950ab6080400883c724be366c21482aa99ff34cca82928b078633fa694c775104a357c699837506ee156c10080110a82497c214860106ea34cc1bb9269043a1bec382837105561a1498742ab8a820dd469983770ab6080400e801106e6126c92f85790c9618342f082ab1b09329e6418d3306ea0ddc2ad8201002249a4101821f18fe00fc0e8876f0eee1dd43f3874b0f8220949458c930a8234a492f842908a6327c65385e501b64a1c30784d90821320e1ba8d3306ee49a4101821f1b8e320c29c8dcf24c2324ca9f81d10eee1f041d3844b194d49866e38c830a720dd4699837724d2080c01a81d1190600d46e78dc70a7234cc1ba83770ab6080400e80110eee1f046af9539074d373e6e38d3306ea0ddc2ad820100224984694c6fb0e0a0dd4699837724d2087430086850a8234862ad85789a3b1aeca7f4c839a660dd41bb855b04020044934821f2a0a348464195351a3a49841e38d289b8f0dd4699837724d2087c2ad82010022371c93095052a8a32c46e783c71bed551600e80112a871194086554186e60ddca984dc79b8e357aa9ec6732a7714fc2bc4dc786ea34cc1bb9269043e54146e3953b1961371e6e3953d1a65371e29f8d330ab654141e183cd2a5a371aa9fc043006e320aa9ec37506ee49a410f853f2a0a325c2ad83bf2a5a328aa9dc3c31b9d54e6214810c9b6b14fc1e3952d1b6954de1b9837529da0aac2f98decaa670dd41b88ca32a6632c2a9ac3c3190554ce339930eaa6309ec138859304a154be1e18d62aa5b19cc2bc550186ea0ddc934821d043e323ca8283c31b294c262c6878926111fe61b9837506ee092ca8082488fc31f843fc552b81ba1c8a93bd277026554a63df85e72a4f209430654a1a9422c9aa92c51b0c45548e2f880e508ba4c82a90c011003a) (ReplayFast.packedGroup 6 0x202abac55d077555ce03281a4aae307b416b5475842e51d296ac37b25aa217aab7c10d02ed55b622584511fb155ae06c928083c7153c0f155698556081c6445567833a55969f582a8916b06c409948b3916622d429249dd835a06cc0d889dcaac712f4a2e84e32ac320143f5555f95ba2f6c07a8a86a75f172c06087b50f661d0c3f1882b275e034aaaec5a70e1a176aaadc0c10b96100aaacc1b90e4213caaabc095049d555637c86ff0dad554e38b8680aaa300fc99a554f8bce0a6263fc0db18fd55363f3840eaa9705cc04a82692811552602f807aaa8f17cc3115281807e4a040e855458fe620fa694c4bd1a5231ea974c1bd105a4ba442147cb8f961ddaa9fd27f2a3154e60b994089907036c2188c82aa6f10f43065535803a0a9aa99d4b103a154be30d8364aa3300fc07e5511842a5442a8ac095049901fe02f807eaa1b0af4152550584b654060af80aaa9e71aec30354f186b2042aa76c023021d53562f2860ca803037414d52b3a80202aa3f2c52f25651dae297923c8e5f164c12744098e46102440844018fca1002006c4bd073231ec3eb872f0f8e1dac0068410a94f151492f54638b26170aa2ec4bd1971508e2f993e981c60aa266fc5f319bd4f8612f94d9280221429d6c65526fb210440b53358bca3784943527385de49ca96cc7d110a14a4e2c487eb0f8e1f543df83df00022142931c74d01f149862c484bd07b148162a3845f295947ae39587be9c03114c1d74c8f84be323a653c51b084d11e665387c288ef02842ce83e287fb17cc15443fb88f211dc1fe83fb103137de00d80ba9be720943034ded86260d726b1c0431ac537a616c82fe9bc7013c230810c9bc34d3c3074ddf818a4fa26edc7150b9606cc6e9c3831b9f4df43d94dc781ca10826e2c3a325b136f603083b89b3f1c649b04d998c5e045c38982ed07061ec43a987f7108204d424083c90cb9363e353814d0655362e1a0833b15413626387868f2759360e22c83ae9aab518422a93208fdf1d2c3f780fd094e103a6a8c05903c53536132882c9a53140c2084d138e921cda687c0db02b612f4a6c84110fce1cca683c313262d33e63f5880509bd33de40484e48f2b1fbc3ca4cf186260af41514ceb84c2074a674c69b0995339628a81fe8153022c0544cdf86260aa21eec08b0b120f7266dc58b04be47aa664c3c92409330e15e81fe99670af41534ca78e9a03f2646c40f0c1a11cc32584b8973b191ca3147f98116162493183dc8efb0d44a074771807600d47044303a66a0e9a11ac1d103ca1df43b841dd8eee1f040edc0430a760e9a0eccd19011a07642148d5f008614ec0ed81dd198632cc6648ce501b2074c3bb874b173a03fa0eecd5b0a76010c2148ca719f1076e6af81d91a32076c29d80430852329c29d80431a0e0aaa0edccbf1a32357c29d804303b210a404682ab03ba09bc66d8cf308e208d40ed8d8b060632341038cea846b09bc66d8d7b01b209bc15585e7046a08241038d75060632220eec4291aee077429d8043194e1fe40e94cdb86e60dc4a5341d983b2357a602c5390bce074414c88018f261dba11ac03f0a7208d40e841d99002346404681d9197d1cc69e9872d0f59076639881d8975f14fc2f88ba98ce6189a398ccf3089a35c214bc1ad27c107660ec81dd1a8108d61b983710eee1dd43a5882501fe53c430742338a76010c67b41dd84d2539a0ecc1d91aad076e1e783c1191a36b46c141d999e607640ee8d7a83b3036429d8043072a0aac0df837306ee179c653882d03a2094c5d481d903b6075c5d78233046a4c720eec53b00860dcc1b88ce903ba0e9c3e1877919be094c12c835d0daa343a0eec08f05560ddc66d873101b20a5c5d48ba30a76010c1ca81bf03ae0774a864ba986e60dd41bb8c05175208c45ba473186e60dc43988d8e99d333c429d80431a2633a46ed4d1386e60dc43984cf199b60fbc6bb42978a76010c1ca8253052d33a612c8cf09973037465c4cdf8a76010c0e94cdb84b2333214bc1d3052e1dba666c53b198f010c6784cb98bd21042400c8011ab52eee2a18628852f0aac0df837306ea0ddc5e08bcf17460a5c69448019a3202340cb819d177633346618cb302ea010c29d8ce503a61dbc3bb87790e9620025cec15d19bd200606c8395055635fc1578cc71a2620045ce830919b632e25cec395055606fc1b98377173a077439180852a81336e15581bf06e60ddc1b8829706662e7c0ef81dd0eda1c8c2c2808504a120061ba837115c220042238ce929a6336a689c37306e22d845b1833315993396129825504c632e4a728ce4977734640468bbb1abd0bc615782f099f3074c129825529ce350267bc25319e3329c0e94bbb97760dcc1b88bcf17b60cc41998b6701722b825ddcbbb19ee11346c44c9b8b1616c25ddc2ab06e60dd41b88dbd19e210ec228844d088e326c1578bbb177a35fc19880b916bd326e64d853b0086355467c826303a61dcc40e8d129a870cd45b14c9b9936353267cce011b3e37a46f98d510be219dc6a18cf89a2716246894d559a9a545467c8ddf1ba63664285851b1a9719dc3134d438a16189a689c5b10d56344c6aa8d431a96370633b86249a2716c43558cf90a16146c3148d7a99e314ec0218cf129ce326c67c82531a1e1614285851b03a61dcc40e92650b6253546894dbd84aa)))) (q (q (ReplayFast.packedGroup 6 0x11b293bc2e724ed5ac6adc865aad5f165c12556ad89462a3293bc70b035212b407a860524ed5aae07a8b2e92b322ac1738958ad5321ec1738868a86b071c0e281c92869214e2aa857c8ec3145428d85d4830b03d40d8834109b6214c3d887b50ea61d840c256a7aaea126293bc1150c6249dab52cacd06662d8208fc2d505a6047c0fe56a382960932b50c6ff0e060a7cb4dd69b05b14b2e2ae92ca871f06441c7569f896a5082b4ec51d0ba95a6e0cc832cad3315b432e56978096041ab4ac58f0b855a4e0e281c905a506160c28132a6db13a49b6868f0ffe20cab48c5550af55a3e2aa8578acbb129c0d7965cacff12c4b3f568b8e16181432c4fc582465a2c5ce4fbb94de12745384e1f9f763f141e18e1ead1b06e4a394b91ad1a29d42558b90ad1b12bc2548a6eaceb59d4b22568b8bfa0b62b44c2f704455a1e259967ead0b1ccc055568383ce089ab40c1e705ee08aab3fc4172cfb12542488121077550461d1839f0921246e0e483a30bfa149241ec2f32822079c41e49199232246c292567b8fc64de2ae1c2e12b8559e6b3c84a3093a2e42b3ccb8d09522e4ab3bd05d0786413ab3ac62f0fe620fc32e567381822a4a591c56d16455946b288a68ace3496c24b465f8be2189a32dc65f0dca196a8fdce9b23f60f3c8e8566f828a1092b36c0cb0349592624b9649092159ae04c824cacd30314549c1191525473e8dc91cf078246c2b33c1172771599619f82ed10a52a4e1d986351525598e06d9280acc356b4113565f844a5524116565d80e61eaa93bd2770cb1596e011801d0195596609182d8acaf0c4c1525655823211faae8d5d1178d594e57280f517e9594656680f516cd593e0f382248ea32b6407a8bc08d871c2c3a88757106e211c36186eb0cb156ee2b695baac9b06442674a939526100ab25c2ed05be305295ac11717f11eae08b9645256a04d21e9c7110ada128c2eb87ab07a5592608e8424aadf008c0a0956eac8b12bc08b9644ac8f13442658149264159161d996438c5e12020b0c1a902c204cab20c22703ce0bfc11651d58312100a748d1d51d2158fe2b69627895e589ab1ec3cf07924112aebd5d7034958ee0708124ac731c1c38182d9063e0692b1bc63105ce1972b1ac0eb034958ce2528b92ac33586411356318aa60ed2b17c14d028e1092b16c5e514c958ae09182d6ac5312d434456278e224952b12c04303a1588e024954885fb0bf43b75621ab12587e00e807a8f571eac417561d9ece383c1e48f4e9d7b3af48f983c32419586e37f86f906a21b722d5c5ab0ee5001640d882324ce1de4002923c9aa3154c6a8561983ce0bfab0bc0eb2bcd58560d6834110a5584ea308424aa3700eca8d87358e6a48f2af0c67f2bc15846af584d0ac1f19fc2c0528fa51e0f7ab06c03f2479582e2589360ac1355ec1fc4185830a058ab03c62f022e01cc2b69498ac0b56740855603abba4aaab00c4b12ab157fe2288cccabfb0eec064828aabf701acaba55f980ce07fa55dc4a309522aea9dcc1b1277157de04995deabeb4ae416c55f380ba1262af8c349287957be0a6832cabdb01ac0fe55dd80ce577293cc63124f24ecaae8c0c72ba151ae38981b128d53a7e0d8837f1b621972748ceb31d3e3a42aebc19b2bae0a2a75fcea71d7e0f0474c55eb829a05141b155e980d2122c1de55e7862a0aa2af2c0731d753f767df956d1fb9578e31881151031578633b85489bef00446fb55d9a04e576471755df82d602ea3f6c04b0fd9577616181fea097412caee8e31077e38caaeec3c7079a4112aedc6770609412e71c904b07864162a4cc3b307a612043f987cca8d751aca4c837eabb30f0c81455d397220bb45bf4b1baba62c6aaddc7112b75575e18c809d178d575618c824eaba70ecc58f55d1812a0a2aae7c34b05512c8e2b98b22ab9b0e445b182ed14d1572e0b9810aa3b70f241e791da8fdb05cc3f655c9804602eaae3d461084d57160f382d6ab8718c432e55c180c24c7aadfc2ef14d94df69be865cab7b142c28485d4ab7718c42eb865d2b73210441455b797c20e44adac2ed152156ce14285d4ab6315b41c855a7ab4e2c8aad7c0e7054d56b603083ba8537179c06c829aab5710a431255a9878240eaad3c56d1649569607f95a3801602aaad0c0d92a9d54d615e95351985567e00d824ca66b10f499a559d896e51f2984c3992611501ea4a9406a91f480ca4752d583664b52a82c0892a0953ce29894f29b33128c6cc549da8d245629d9c1af27654e9638a93a4a4e30ce493853a983664ea2942d49d250955e62aa9578aacf03acab34c978076325aacdc03f03a131fe21b8c7e9a9b06f46a65599807a0e9aacbc5330dc156560d993cca6db135c9b6423984be08e2ac3c21f2b0d55c608f95708fcb00d43f24d838a8e360a3b8c0430ee1564e22b94c0a9031a74a4053d3835a4f4a985c3952615210e0e08842905b06f4416544b84da512aa51c45d2945564625b9482ab1f0d741b281430659331e29d844d198d554621e9550847302242c58238ab1b2f1c124558b81c2043aac4c047021950863239420ab0f14fc339933eab0b15542ab870885e30814178547b836a51ea15cc6310571560e04a8091051d560628b850f0af155fe03483b8aafb06640c981768837007408e841aaaf716541f155798b1e14f429255778442) (q (ReplayFast.packedGroup 6 0x1b7a11ac2df04695dce2c885c2aee302e40be4277814a09da9f7cddf27de1f8c3c841018a7610ec06d94c281f7040400180faaedf2fd45ed8a1b1bb62f9abb6c5590af95dae29e85130b224b8c2bd5507aa0e072abb4c21d2c1d54b62aa952caecf056c0af8f8aa7034e0478b5765866a2c3abb1d153225a0f0488f4d458a623512ad9c5972b655d5629d9754ae531684b9449f5835e27d27e2c6471f894ec62e793b0883718fc20d4c978a6a325ab15c69b26e557ce323962aabdb1594af6544586a25112204c39b08110fee27583fa880313ac2004da9838636a23f7c0db0fdd493e79a8f2b07823ca2926d10121ea0f0487b523380c257ca79dd7190ca2194c8ad4edb9db63cea7f8d24d2eae493c12b8f189dff15542a0857c9dfb4cb422284471f391e0e3c1826504be3fca3c1ceff04b23b7210cc2190f061ec276dd2331fe23b6c12c8efc9fe309947f857618aaa17527e9cfc11f9a111c2168fd2aebf1574ad657478332133a95dc4dd0f7b20143de4c0dae8e4aec60650e3a1c63e742258f8ca1c7113c22691249e073c0c87147898b1a1e244214b7b96f65c7aad9c55f2b6543462c4858b21a13eee7dd84a509562e32baece07079a3c2abadca6f094a2e32baccb1914ae0bb45925757a49a09649274ff184be099c7f84ff99cce08548094f039e063fe412f8ee4a1c7438c7ae825720f54dde2ae85d4a63b2dec9c44e0da20243d41e78e54826b01dc09a4e0b9c160f04706520f879e0f0c9074d99836236625bdd3772e392b3e5bf8acf06662dea757c44b08663aba7feced51ed6056c8074fe180b24c727bbd06f1eee10f48404fafa0d6210c7fe4e498a6e421271fcfa31f5e10e47d24e29842238fa107c53922b908361078e411c7a38a41068e2e9c83390410982051c9139067208e7c841f083c10b820b04223fb2107d09f1fc2083c819509f842a081c84f57558a6614b484151f38a5e14d429d91f2aea7157c0fe5751a2ba11447cd4e4184123902970d2e10a7214ec892574fae9e114421d919aae9f461421e917a9c4f5d3c70c8e1d0872389aba7d74f08a210ec757574f9d3210f47475293a52632e2ba6c5e70c1d5d2e8638259229d5d168a884511f294cb6892911d08923e3284bd0971cca5d147155097a12e4cb47ef5097842a081c84b57499cca084c7155747981a10f4228911aae8b08541048e3eae87179430757419cce392e71582591c955cfe7309095040e4032b9ed12b223a0f0c730573ba25639841e4914cae731554b9bc53d0af95cd68908ccd202151dea3b8e651cb60f0472c5477a8ee0f241e791169e0709647815733850a5af27bacf75025240bab98d5752e460074212572f84ca4e4a740c5fd1d01531621e94c4ae5b14d40e8572b807e53fab94c53325b95c8687a90f707863952a0ed41d224548c6b909043a08644bc1df9120a0870f141e591169b9f410c6e750d59cca0f3489050cba022432c12c9158a19b42fc12c9004a183401c12c90c0a08748c486682552025373e85e911304b2400a529c7151b9e4e2a523ca4714a53cee79d90d504ae410a6d8c7131b620e0ab93d4610841291e1768a46ae4b15b42ee57238e061574b3e96dcae4344ac8a683c12239554629c815b2aa15c7e38a8382ade73c5c3278f1a92b35bcc1768958980b0364602571d8e2a176a95dd2bb1f255c6e0d88130ae3343f48a6864f22a13d361e18f4cae2f4ddc9c4551b84ae546ab51cb3b2d464c9a576c68f0276136425f4a5395da0b7c5294c2b81ca17fa588cb11066a0d0457a4b1196220ccc61557158a86551ab89c35925855c4600e814eae1f0d5413d4db19b62196ab86c4af27655c2e9468226ae13071c1385707a5722e72b82c05903c95c0e17992eaa71f136c9c75701832613cab7fc22d0586089a4fac1b1035227d2b18c2db25d54d5e1aa92f2a5eb0d5497a45bd8b7a1492632c70718ca4d5c10052f58b824bd2740c0ef084928be74083c3230928a61c88a1705da278a513c5f108aa189a4f6c0592c6127964f689e505da0b9c51349ed945e27b416f8a28adfb28941a089f0adf7162495656f981ca119ab7bd2b9284611a2b7ad63905fd50062f39400948f292c1708a46ade7256417088a4abcf1c1c38182d9034a579cb78c7072c6b039cb1a56ef8e2a0dfab76c2d504360b62b75d6d30baa157c11256e98a32147c2ea56e78e260dfab67c6270dad5b362f982a6ac975b3c5f04a9b95360b845554c47ac96311a74fc7131d3d319603396cc8833106424a4c138c5e18c46094abda61e43f255dcabb094a12bc2558c6495772aec55e849d15855b962cb8250adc748fc11356e18a7e5a3ab6fc5412d1d5b762ae83b680db007c00d801103da496403656dbad9a089a57fcc4915fe0cec60f56d9a0b238e41e49078ace35044b38493b92760e4417688a088db17cc23656d7838e09d2b6ac53d2d1d5b4e38386ff0df25614b47850b0ba95b463178bc2ad9f2b941998bd2ad3b145cb4e56cd8e0e1bfc37c96b8a41747c491683c124155b2e2b68eb72d93481c1e191eead8f024c04881a4ad8b013405d55d78e0e0a1414395d6ad871c1cb57966b25415b06008801301955afe03283baa3ab18bc1d991d509015af62cb824cad7702740d256b9a65e0802b5bc5550abe08aab5ac46908e217c431156b388ce0394083446d9236) (ReplayFast.packedGroup 6 0x4144294904eb12b184c30c8524a62b0d4c98a58938ac218ec1de58918a260f8ac47c63b092962362c9988cb10f146cc4347ef88621fbac46c72f04960264148588b9dd2056c7bc5889a5724a52500c11517792186430901304c23c624f0d889140201dc4f0588980ea01cc52b56598c8e5962c43c2412535621638c84f2a1b7436c9a458838a2a14342bc588183fe49a4031828eb0ff473422891aca70f06cc19e80a7270d5a6631784a32d314e2e199938ab0fb0b9c25795bab0f70b7c5bd416582720cec0b25707ae0e4a52c3cc013008a4e72983d3070c4554060459500b02f112cacc554fb02e48f26bfc2af1afd07863c981bf0bce0364408872303c2553a2bfc5150a1a15fac3bc4290216438ac3ac1230c8e4a54c39c2d903ce0c12a71c5e501b6538ac38c0e1021933ae29c8ceab003087cb6a82908303311c56240d5808e6002067c0cf03020352c37c7110f621ecc420882b2f8f5f1c32e476786da04543b342978e1e04ec26c8296b0db0304a4b586b8d3a1c643be835107ea1b72c34c1b326cf03049b3955aa89b0ccc9c5813928995ff61aa97fcb0cf01aca1058659cd2456c1e79124b0c7142428a8628ac275f94b0958618492617e04c96bab0bb08141038e549c5338a484552c5ab0a4b12c2dc63d0d114dae0d5936a9c7f5d3c71f58599d022e72c2bc391127e59144a3429981ba0a62400c0dd10020a62c2ac5cb1525614e2ba85770a4958eeb1d81a4b0a314642888578b09f099c76c51958a7614bc8c04e498a5a39227d3d17d232a10ec7d3457b8a3214442bd584d8a26142c2bc50dba506494a7a2c63d05a91e0e3c190db20a2095c7a243ed8a6a0fb464b584b8046004c083584984d65392b34c5cf2cd1611e2db86d8aecf5d9c762815d1e1161160e080890e453f860df8fe080ff087c03f55338a7254ccba158438c36554ac20c0db087a10462f2841085fb0bf491e583f828a06dc0bc486389aa218ac1ec073026160ee25b84f28fff0d2c99346e583264b1a25fc63b092111fe37286e3080e11fc25f87f58ffe1fd2c1cc61d0c2a1492c1bc3770ba61c22c1ac559076d1d8e3b186c497db1b145f696e6b06705343538328a8171564a7c538f89b6502c9c758319b7e52d4657527985ce49e2269c14d09a560be34f86a30a4960b6bf2841eb05713ac27384b1189953b600994ecb053155c31f8524b04f01249ee5825809e116c92f5823889637bac10d80d303f056c3eb981d900e137ac0dc04d24bd163627584e7011e16341f05803b022600cc0958198c761a02c0bc58b2725603627584e73019604e2739812b02b139c27485e50815558627384e90bca10d4c0a95610815605627386bb086a1372c09c6bb09b9604627584e70b120f62c07c2132b35603604583dab017056c67c9806b013056c26f580789ce13a406d840cb00b0f6cc01c7c510056006072802cafff064c24942998bd20a62bfec71b07155fee2c483de8f1307043c457f986ea18f438457f583aa0a4293cc4af24f149ce0d7807124e55fce2579636af7b1c54bde406b80d65fd2b3bc63b0d05436691b82009c9b435c86c83c91c9958f6bf9963d2ced5fde501807314b15fd62b283baafe738f471883c11c655fc603b807513c55fbe3218496ad5b12bcb565431863650c2beed7dd05195fb69f582a4afd70efc72d54b38a7252cabf4c95312865f9e3028390afcb17e42fa8708afc718fc38485f909315f8621a9048afbf10e483757dd818e093abedc55b03fd5f662f785ed0e115f5e10d8080afab087499f57d38d3a0cb2be8c1b3067e0e029b2c103020a4d1a062c0c526c9075e2e781d710bd4fe631c86370a494be638a87b925f2522a9d9c38303121ec43a994328b7b06cc16f93f9276516de2db85bc8bb7172c2ed538383664e0abe7c32f25e54d8e0d980c10e2a172c9b157cd8c5e129c32e55f58c7a12d409195f509295f2e31d84b30d014e0e9c180d2ac87045c2539642a86706bca195375a6ea5c7abe4c7170dad5f1e37785dcaf8b184caa957c382ee02940ec57c1891e01a41de57bf8c76125abdec5cd017e2f8abddc04d29a15ee6284850d2cfa5924212801d07755ede86a8e61229a0f3c88e57b5a2a2455c21f9124a1ab43541e883cb1cb15ece1db96dd2f63158438457afab0a15e2b67c50b0a365b3abd6d7850b015eae2ad8222a31f1c84a3d4a2f945e463abd4c3c322495e9e87f91030d764412bd2c4a32f0d5e8e9a496dd05214896219844b24495b3e34c96ceaf435254016934700be0a42bcfc56d16695e760d9931cad6315b4b589724af370e841ce83f8af33142492f577b83660e02a46c56d0b9a5deca46579783661c549d783808f171734140878b2e49486690c922d097a4892b92c7112e495e5620383b323f95e4e2e183f8af0f172c388856d0bba20a441787f72f0d5e4601f81d124fe03dabc7c1b31b615e368f7843723c95e2e28a8626af1314fc2bc851529995e1e3f191d49b0b150c6c285c2af0b348411157838a2a15e2ba2c5590af14cb63de84e49dfb3bf4ba2932c87a7172c1e95387a70e0352bc0c5152d7d438e871911f22ae11447cb577f889a446abbec5090a26170abbdd5b90bb959ce2e596729a8713543028fda96c32d846a18b709aeb447c1e78e629927357c6498d74aef3447c8a1843b1f2d5dde1ac97758b82))) (q (ReplayFast.packedGroup 6 0x23d61d083a311e94d0619d9340a1a70e7c1d1895d173a2682437c39f074621ba4e4c39f0746045c08a89c8936318c44e448f78ada25aa46dc9bf173a259a1c9c49b073e0e8c1c984930326504437b84f28ec710c48f144a18b964c721c9c49b0a42143c28e8517072622cc2508d9f290623dc4e284ad1361128624d802b073a00641d187630726236c28e85170a1e1484459802b073a00641d189b1021203d47e78fbd093f10ac7dc43938936127c1c990d2893f126cc698d9f11ee1284458849f117912862509624b1a7126ca4158d18e1e4e0ac67c3b32761633613d8275068e0942c64c7150bb9434e252849d116140de2e689a69e7340dc86982571e715d2e9758882ac4b129c4dc4cadae964032181c0430a760c0ca2e47978a76589214cc5370bce0a643cb883b195962fe31e82d2b16b1dec91c492982c224a2c54c1430649471e8d983c1238d104e27484e708250bc632582f0a7ab06f401d808b27a951e60de85350b1251e40e957e9aeae5e6e010801900f5358e29d8d62a9bf62a4a6f5793873a0e8c23357878a42143c31195910c510e2e38f838aaeaf0e741cf973cae0b14ec91e55df8b9626a29c7c6fd0dea1a1299bc715110e21a42e581b11ba548e62a997049faf3f5c21d921c939325bc5ce89c8a40f02947e9c5a12ead350e24d8fd2932f14842878623003200ac083839d074611ba4c8c1a912a65fa49c78942931b0d2491c4989835e01c40694903858a07fa47fc1b528e523f627588ae91f71c0c14648f5916e134c45448e7849e3fc2437c87b173a22320b0c88302c2221c449886f112a560415c88892ab212c424d978711190ae6449856d110e172c275839f074612a445583b3111a2e7443d863106da15b43888021073a00641cf83a107465aa4434807b2b765fcc08a96cb107e1e6440a82b90d1a1ac414a84cb11320e3c447869510fd22ae1ce839f0746481c8ec843323fd21be44988870a1e145c1cf81b92ab212d4a39888d266e21a4437857d076601dc2b88ea282c3220c0b092ef115606d4290850f073a0e8c47394730c4611bc979850f0a3a0e741d0835311e9239e8c798bd0a1e14741ce83a10b86239c1fc8521004e147400c92f30692577c354898c91cf143c28e85c307420e8c47e890311f6239c2d3913d228e12f48aa48f78a42143c1ce83a30c46119a47ac1732f2523c64ec8989135a27444ed88bf12de172c388836b027a13ac0608695035e578a455c8ab0a1e147497785c311ea62f4290839d074218a497988f102e60fe247ac60100560e7400c810d21c6250a478c39d07420e8c871913f22ae452425e89b2915702e41a998b482c30584441439380560e7400c83a30ec505864558027003202ec462816103564f1c12980a504fa148401580210a1e14741c9839d0a2e0e7c979955904d20d5403e857d132e053c354898d11ea23c447e890311f6059447b4161a78e094c05285210056143c1ce83a3107a4bcc975968d2ab20cbc13483552d2e0b6c311849b132e11bc499813911fe22fc0b0896e91ff04e41ce83a308de06ac13e839311fe05844ae896b02ca258247fc39d074611bc45b88bd1a862a2a0b0c11502c203d44a148ab9156264447548f791ee136425b96cb11fd5776287851d0b8550661ce839f28ed26464c8979b11561484015850f004e14742e193c725e609ac4cb86a9029e2636010850f0a2e006497581b90e4201f42be909703fe57744c6499787420e8ca0c84cb03361bfc147456f8e2215bc93949959dc612f47704991af361704c6288c5120e029c1d083a31e1e3c5478884bd1295263616292aa91570e741d088ab07f226342e08952931b00ac287851d00325e6c2e18107131a23121c7c71b06960e3c993498d931a029c483498d873a0e8c78a8f111e165d9c21986d508de250a455c39d0d561484015850f00320e8cb4681070c4611bcbf491571156235ec5f88d69157136c4a1485782e611ba3b1c10708d1059619d81390d220dac38685cb018213ac26d816510ae1d8c3ad85a50f3e1f7440a860327864d2caad85510f11220e441898d00e622aa4c6c883132a26342e580c13192034c39e87430fba20bc9bc97251322265cc65c63b096a5042363c33b0d8d63260d788aab18f12f475658c587420e8c67458c38332064c0bc51fd873a0e8c7e391e3087a3ef27e3c39f074648a41e091fd08763f1a914d21f08763f6290dd21b23d210e491458c181720fe2c5fc89b00420e7400c886d00f601cc75598bf1d2610ec71058bf886e10cc70c4eab873a0e8c70e8eab089a3a3ac5ec145283162ee1ce839f23de3a4cc5cc3c923ad4d46458839f0746045408b98b6a47348e49a858b792c22e744d858b580560064086817cb1670ff495c80eb022162c617a863d05aa064c96458af8c7a0b4c9a6811eb15b12c4c4258ab8bf2107ac54c3412995537ea6f94cab14f0bbc1758aaeb14b1a6cc218424b14755d414844c38e12130caf5d7e508494beeaf5831d25f56286a8983f8a6ab0d349aa54f98ac2191ca7c589f8b360c6c128589d8b1e16443845765ad8e59b2b29c5bf0b721492614d65315212bfe31e948695e72bfcbb28af3068230a2bb2c3332ec954962859524b13750c41c38708b1332f1454882df17c1625e08e988eaeab17c421244198c7610628f9c7030df21a22828d1f32eaa) (q (ReplayFast.packedGroup 6 0x22c445488f50eae042444d958109ae01ec7e398ba880321b4010801900f61d941cf83a3173a1814c628401004e00ac287958112c221a43ab81090fe603d443989cd1126135c0398e2090e70e741cf856d2d9610cc7df4869857210044c0886910fd1d9630282b90802009c01080192b0201ec3b2986b12f2260443f88a910d301cc483476590da008400c807b2b020e7c1d18b9d05721004013802b073a04243f98765116223d445d84d72d951fce01580190212235a3b2c961073a0e7c1d18eab01ea3f0c1e18fb88eaf1a7438c8351288a510436d46058c0a10041cf83a310da2e7445f89d912de24ac44c46058eae0ae43f984db10d221cc3028765057210041cf83a3139a21b42e58b9d11ea61f44b348738eae13543f946058fe61d5c26a86b109b61004302870b0eca13ac290850f004e188415c83932b0221a444689cd0b9615b46ff93ac90d30e841d184d3317a23323f9c3a30eae100430285210a1e009c310802b073a00640868fda8ecb1d5c290850f004e188415c840107420e8c4d39581135a25d42b6860509a648644d24757804e2674200802713761c2c1d183a1057225e426989b30d1e009c3ab83a307420ae44bc84d31366139c455840111a626da3abc36906de24a232cc7bb251514761ce83a322ae450c21c911e86ff1bf436d42b9804e0e7c1d1886d173a0ae44b088b085731d943f9839f074621b45ce85210a3a0c1cc5e86a9080221cc385869106d618141bf816111060dc439095810572221cb4e87090c5a58c41c98659108e20fc3ab8815031650cc47e437f8d220de419a895906fe06cc0d8886886ff1814385839306fe2fb43d884d510822234b4547f38fe62312443c8bd206e249a431c94f0b9624fa3fac8df0fea218a439c39f074621cc5ce886c90e71d943f988e3317a0c1c47888988fe710043b28873110e1fcc38889d8910f0e841d1868d0d2a132c4e847f38eca21cc4d6876510e627643b28873113213ac200876510e61fcc1b585cb027206ac0608819139222fa439c33b08021d9438586910272009c4c888a08ecb63141b58401004e223c2738695027a221c3b28873115622244db81ab01821c442e59351103121ce447876509ae56040a880270a42143c31388948ecb1d94436c0270726008400c84b912751d961b5888f0d2a221cac0813d09ce10040108019073e0e8c2398b9d00f622944b088730eca23dc43649618802009c44489b712c224ae388856d24f121ce010801900f60dac1c9876510e6224c15c886f2d5215b4441863106623a7a3b2c0c1035e01cc483896b022a0b9c3b2970c920f0e741cf83a30ada5b2c74a84331d5923de1ce83a10b826302452c4e7080222ec452871111a7172c2b6926a910f23dc200802711a6221c6cf84b9115e269c23987110ada49e486948f7911e10040138021073a0e7c4ce84d7134e56042b696cb23de50b47e348db85da22de0d8971e91571004013839f0746236a447c401139a1c4401389b3073e0e8c4479581134a15b445583b3137e2e744b39279116d237e203965491b718bc31898b6917b172c2e7892a911b0e7c1d1862f0c62236a200c027137214842879581080218844ed888d139e62f446f84db112b00ac1ce8019073e482c08491fc911b10044ed85210a1e009c3109581137200841ce839f0746135445e920b23fa50b4af28894880326a4c62958113aa577c0108019073e0e8c200807b12da2e748fd4401917a00841ce8019073e225403d807308021d3e7498ea107823ada200c895035e030408a836d318a273c273802713720e4c26b88df30d6261409e84010e5a12f43a793a11d55009e44689a9111a225445e8027318a273c0108019073e0e8438c8997138a01ec03983b331aa3a6a459c07310f519661c986590cb618c447b488d8a3a145c48380270a1e148438c89971166270c2b6979b004e1c644cb9581318a0e8444698c700e63aa24cbc39f074612c4bff84f2920f241c450493b80f65d5a492c36b06de2492483c8772c4a24fa45ac71129191fce1cf83a30c5e26c2013c953004e1484287862311421fcc441802b073a00641d1918f1db51fce1c882ed07265fa4290850f0c4612c445a874f0fe6615a013c5210a1e188c01388831276241c1c888a1036259943d88753116b0e4c1ce83a32f2611bc25880f3128e045c45a48a58a42143c28e8517073e0e8c317863111662e744524027804e265a76dc10708dd24ce177839090af42ec80082571e0d009e28780270a3a0de40b0824d0a42188c49988572bba3fc44834857873a0e8c42b493386f2058449980a5120e0e4445089210e1621dc0d780bf129e17342d39304926724cc013851d06f2058412695dd1db6241a499c0270a3a0cbcc6c8161110609344838339068624cc46294590dea4942c6cc33f120d03160ea80c4b1af1cf406658d389d2139c4df51ff915e045c4d051fb873a0e7c1d191fb318e0eccc6998d531ae01cc44991ff1129635e1ce839f074622f445d91ff8ada5b2c25e91feb1ab0e7c1d18ea1097a3a72c69c393111e273445b9607139d631e290850f0a3a0e7428b839f074622cc4e2888d138626fc039856d318e5b2a8fdc5210a1e147428b83a123f60ecc45989c5111a270c039856d1d5147ee1ce839f074247eab12c073035e0e4c3d582db05da5d2aa08c2ed2c29) (ReplayFast.packedGroup 6 0x9de3d9882b0f6a1d0c08c81c72e3a09dcaca42b78f5a4b4c3da836f017e06cc42f82b7031d231648288bf838e22f613983f52e1122ee0e481c505ee62fa459c1c921cd22c601e94d8915307240e288a8915f0be41c548ab836a300213bc5a104ed22a617a98be914302ec4524891814a228240cc6f927bd0ad60e2909685670c3415982b51031222ebe9835a910b18b416c48798e1e5f42435c0c12705219e440887d066621aa010c1b30e2a008242ac56d14a5213e42788c10666242a427c331067a232a398d65909711b1e2579606894324344cc833912e111fe0cf829288f7564418241658366128208cc91f038a071ca4a828b0e0650d408c8165003e55d437f9373033e02f437c85230052144400b93611152109492f88af00f612e4a3b8511038a14642be867f04450596a4a8703286a071c0e2828b032a066c05e86f90052005c1f4936102ee22a40864119923e52543819435038e07141458195033602f437f86f90a4600a400f8511004a147c00b88ab02320f8c26784f32642120c1f284b52d1e1cc208cc91f292a07140e3828b017a065438194351156067c0cd86ff0df2148c014801f09e6134424d8425115e0464442889110f261544454119923e525437c81c7038a0a2c0ca801f0dfe066caba84f30936134405e8703286a22ac0e4832d0b8a0594274847b03561b1c4ad899b12e6268c1b68635023204e426b869508fe2062363c52300521094549896512be135cbca447b91a22a4c4634165923e52540e281c7051602f40ca8703286a22ac28880170df21bfc0cd925f003e067c27985230052134421288af0936072419685c5133e26bc46c89bd09ae059423d83f90b82244c0538f1482cb23640d5891f038a071c4e0886703920a2c0cd94950dfe0cb44bd899f017a009400b80a501760fd4129827302ca0cbc4e3949725ea263a23dc94508f6231c46588dd11aa1fd4470447b88f625f44aa897712fe261c1b686350e1a4db223dc8b10b4211ec4b489cb13ae1fd44da447b92a204e41b581ab09d61a4438686c710aa213c3f1818f102a11ecaad48b1838e3fc4b6b8915123a242448887f58c6a1fd2457c7032d4d22ae37c84f31153171400f8511038a005c24d84b709625a3c03d9097044e23e44798a9311d922960e3945291431684b6b489b8392071c1a78b3a9133170413946e585a60b4437b86e48a1f12dc235414d829a143a44ac1b702ed224e0a1835d02f9223e1d98bfc911b0be40404889853a0cb2443c55b043e4cc2441c483269121fe25997be90f75f34aa2964290ef2a442d38a9490e7198c337870890df50b4946805d00b64a8a436c44d0876465a434c53b0a5a4042431c6390acd1fce7e68fc11a863f5a3c7c5531fc11da6222842f23c51d96220843f0856479a30ed7672689145e19d8be48a1f07240e386a706590e7e5fb834115c10e76094812d1cc10e4e4ee837a826f1c546e9407d9c86428c1e190a0805700ac74183c9235d00ae1e183c11d11009e00c86150c3a523a010d3af2e3d006603e894f005600841ce8019073e01ec0138137266d009e1c980273196253c03e8715005606ccb8f87b1275e1d4c8ff9433115d0e8e039938280fb1d9400c8021040601f42878517129e15f41c997e9004e21dc25b857100ea0e8a3b2c883004e5a3447543a3873a0e8c7568e951d6e10cc4a147578e2a16f2290c67f28ed1476134943089a745dc8c083c91ce50ae673a83c11cf90a661e183cf231508d672a9101079243da0b0c21f0af900ae010801900f60e4cbf48027283219cc0b083932fd200ac013839d096e22c428e8433086a44920b0c39d073e0e8c72f91290786446a09bc56928ed030ec2e8e2880571d5c28b802b0a1e15f2015c0c305b6009c290802b046a058416f8137053222ca09bc1610042006403d839f07460ae443784d3173a04da269c161004e258c4d089c326c615a4b4042b982c20ae44ae887b076661a44b542b9804e1484015829983ce0ae211ac4d3046a008400c807b0eae0e4cbab80270ce60ab4061864b0a4200ac1ce83a30552394c72f8e59053239a23abc021003201eca0c46058dfe1b6a269c07310ed0e861e790dc85730aa4c5f42358572030c49282df12ae22cc43d89230c0a1ee40d880270e7a632c4b184e9022e1cb409e813912ce62f4464413792ba25ac43d80273196258c45983b330d1030e15c82df125e21dc06182b905d224fc09b839f07462e740108019128e23ac4a788630e2a59ec41785dd0ad201ecb408026826f24fc06182b905b6248409b8715129d04de013836903620e8c1d084d3073e2e74c6985cf128e045c09b894b046a04ec46287571bbe1e443f187648eaf009c0158021073a00641d1822f17aa1d5a3b2d379129d08d62e783a30742134c4a581b106d2009c0158021073a006439687690f5a1e3cbbd827f065e08bc98d8953046a23143abd5912f0e250c086807b00e6389a09bc13703321da4200878f03aa0a02398c07b28ed18ce3a180730f7108d61b4813b0e61030e06182b905be24ba061c39f07462e7415c82e90eae062416d8393073a251c475893f03ce030c11282230ad201bc1d994992122401c88b8633008614ec11a475790ee02fc4904605924602fc43d44018c7a0b5a15cc2db2e9504260dc92c6804f181415c80270056008428780190802))))) (q (q (q (ReplayFast.packedGroup 6 0xad608c890d26d625c20ebc119017e06ec197871512ea5e5c487414d837601e41aa894d126e046405f85cd03760cbc0a64079929a00942f1893d12a213ac0d58119017e1734386807912621a4409c92eb2d1a0bcc44f839110ce24b203cc1190e1a02fc2e6801f002e15ec454807911d20ad42b485dd105e209c3a192d31312075c451457b91d215ec11b45e3804a05441af81ba829b5e744489496804b25340dd832f029a00942f1834711362664bcb89aa8bc725340a6802503760cbc2f1890f123a0d2cbcb890c8bc725340a68025023202fc0dd832f014e525c4a881bb069624da012c15103760cbc08c8025038e005c44b834f069602ec43888811fa64e920a6c8750d56054408c894d0b9a02fca09890503760d1c0a6893c8aa301cc44e41c183760cbc08c898b13320d441ac8971121a08c49f78ddf07ae1e34b1587a1273e264a0a6c1190b9e13ac46181ab12a206ec197836f06ca0d7c49b8253060e053438793d312921ed43d687af0d1e13646c487cf0fc64b4c40a88370d8a14c498993b11bbe15442f181c092fb06740cb97c292f314fc31449778a7a170a034c0692ae525d605393a692df23e40bb40a181421674126496d87d205da4b5c0b3015a23b24b4c45d299d18fe24894210c7e0a9a4b3c31d06bd2596b83806b2be5258e38186f90d0525860de950692bf030408b8073111e635a4aec4b109e6064ca1d495b835e01cc4acd3692e49255e02780e508b604324aac5f108b24c824a9c55b038a14fc4a7c66d24fa5f642cd852482c3156c0b0494b8aba5ec200cc0193129251e00c96528b6f00642db49458032506a4a1c019310d035600c80d4927f0064c29493b803260e2497c019308d24a600c982e924f0064c14492580325e82491c01926c9248600c93d6923f00649fc491780324ed2036c01900d9245600c957892230064a48490b8032501a484c019291d241e00c92c091fb006490148f980324fea47bc0192535216600c885891eb0064972417f803205fa479c019259923c600c925891db006492d402d803200b2292c0190a4923ae00c927d0b3660e22d7c6bb0b5d238e2818a5a91c300fc46fc5e72965236e06c85e71b51235e0ce870888db14342364237840608da3b4c4410ed10c0e219830291ab1734c6448d386f2537a14bc341052d2336388969891931a6c36b48c783665ef2462c53f2a590c361868e408d27575c34945a98c6e16a22c1c63f0b05001612c80049113051c44448bf80865c1220cc4b3083122f6ab48d18917700ec67548b98a6e605a459c53b1c91229e297980e914b1c64c1d48a183665c7a442c6372f89147604a851c90fb006413e8119268d219e1b695e290cb10dc687446d8a2a11b2427c4a323a91eae25296748e5b12943d546f385b63cea34ac379148d1a4e2cb96c28b531454b4345838a2a59fa002c535000912862f88d5483830704984430d8422427a185c55f18c90ace173970c84ff0b7ca35420b8e26570a061c0c31fbe40041058e2a84ef14cc2d441bb837612849778276827b04f42c14277838e22f413b88b30d2609fc08c836f039207140e38871122e243405f85cd03661c549c490bd211a35743d6830b061a1cb4159881502262214484469384fe09dc08c81c727e509fe13b81c9038e128459d811910fa22fc485897f04fe25c44528715014a4ea215bcefb04aa3b5213bc1bb09424bbc13b427f89424bbc0dd42778a22146413b88e90afa08da13bc4a10392071c59d8931126e04641988875120a25340d985cd04ee5c7c13f892d11760e4446d889e84ff0b7c44f4237803e071400b8079212d06ee46188bf037607240e384a11676009400b92f310e2219c45041bba5e60464462884f035602fc25081c9038e2cec1b781c50376596413f823712fe270409c84e90d261cb43d682b68d2707240e296591382045c45c4237839204640d580bf0942071c59d836f0b9a1c549c487b10f5a357442092d325e21a4c3968139046e25f2349c1190b9a07240e29659038e128459d836f02260b4416c82db0c5a18f440a88c7130607240e384a116761a4a13fc1c9038a06ecb2c8119118a213c0d580bf0942071c59d836f09ce04ec13f85cd0e2a4e243d887b50f5a21040c7811305a20b6416d862d0c7a205434a89830d275a644bd427f8392071413f82b7aef60dec38982db317e274a13fc1c9038e128459d897f02321eb43cf9451117e245a11bc1df0b424bfa0ddc1bb0b420464462884f274a09fc427823684ff009400b88bf017508de25085c1114a245a0ddc8c50942077c0dd827f139506ee46282370272213c6ae81ba84ff08dc09c84e70376253211bc4a103be07240e38b3b12fe25f4273813b0375077e38c92c2837706ac427811927121ed405f836f031e233408c85cd0356213c9c487ad25a6217c05f827f0f6e1c540e481c709422cec355836f0376229c4518865046208dc15b81df05661bcc80b91610d262322466c1190b9a02fc3d692d304fe07240e384a1167604544aa823104ee2422462c8bf0392071c2508b3b12e2009400b80bb118a2432427d2f3109e0ccc19b88bf1219213e0e481c709422cec9798971117e213a464c5352559231e18688b2918b0cdc45244a189420fd446281c71b9d128625088a5118912864a888c504a64bcc0e481c7067e0d0c25098a9119d) (q (ReplayFast.packedGroup 6 0x320c3a3877b0e4648e404582ad2cae40724e9c9d320c641dc3ed8c7a8edb154c0df80390eda291c831858920f5291e06d8c8308ea55343a3476d80720e6c408876d0e8e320c4e949db829e06924e9c0390e9a1cec3bc95a50396274a4eccf5f1ea63d6c7ae89c91dc9275e25989d581ce04924e9c15b20ed1e36298878c93a3100402e807a939f17cc49f9714939b53bc0e549cb811601644b04181988e2a6c0c0440188020b5c2ab857893931aecb954409aaee10224e3d0c12261271680790c904b24552204c4091387080c040440987ca10224dfd19702b63cba204c40910ce26fc80049c181161624a6e49bfa1f20fc401f90ff22061aec1f9946729fd26f60459290937714e4acd440980fe0f9443394a508525704882845907e60fc487c90011e0e10244dcd46722051026045803f081246648d180db02b622b4b424409811600fc0de85350b12325c3b787770f8a1ce4bfd80ab02b6462484e919700b2154c20449ad84a63fc44d6931693331f143f397fb0016103239ac03b0e6a02a601d80a8920b18ecb3e43ed84ca16241f648678102087ca5284292b82219c22f94e908a63dfc7c78f6b1f2e3e741f983f107ca154c7cd89991f21219e024807b00ba5294012821f0442150443384f307e2065c482840105ae1bf4bd7490587ca0fcc00e92eb08521504482857510fe24042c2851b09a2119422c8f7f1f1e3dac7cb8ec51f363e447c982a70aa614d400685e91f0d1346279819126c200749c784d1084e1d74287499d872e0e6c894490192762402482c4290a8215e42a5930f1f12422c881846508b606fc4ce4867809201ec02e822125d6529410f85410dee1bd438c871d2ae2125c2bc85150a9610a42a083f307e20f94311890508b6132c4338997037a26e48a3915d226244f4881915508ea194425e8c7093734c3c4ced105133a43fa482cf6b1f2e3b147cd8f911f3a00ec48249b78b124a3a4dad14b0d7645424d9d12b212a154c43349b1b08a1cca4d7d513135b522423b49aba7d60a9a264c4c91351263e4c789ab1e9e095c86f49ab84b2099478049a98b320f8a263c4c711ad269e10c8382934b022c0ad80390156344c07d49a3855e49ea4d0c92909a1219601c8864933f1a6c0a7499da1f2141c87d499b81b6056c01c88ad0e8e03fa433d14f228244dc84a914b10ce45424c8c17d0c3a290c4c884a515a126660de86bb0a0e16249ca8f10932f405480490131fbe403c8058867837e141a409d2b927223712283c5310b120e6425e85e51026141c3ea87c710cd264e76c903102b63db24c8d4651599263e76f905f04be3fd24c5ce87078646ca4c4c2f72805261e4939670848b09140a593c5051d261629e976c93070c4c95c49818e1201a4aba497f90fa0a4a4bdc0ef0bfa32ca207c5e5081d25ce01c815b250d25c6a3f811b084d257e0b381a492a31a741a586da929b0dc416282c32d76626a4a4c0c10b962f8a49ed01522b6085473449378a7200fca54930310761de4acd4931850a5b92496c1a51242491a42cc53d10b25dca48ec91d125a04bc0958f6c925b38bc0968e10923b3dd471c4919af061882489d4752e91243ebf295c6921b42c41f890b3252e01243bb87750ee6209440e890d24be151c2a290b5216609944718a64921b056c01d874b085203fc06d90ad08b242d401d83f107ca42cc85590b1120b099468e4901923e1a12477c167248d23ae03483ba91d3165c47548e5838a1b2436785b5265e149246ec71d096a606246cc5150bea0b64b76939a91a3017c10f9396919f1454286857c9197015cc2248758a8621d2461c2ad05492306011824e8ebb00443ae48ad8f8a1f9c69448a9806a0844a9948a3a5161eec3c980d90bce568429b928b08f21efc1739526913f096464d489d808e041a44dc53f0cea5f5244bc55b0af9224665383e291030ab415348758b261b5413585c290e314e467d4867aff6002c208484d8a725d3241bc52d00820e9a413c5e714c920560df85e7072e154c29886bb2df511e6945804108f107760ee87968f5f19d42c045eb8bd620ca3c6c6bb26691b1630d8b3e8d1f10942f886970db518fe0d7895e8c67362c52483351495178e2da85bb123d15ee11280808aa304a4a71440f81b610ec207451f8a6e112c35d91eb10a10ad631f811d092508de29f86752a8d08c631d868483af129cb3341c180e639520a6cfd51f9e3ef203ccc9b109a53da012c02510ea253449b811903760cbc38a977b2f2e1ed431988ac804b01e401288c303760d241a981b9129a007c00b807b0232144428c814d0afa08dc48088e524e223ba0a6c511038a146411394730af101e608c8875017e2534012827d2dd206ec197807906e20d5c1aa834b0e36234446088cb027a08c446e93ef25e21a6c1eb87910e12556426587e3090a4de446c4079823221d405f894d004a17340dd832f038e01e4468898b06b25e74a4b9207121d01e643a894d004a06ec19780792f2e233a03cc6ab129a06ec19797970381009643a8079129a00940a681d7056a06ac08c80bf0af6243caac851f0aa2034a28fc1190b9a148c288851f0a321cf43a187dd105e4de4b928913096a24622bdc71b003e14641dd83710356046405f827d2dd2173429180a726d64f344b9873d0e861f7441793792e4a25ec4c196010c7612d4384869b2c91) (ReplayFast.packedGroup 6 0x1047b5420f8a6a083a7e6c4b7096a3f327ebd4ed2a713f361f384ef26f65c9a7e4cda905a93f1e0cf85b305213f0e04e95d49f83254c3424e93889e3a4a7dbcda905b111e622884789c4f5f647134f87813a093a7bfc53d1e491976388865c9eeb2e945e28beb2cd22fe27b6c5370a765ca48434e1b8a7e1b2cbd746a1865a1a8470d4f678a7e5f643114f5f8ab643627aec53d09825df436986cd2f5d040609481009eaf0a141114f538e061be43424f518d421a9449f4f4d8ab25fba7a5c7050342125a3cad4010f2a52ea791c6fd1e4539fe8c18e7f078646327a4d2a130c13d1e48f86809e771b542a18f25b13a170a791c59f1b513c8635395ee9e3f62743544f018c72080277cc5432a4a170a77ac5bb0b6a36a2779d7d9287133ee00d8cfa9ddb13343544ee5a52a4d2276dd7e526413b5ec4492829da3029c5724ebd80d20ef275bd23703f13ab637e831705b13aaeb23841e9d5314bcbc84e9f9b521c2274bc6fd062e0b524ecc01b13b1382e36298429c13382470583cf1e993a2625a8069077125361c2894c9d0f1c5cbfc4e5185060b625a0c2df1681393e99781fe902b14ec40a4e099e7a3d0c1e48e08856b4af415a4e4d8b221a8429249d980222762724d3f10c861492721c51b049d39061e783c923a6477421a91d69c530c6c1ae44178bfe518420b812499b313bc2588cd8891b12e4277848d0349389ebf2846e9c4700644b14e1b8d4a149270cd31707f137febf28de1a8c24c826efc94b0775374e6e98fbf1c460f0c7e44dd39ba60f3c1e08e1a9ba738641e48fb69b5319143208524953318c454c45998b321c226c5d32519613626b0f89249abb199433887089aab409c81983c12051350e18985fe9a3b06542794d13b11a0a32687c5930a4933ee011812499d75fb40784cd9834a12e4b1d812528c211ba66ac709065a4fac32449a5a89e05bc0b489a486330c641ad4ca78632320e04e872e98ff1b34369870898e319ac33e870898cb0d0c5574bad8132032a540cbad05be2a02623cc47235e0f148d34c47877e0f2c8db4c019bc203fa5fecebd23b63a5c1e08ea4874339345fe83a11c9d2ff61e083c31ca1268e48f8682805700ac4d191a697db1b6c37e8b3b8ace23ca049c09301752b4631e86829207158c4814a9b921a170a549c1d505564fac165989d0a49291e0ea82ab034a23c486c49d9803a24924e9c19b032a05e24e5c6fd0dea1a0a4e4c06100d6628a4e0c6ff118a1b6a4c8c53d0b2626424d2c1250349268e8db83cf1d0926462e1893786ee0a142ad8579121b247c47a48e989160ee2461c2bd2a05219e231862490cb1d8448a4827a5da512240ac44d19f51e3e946943c8f1b4a34116476d81c600b23a3c6bb0d824452391ca1b13c603d44f846b9a24e0f1489b46b18d623bac2948ee88d6314bc29a8f668bd73fec8338ee920e2219483e45539e260f1478644f7a0520f1481744d18336067c078441187fa0a9408d840088131c5c093c8f30dad01fe2e58a52801f0fcca528081024e5704024807b00ba21fc012857507e2003c20482db10ce03cc2a0807f07ca12dc97594830e3a240428d84d10c360d944c8407f80fe003c946804900f6016c1f88ff12b1a0dcca5295c1024e017443f8025010215d420482db0a820f9425b871d1202146c47484d087f74054924915c837b54fca494127824e150420482db00fe01244e8930e82ab4024807900b13363b52093d6310811003e1f983e507e209ec13a8253081201fc43394a50852570402480810406049c6c184531306003c4ec812d037a3d9477381551e4106f60de803f03961ddc3a5951901b23c947918d1d1e3d06f67758ed11dbe3bb477088151dad003e00781bd02b60f7c3bb883929264074835882720d10f7e01c874b0e7256920ded0652426485c8b581558ca224da007c0390732022c0aa83df03961ddc00780d921d9003e0de82b1001d0f7e01c907720421db4840812d13450556045803902b62694055812d0e6e1ce43a4877701fe524c06c901e824f5294214812708be05541ef803909ee41d4837906120e6056c4e043df9e1e3d5c7ac8f5513923b8a0aad4a5024e117c21481551e1e0f7c1fd876f106a524c775962d1dd90fee25e80db0ef61f9c208945d18fe3be47a88f250bc248e418988c287bf0e6c7b28ee71ec63d2c77a85e5007e154ca3c415581b60e6ca528429009200e40aa81cb0eee1d2c07f815b2272022c4b082b180a601ea0aac03902aa4194835906902b61e320aac03901b60e6c045899b210241fc82d8feb0bca14c42c4878e824f5294079846b0c0210a41ef803f03961ddc3a582b10736036c64180ff024e24340ad92011396484a093c03f03961ddc3a580db2a32049c07f8c830ede1f9c3e28f0f1eb63d747a48cd929fe12f493081550d721ac41fd840c856300fc0e58773103a1dbc3bd81bd09ee3c3c7ab8f551e8e3bcc66a8cd7073253fc29a85890aa6354491c86b90d6216b440885cd055e0ac42f544f7807e072c3bb87390e9656940ad914287bf0f7c836906f1dc61c8c83043df81b613dc7878ee51dce3bac76f84bd08ea162420689990fd61d1c3ea8c8300020f7a27bc76d09ee416c82a872320b11db67f38fe91fd61c8e09689a489ef00e43918a470eda13dc4e9472380b206fc01c80db0736140c2f085e913a6))) (q (ReplayFast.packedGroup 6 0x2cea56ac5cd0b962b52a29d3e111e9514615f83150349513e5888b00a88b3b240e954358d9e1b2474f529b83324a6a470c8e1266e33347ed52738e2249ca267c929099d506e80383c520214a660b89298a6b31bcc1c84f238e063c8a173c50926b10b961c882e507222c9c1738a58a8330aa43b09564a80f58d40165401838a0b0c49653fb8e3a1c6431253f98e3a616a9f9c30505f61c7431e8680a7e31c1437d868285df54c418f827085cb0bbc17247ab8e221eaa538ca712c6629d2538c4a3095e29c29f7c543313a1b242e153e183e6218a9c6c275271a09ea9efc69b13520fe29ebcf8d08663e4a263c4c72c2542765b18a6905d22c4a075c0eb01ce42741524573872215ccbcf49db86e20e141a389daa7ab3fc41898860a6cb438c99b52ed8b8209d413d834f2a253f767ee936525d94f362f98628a78b2f6c54582e9165d4ede31493b58ec25f622ccc5950b3122ae1a988aa85430a8416c533184a64cc29d4c9a92af65fe2981d303008200f476253a5b06e580a9d0c84d21c9428e8518a5916564e7e1768390a7375fe4727538d847a0d7a442c88511fa474a9b6c8f518fe06ea1a1c343067a2f929b5c71f28f54da690c82a885cb0b945415337a5c24cda856d38d21593b260218ec8a6cb3f74ab6844d24594d4638b89a2a68f1c5c36d4e9f86ea3a7a54fc2e905ba2a7a5a0cb412181228e22888a2962b09948034a6b94d62c52978c04325e14d16289850b0af92dce1df90f694d729ac5b982e314d93b0e01e8ec29d9300ec01f8ec8a66f238466683a7202a54a47ff533582b20f7a999d1151f161144883533181423fc290ec43324394cbe8828f8908a243d298dc545075d4c4ebda9313223a112c8a551d38e2e474a989c4450882447a984cfe118fe096a900c50d0b8547a691391e907824802379c6f32e3244043269104a60b23f414853039e1600e47c652f580b20bf2978c03d1da94bb68fa844f23dd3f7e8038fdf316a1eea974d0df0a494b9680a8ed510963ffa0ebc71303ad4b6e80290bf25d2449239bc8070e6d4b3687d8f0721f243fc4cd8f88a58336a448b52ad802a4cca435c70f10d53c7e3f38cb88f0f210c3c394f692cf3c7c4b352a1a9b202ac04590c2a537064c0ba48e58b7623924bac33d12e9154621e855083af0bb40eb4027804a009a93dc69724f549c60d8927095b72b6cb5248d98bfa236244fc535113d2516a4a89449287142c4a15291807a4f82236c51b08d92426012890891ef009447b5207a40e3562122c0c70489254638d8950994f09ac6534419823a106286fc1d521bd4a3e1cc93d4a4f71bf4c52527986e2626a938c5cd30f51e261cc8788a4c3163cbb5525b9ed63e0c12b8ec49fd33fa488650c7a00a448c1328f0a9f4b3dac7cd82651d890bae17597589f473e947d1843122f53e9621684471f491e168a7911d218e1e1478948e1a24a43a480288e11f19496616a969311e13f267e481c505a1492613a8251243309d4189827a922f5a4c48b5189869e4ae42345177878e45da73dd17f23120f0c73d5187a2fa39e41e19186a42f5f9424a51dba2fe476c8c45213869e0942905c0190d09481e15582051a3142ae1b98061215543068608aae96832d04533441b8546106c15252039cd20f3489245178a2e2f2a8ffd503044d47f604e8250a3f7627c13a51e780d61564af983b6a3b70f048d04e499c921c228c1cb7123062d8a8ead6f10545474e48f8f470d921c228dbd23703f946ce8018ccd220d46a688e8ccd2019467618b95649487290c5364f1f828a3c7a535c2e905ba29aa8c6c1ad07052de619d8b78a3175f64a664b7d86662df28c1c341159945ae37f86dca2c3045c9db4a4394ee0d045214f1f833a235c0a18f1ea2a3114421e91a886fb1c4c1be488b91160d92895d02f233a085473c42eb85d62e0c1748a7485d70bacadf4b159632295c16f8b14a1db52242118f20a1cf07540fd90df85564cba60dd57f183543764a58ebc983757b4a3f83b6866f306c19b8afa933710dc4cd50d38332028c4784ae995ba0cfc57450cd866e2b7256dc331067a2b6a860cb4705c6303a858d0b122a542d61e88e5a9227244ca3850b3a7221092858ce63079244b2856d7e32fde1492761c0411d85428e8518390a157377c18e88e88c87190c2b350a385de0bac543441d883a0442813d0cf1e52095c813509fa1ea43e487f90e521f60c0c800509d86e6069284ad2db1cb14236785900504ae42fa845c04b2b1541ee22f8624a0f3142428a86208aa300cc2a85077a63e0edc00884b324bd308e2cd824a95ef308c57b8aef06722c0a836c59b0e1109861308f36a0d7098c1328f26a0cf43cc80082632205419688383cd1cad418e1248cfb30c123a603488e9034941864e596772f65417e65f8d7704ca346282ac1a506461c2281bd8672cb140a683c82171c7140861e78e66a03f444472b83cf220d407686691229c97271ca0e90cd0786392a80bc5570c913fee94a930e95ef0cc419f8af69feb18cc52a4c23867a0d0c19b8c229fd73c5c78583c11e193fa68a7826320193f9e71590070786401215bd011200e0f0480242559a82095468c425ba8a60adc130825b1fdd05560aa8f6a9fc3094ca728fe09e1343cc78382612001218643090031e1209948894fe19a82515465f425fa176440c12f8f069fb7) (q (ReplayFast.packedGroup 6 0x3ed422691b0a44b5c5447dd5251f6e0bfa150c8fb05413136215911a98732ae44f78aaf02ca2b1a51bcc4d146e30e40b28c68a383066418a82d898570a3447b828b0e061bfc43e80e318552c3e8079153042a398a584d047021a23c407182d8854323dc145819f054221f2190c56d0bb256e432e406586ea0edc60d97b32afe0ee428a80650641293e56e8ae31b322912251c4af0946293a581c2bf05820c8446b81a491a72c3c581802116110c0e18191c08a2f234c28b94caa4431e0495e8468a43f115c40980511cf20b625bdcb7b0e1131cec4e93770e11181637c8604982b00c4a99492d8ee214e40e994b1109907de0dd817d248a490c082947f03ee24b21bfc6f706fd304e6098c150c6a31ca2dbd0df0b6d127624e84ab151948765ed94590366286a90dd1d52e4e17fa8fac4b50609411e00994d696f7437c2ea4afb96162bec0d98b7a9fe714e430481d28ec73f8c8238ff30ec6413a8f8c54f05f9472650d8bdb17462fd40d994e28bf347242fc51ef91e61b6a190c1a506423f3a8f6c16518a127de5858afb13ee059458251e591e20b628f0c69b315546f6c3788b6a35f22cc29c852f23e9457e61f8c6d18a6059451d4a4d9616293457d8ad513ea2dea757ceaf299e4782840c4b507712d56bf29328860746f48af91af060641025a9cb5516a51da691290808ecb1d943b451e1afc2414a840d1e5086a47d2757d0812fbe413274cd22d23de10e490f4e8f9d5e3a3c21a8e988ecb1d948f6844b23c147b63b2921d23d947268e4843f088246c28e4d1c9089646aa8e6c6f729bd2a165428a95066a2a1a6c7d3430d1d0c9e6c78e81064d1da690d876923e210b491045f9a38a473422291ac864f0c9c19285f92c5d3ecec3f8fb2a9c717345bd44cd828a1332a6fc6fd0e063922a6cc17d26324fa2a67c44b086641d2a50c5430b824c1a7fbd4d90156022c7fb54998dfa1c0c3828e4881d703ac15351e1886a4782a4ac94b0a49523e1c88a8905da2f62907c1fb21be1a740ea82ab03f607e475b90df0036267e00e899ea3bb2ca4565833316553afe75f920f23ba0f248fa53ed9d6a216a988c39117b60b845e04a6ba7da29ac988547588c65332a35d08f2472445aa29cf0d0786381a70bc041006e385a9ecce57220e0f0c8845311a7da4f62915c0152b913d26b358f4898cb038cab2463b8c7658a252acc6514aa292a632c33d18c91546327852b0aa1134e1dc98932c510ae64fb8a3709b228ea14cc4d305320ae2261c4850985485e5319186a3cf00740659634a2ef10a49908e3ea2271b2c4394a55867e2952869d11522261aec88750c1896641b6713941ea0d7398c89683c3223d419e78b83cf1c0d3fd6b7e8a169a8b1efc4128d449e9b539c83695568d2b1a5456e4e79833e434a73ac69d06b539ceae98a6e964b040c0b3806900592c4630b861f0a492a96c5f82dc924f3d342928927242d29ae121852494c739d48bb8e729317262c8d54a57816e01424efc54129590b7616e94a08b5716ac91e46338c663fd4557833315490cee588833a85d7298c17593f925d6277c53542eb94c6244c4ef8b2525d60bac52b84af1cf1416600e947494d729ac82c4b1f8ae22e52531c9df14c615042be855b018615042be85590b021c7452b84f3032648acbf784a5163d2d0672a8a9fa1ea0f3487e4a63a5d6277c4f0922b1cb2395453591e72fd5277e4ef83f12f6e277ca4c83f52e7214f42be85572efa52143648fe124f9277e4ef8a6307e6537a531d7b713bf526497589df0a820fcc4308ff120be298ca4286390af9298e0e3871d0c22520c1b286cb29292976863906b28c9277ea4c89df271e2a7c975871d29061b5c1b249df8a7e15f42ad8a9f0186277c863946b28c9277e052832f25d65264a41952f1fae0e745318a5d13be61b452f4a9fa5d6526438e9067218252149c7863d0db22a7c7f48b412406494ca0e87470d7a443a860c53f0afa156c5a0d3452932523c38e88611b9e02541268d1d05212a7e8608a9f16810e76988945307395266a6783f12931533ea67858129bf5274a6ed46507a23acaa67c3f329331604bdb51b7a1be46da75ac06b1d693a361e88e8ca92f11941fc4975818225d2a4ad5850031524e1de97a32b3d253e0e3894ea92307747154ebd8ab23af2a47cf530a7e214aa21d7d9288548ae4f08e60873b43f41ce8f94a25712f43c344c7898e069282cc9e11ca940a62a0933e9d6b57cc1db957f0ac20b5a171d12b2052084c1714cc9a456332475a4e399c720f2482c53d9a7b21492a46c55b310151e680782111cc551d600d814f246d51c66d482d2a8d70f341df857d0ab2396aa29c12f025a384aa27c541112d45d608f9268a0d70f34759ce671c5609947034e15806e010470a4c21a7223a02564c5a7159118462cb859b24f909863088c2104c240d2308cc2120d6613a305c61109f2182a171c2111d650b761718a8705ba2a0a171c2e905c62ef24bcc66d0cc223d4bec89789cf3278473c4563a506494c24884930ac657e273ac3cd077e39d2812c5412ed93f3eb1a82a898433c9c812826522e90ceea278c210676312a1cfc39f17b51e2699280ca8ec7153c3c4449f8c7a514a0a6cfcf029a110c24f414d9f9e1d8c0a6545391fa514a900c51b240151768f78ccd20f951665fa813717b55156be48b3baaaa) (ReplayFast.packedGroup 6 0x9c411e821b004a250c1298a3711fa086c13e820325e6145c45982ff1f8a17e46f48afb234e3bc481c4afb83ba39b482045f9885212e42fc4a37843600941bb829113b2066c0cf92f30a2e2beca168c471ed20bfc6d496ed25725594944846f09da28dc8dd91e9097a46fa57dc377085217e42768f6905fe12e4ab298748eff29ac98188b30efe4b6c88c477f83ba0e9c3dd92670ef63ebc7568eed078235447f64763946e457c15c84d915f504cea2e81331eea30e4a87876286cf22cc79e8ef120a63f8c81c8d510d7e33dc3bf41e3a0ba3f9476f81e306ce566217ed45d1eea0bf47a04f7583ba0f0482d4ef1839a1dbc3bb877b0e72354485090a71de200eca804f3d9e7a429482291d9007647c217ed04d23ae42a401d854d05f93da600a961e916746bc45990530a56413a776d01b10963b7a756cf7110863da2263c487090a131a736c1dd2b5137a68d681dd207d30e6933877b1086435c6a890889837011cac494b701c617fa354c2c1062e1c221bec0652ebe0df2278d00f1ac6447a1bec06506fa170427886771b7a56b425890788ce30dcc15144f187ce16e4032806106fa01ec023802f002a32c49468081043617041298dbd0912120c245846f181a13b427795ad0a2a306cb608671215613c41548a1b0d524cda60dc5152b72628cc1b823d03363bb2547c23f2ae5272605c947a8ce309c4aa090552a610df60328a8f111a01842e082530b420204658807b04060bdc02385bf0b72306c338948309e656b40ca9863139210a48d48a6b06fa30e4785815b223d30e60ee83cb20210df61be8ae498370094a944ad38ae65cd2547c06500c2170403d8015008e16fc1f395592b5a36f428a96b505fe40dc94190b3055113c61ba94f92cb2048cb0b82a9034a3ab42788c7292cf18240e64755a2665ea4734467ba0ce3c2a2fdc22706090df65698add148a49c456c433bab72540a099d1df242a0f048fc407d8c863f144a3406580ca04cc33f955900ca04cc334867b0cea19fc03e826b0bf6094c16d833b313a0df20abd73d02ae0f34bf5437da6260cec01285a123920df4233898526ee5f9449f433b867635b2099c07d04d601942fd853d04a6168416d85810af25b542ac813306e20d541c3835305e63d9cc3b839106fa126c190c321096255e4354ca8b17ea24ac5e043219eea0c84266c6312da10df6825973d262633340abce59078e445a099c2ff06ea0194c2685c107ce14f42bc855920d601f41378c1b0aae1454b6a86330ad209ac19780250b420b6c1c886a9093613b42778e9f12ce0df4266832f06be4e4475681130246293c0ad815702662a3a1bec7550ea620ac3d885d906fa2f82547cc3909b22a3a354d73d28425ab2266c34d02ee1aa463284cd2cb2487c9944c1ba8a63c2a535cf6b199a3e322fdc53d0c6617ec145867f0cf63472319c21d112d17ee29e96d52faa0a32032d4770c6617ec03e94072bda425c03283532f6e19dcc3b84b7165d0196a0397b70cfa12d427780648bf717eca3b4a4da76a4c02469c3c11cd917ee2df86330b8201f413580250b720f9c9bb95d52ad20c141a3838706023a7c46985fb2572559c77648d3acb2306a319c07d04d616fc916947680fb56fc16d92f300fa16044c2867f0cea17041fa94832e7a480c83590650d7e5d740af88d313fd0cee6af83cd191101f697995bf0a7a009412982db043a170419d871d0cfe19d4334857500fa18cc49f83f5290613cc4328191032e29acbf295310a2e538c23394ec8c6762742d4c19709e501f610192f3004a094c13e894307ea24fca418271047a145c2fc85a9209601f431987710a7248f43b787770ef61f046a881db234d16a62b498350b525dba19dc5c12b7e087429e85a1309a15e4b6a85150ab2155c17383f507ce47f41388de925e60b6c17f833b20d661dc52684b127b2094c1c88a4f02be3c2c6668ed4949b042c30e8a4c86775084b9e833b15764e44745c4672a3e109a6f4d2f30ad20b6c7e3823d1bd24fa495c8c0d08de5dba19dc33b20c918ce8d891b907863a2a19dc633095e0ceaadfd5bf25e65724a3b97b709de13b48fa806580ca0beaaeec46f0962204aaeac06b044d56feae492f30b8256fcaea8305290612d4aebd5d328ed56fe11e95beabab4bcc28b97b7005647d4ae9d7a301920ee2ae4c2272b8f01aca3b55c3ac320c12adfc3f504e135d66ba9152ab7348b403585092bf95696c3a82fea3fb02e40db8271248624248fe559f86be393417f52dfa5be396284dd0152136081c73455958e32621434d81972b09507e258941e964b05b4592481985162064146547b86a609c4a3d81b50df2490c14891fc9c9b39348e0829f0659562e29e82e70af1560636486cf2f5d547eb7c8470a3ab547cbf6828923a955e64f18a1313e2289493b8a1aaae721f4145556d850a242aab4d22d2bd947fe17991feaa9b4ae4237554585e65b6aa9fc4b72a5154b64ee96e6a85306dca1455298e3a3d1aa93c1b723fb05ec98c91fcaa33446c8928435223d541ebbc84372efd25c628a8dc512e153de72484b8a80f089c17b95028167075415581c7050607a411f9406815b02b4059802ca9df438c8e454e3981a46caa6fd3b50c4d535e16282fea99f170431254cba652371c28a89a0a8b348dc161966ca45b01ac47b978105153ec62258fb09f6b)))) (q (q (ReplayFast.packedGroup 6 0x3f3a829cc210931412e37d93fea08b3e641e78e12a083055ca5e97b6a07f4194886503baaea51da81cd41d20d61aec3aa4e09a69260d41134b23b1220eda4c7cd5128c50d0e1a191828f07263c78183bf0f052c7ead38b23163d1b16362948684af58f41d082571c11027e076809e9fdb1bf437a93ee91232d945b48b5f2cd22d5a04fc09f098a22427d5d1a11f56056c79a46078a56181a7f2cfe5210614c48424fe58a5e14ac29490869e3f408c78f90709fc739941e3912e9c73522498b824f0d46132a719c56d30dd302e5d98c0b2cd23102326ce3907a20f1471946078c9a181a7f0c24304e5243e487965b084d3f2695f82c130653d567aa822688ff144c0f9947f049e11fa54cc62f15312ba665c905690d321a4802852f22410ad6a1082b484ab09546ad434386862ba27e2c5b51c913d56b419458935700940168f55017519c633889aa9f636274a4a4faf889610cc8a44c05980a4492535d25b14d530167c690e9180a4012525c395072e47424eec9dd14953e8621b917a9f1f006448f98369d33012c08649f9a1be0802051d2430145135626a89f891b323641c84bada28610e48ab497f85062eb23b4c7691d31134614984d112fd3dd606d8437250116de30b86c90d9e16da7aac92101e123be0ce88ee9e8319cca3a414d893605322e9c5d327c13cf638c86da8c7f009498245c98dea172220ec4a50c7d05260a4841c8c771c7431d4f279fc2417a4a1c02512850a1e2cb82868993027c264476d83921db2687c1c71a1d336625b8cd8882f067c20b4cd586e63352208c5f3082124de0e289369e43156483b4ef1a7e2418270dc6d11c35270637c89c0939f07244e74a47838a291a283c4350a0d2a4e0e48a92923314fc48c48ef832223ba497c1bb125d172637f919c8b8f171c2e488109ddb1c449354edf811627325dac8250c150d9e1b3850d26512a065408bb495e30cc45784ec78c0a5a520afcde902be05747634ebb9d9a3d9421e8f549d5b0a44689819b264d1a5630e8694939b00ec4e64e8f924205ea051c0a31cd926364c6872e9cdb0414081802c9bd33e848b9815b1e4d371e92091849aa3164cb5193c099ef01bc0ea822895b72b6c5e590cd16c5330e38c9342850f0a1cb354c4783ce57ca61cd2ef05fd27264e4839098431bdca4c4c1b9f924c3a5e1c03d25652bee489933f018529e67478eba85a30b4c16886f72e0127265cf82ed14f1236656e82ed14892336ada8be08f1358d415140a38282028a3bfcc2125711cc614293968d87585c0bb45ed9c263e641e48f8e8baf00cc60243d38e3247ba1bed1431f2e10f48ab43679b8e0514a6543039cd2398c21a8e5e85fb0fc403242b383d255b203ec1e912150196032957700ca01f4040426d988e471c8d5413399661454661407d80ca0bf410d85c100fa0dc417c952513925054179806f05b60c0c19783871de6171431286012942126c2d084b1072204cc1368bff14422f1436182b286074bcc17ec02500fa019410d837d0b820f4c1fa82fd04d60c0c2a19301244a0b9c2f6957d2b3d0bf603285c106fa01f410d83d307ea4a34012954102fa0bf4181c67724610bf62e0807d07ce150c032821b04060df412982ff2a8e489431294392942066447884290bde17c4276802f06524ed428b827d05fa0d9c18191a7207242842a6852f25e90f4e0128543282a50b47b4805d2b12564491243218e620bfa136c7110ada175c4148841119a5ab4add8bc282672a3454883d3151101f603e826d02660d4cbb8413380fa09b403282f3111a04cc1be85c10b420b6c91890430722438c19047638ada4e02136c0651ed2011c8c7810680fb01f403282531ed209b43b1864b05ee5dc4137834d05464c0c9b2476384da01949468f6900fa0094099821b06fa0bfc1ba92312ee209bc1a68763097206dc7e296592c2e25ba3b1d57d08de4ae446c9659084e0bbe0a2889484db01947b4807d0266011c0869591285a016c02e8047251a0bfc1ba826d036e4c94a2d88ef2a6109b6a1681e382de509203ec13300ca0df416d941500fa48c42d084b729dd01f603281330436078c03e826b06e60194a0a837d1ed24a3417f923109da09b438186ff2d424704b4d82bf09de1e24af3426d86e61aa41b996591e4241b425c407d83c60dcc03294150266086c1be928d05fe48c41fa827100fa09b4b2c812305de13bc9928bad2c7101f61fa826d004a01f2136c3910c3a293a0f1c065026617041af83f5251a54c2099c0650436078c135828b00b650b40ca819b051a174c137802504fa22cc101837d0b82094c1f3894702ee17847b4826d111a0bcc9e382a307221d8c3bf81328ec73f742b68bff178a2a4493b8ae484db019410d81e304d60a3437c828b032a13cc137819b00b650b40bb85bf07ce174c01289a1128e1bfc2e28703065e080c2e082530b420b6c1af959f065a12dc25a8813181a1d8c27841e380ca086c0f1804504da3da4ab94a37808e12dc08641e380ca09c411e821b004a250c1be85c104a616842df83e703c60be47b49529096e56240be8517239e505417e91b30bf3113c7d841e384e208fc10d802504fa080c12985f902a205f492180470522242438186ff183610a4081802d00a6078a1b3cd6320760f0482042fda36a472c1e091ac83c722cc17e836703ba078c1e090108bf3) (q (ReplayFast.packedGroup 6 0x2c6a070c7190a22008c6cf84ef004a005400e8e8f02a261ac06b8f6910e20384a13899d13c2032c39b8ff126121b542dd82891855267637e8703119616d42dd85e329ed232e9ac86d68e6f1444011801d1b3e13bc0a8871930d6035c7b48025002a3a3c43880e1019609f407286ab13c256e439b4843807653f48dd4005800a227a39bc99d136244ac950873324ce1cdc89390c31196397239bc8430e6d44ae78a8efb1e1e44ac78849b1807600d470347379df626c401d873725412786a1882870e1126c686290c9097a1382438c377055632fc124803b1e4e359c6448d4125420e6402a89b08a23367c27781510a22067465f817b00763c9c6b88d670116378c05583f91abe1cec36a87c3117235ea288c02530d658ac6cf84ef0e321444231920529460fe436a85b50b7605ec922939d19061c0c8e584990972006433b95892d6e47545894511a5de0094c358d9f09de1c6435593b307f227842da85bb0e061bfc30281691302144421490472a425624397885328ee219633f8f5c90a751dc37f87031eba214c43284b50446500c09292aa8a2305a437f8703004a0544288887123ab080cb9c8ede90e34b849da91d510e2115c25a94ca8a2314442908f5d05fe0c14b418b7b044d475697086ff0e064ed443884b712c6411cac4885310ca245439782230bfe500c8ea48719eba21c4851964f2dd54ed687a90ff00864cb699683a690e34c3c87a887122094ece6f18d9e93c34bbc012986b2c56367c277871907f216d42dd89e102f61b3463f8fc51d3e178c86e8f5d05fe3e1e987924c9dbf080c040891293c305440cd816919063e1c76f84292c26546402189e1040622fc3bb873925423c542198f1093c302044f083029dbf3b7c101808113c2333472c4edf9ac63c2c76f9118a73b118c3648e4910e612e29c0c6df26b348141fc46f38de622c2635c67728811bce5738c9a892f556424b8c6b0eba50b437951ed84b618745664e73a21a4f9c8884c6b8b76150c2a28efd092e0fd41b2861d08e22b825abc39114d22db45ab92e5141125be21493210ec9125eaac84968a234c94a168176892f125c28685110a7a150c1fa86f3290606dc9b093f305fe1bdc37d8f69251a086c4b781990336435a379c53d0a8a5eda24bc53d26864bac37985430a7a1a1c2a285110a1a06dc9b083f50dee1bd437d83e726e64abc7b4928d12de066424b8a711d164c8487e87651ce51bce97585bb0a8a150c29e85a10de528e602396208de71a1c9a186f3262628e42388c3d808e0204aa48224947328e46378c3d18d60cfc8f64b038d0e4d62075cb0301d54d9628685092a694d0e11682eaa66f4af4a44942ea1af516c86b484ba1fe3e2478390f521ca212c8824fcd9f9a1302991d57502ad4c1671988a0a6031eec1d34c018bce036460052f585d20e0a253c1b1094e18bc1768db4a5cb02fc2e6895a8fc31f84c674135822e129409a52dd9d6a5a7a8dec2ed23794b6e0d78073095e1c4c17692bfa7664e0a959c0c125ce223c39e528983725672940c10b1f2949de1e4955aa4e30d349ce5261849a222a921c457296d043622b810a8053005c014810c91833fc49ea88c10545390e15182a50046390a916c3b317f148969308976954b2a948514ec99ea65a42761cec91d852356b8b88d4a43f09aca31520b8e2e178c2da920a92cf14e44b3521588a207728bed5cd22f9484687a8d6320011b66b7086d8a2fb45f46b1902ea3fb40c46b1917ea3f343d480090ff220a112c6b151f7a246358c80949cd82b627328f8d1251ac640528b5c6f922d547a69c88362a3bf56f4a6f51d781020baa8e8c53d121a130244dc89b239f5edc8e4c04727ba48c244dd577223a403444d8d630852472498951cbaa4255d28e4c6752f11226eb9f889b223a40349898ccca38f10cc0ed495d882a257427986fd2c99470638482c12fd946fe13a8360a37700ec91e51b98ce62462535ca6b211a46d60ee92e5201d3a8e1e68ea2a34346847324e5ba1de394c10a8ffe9637278458d8e5aa36324ac5454ea3877e3a8a8d7ced51c0e085478b4e4193c22c7c7324b778e3216ec8f74a7992562dda3b4ca791c821da282ec4ef246e336271ed23712051936326905d1c7946b6ba89122a34304ac7cc5021a042448a8cec46107f146161a9827aa3071734b5851738e120b14b5c515fa83e12e2897d2cb27213f1636986cd1f890c7e15f831f034944262588e80912329a45b484a5112142d635d9742a0bb0f1c82e505b8792416a7f1cfe3078a42d2870d37b2efa268286bcfcf05b137862438de08e8f1afc3a3915c8d7b455435e9156a08b41147c650cd96f22e12859c08b0112438203cc4bd00f142ae298852922b52cee36b8b3f167542a685383f883cb153c0f250a7919226a436b50a58ce65e227d3d3390ec257aa36cc6f90dfe1b627d1cfa31f4d3d1e2a48f46a14314d4b978c969ef3442488383bf221917ae2f58f7899072184641825aa113252c1de50878a2a585ca3f508587720edc0089798a107022cbfd4ec1a3ee3b041e19210a0f33e2c885843b220d41de9919004a0e3616494a506dafce2dc246bd0572d7d0c8e19188d6a0cf33a40a7432386463d327b6cf6d25b941962ea936ca0c345fc4368fa89ceb1b5c73a86dea0bf19cc2c050578a125e2a82ac69b2c8d0c7e04e831f1c86) (ReplayFast.packedGroup 6 0x26ec44f8f8489a313bc6c5409180d63ad447588e900d214542ae85610ab2067c04889e107725d9415282290906011426845f58b024dc470645c780f2367c277827702ee11ec09f835106b204f438c86ab02a212d42fa85c7010239fc14c8e7b2bb219cc9a2932f2aae139440387bf103e076c44f90ce8b8f1c6403c8d9f08f612d42fa813f027a12dc92686730aee15d43339555265e1bca13bc13f027a01e46cf84ef0e32066c0ce8141028a05ac13b84b7096a5c9c2e385f5249a19cc2bb85750cce555460686f3928223d22fad8352f661b2c77845c7896a02041fc8b232e410c2e0408e0c84ef05ac0a28141027e04f438c83f907c6429c285851b309a189cb058b23249904fe1ab8359027a1c646cf813f033606740a0814502d60fe40bd957b214e444c98790a32b9a515c998413f804a0d5c1a88359027a01e46cf84ef0e3205dc1f480b5015e58ac09f847b04ee4dbc16e909d0c7a3ad44788e4b13c2069213bc0250e3209dc478830b0a231b5c06a86990d2e24fa185c025222619cc30c861311fa0c2c112447b80f225f213bc277034a11ec0319325044511ee25a84b7004a1c64658802d210211ecaaa867328ed11eec168cea84ef0dd431e95c52ae25d9209fc025261e428cae683751d6a23c40d28d8b0446492c725413d80f20fc44be813d0daa1b341a8835907ce58ac6cf84ef0e3204fc29e88651eba5614937857d096e12d4333858f2ec20fd401281772afa14940cd95c5243507de7e18176827f0fc409e807912fa1b346cf84ef0e3204fc4a597b311d6122465395b918e504fe03c83f112fa04f436a86cd06ae0d441ac83e72c56367c27787190d560fd42da85bb004a05dcabe813f194e07dc13b941f08de389c3b085fd0bea11ecc3982d488f70bfc987884a87a73b0c1d34277897239246108499084a3a042f0876130ea0bfc987932f11662d9c79c90271d8647ac1d341f7994e066c01285bb0b6a1b543668719096e12d42f189a3084231fc60681f70ec217fc9e8878883ef009429296170abe421c5b382fb211a496c10191b4827b01e41fa817c81132d9c50d8ba317e62fd409e8bce80f301e41f3808883eb37840d2408980f20f9403c808902f71c6423b92c32e260d4498b408983ea367c0fb80892a46039424184b512d25624a3b408980f20fa403c8d9f09de1c64044817b09921b72044c1f703ea03cc6cf86ab0112429443440899fe205441e9808925e209dc99643ef8f7a0e9a044cff11e16448c85f90051936022401d94da84ef3fc4219900b1e2243148a38277113d0f4e0a8911f22aa4324379943e84ef2b9c45841f797aa07d407987190d561b7caaa86d702e61a34380869b0d2e319499c81f7049354647d78bac83ef05441f784e51006201c40487bf103e20e40fb8249224a448c64790be84934c2c45c915c83ef1f9c78d8cbd1e163c146608f111df63c6429b83950386179ca5d858b04ee53cc31785c70ada3bb20fac07901e6367c27787190d560544214960b2b220414081846108c607d43be81f706b20d5c0b493170492555459f86d70e025594853928d0036026c66c83b9055a0f4c169847b04060fbc2728803100e1dec3df946b0a223c3491c8eee8a234c2c45c8ec087df054488f915521924a44a1f43d38dae1c04a0083d3004a1b5c2a4812725ee07bc9988e4087a716041018ff12b9a47e2124c3e700f107de1f386de83eb0fbc0b986de80f301e41ac8d9f03ea02e49c041f58b8201e2070c24f0492144c2cb837711e903564e586d681473ad45ce4079ac56367c277851100f205ec09f80a30e32367c22b94a31b1d028e6cf962b0a2201e49c0986b09de05ec0a0872f0b7604fc0ce80d501c2009438c873710a6582c2318f3d07a6028c30281f518ca07dc4484853ab122e3c5058a6f00e638d471d84bd1c6d1cde6cf962b0a2201e49c085bb0b6a0fc4277817b027e067407080250e3210a475795212b124e743648ddf118a58f203cc0e101aa58ac288986b1b3e1aac39b86cb0d9a1a6434b83f9233a4ce4a7490471fca093c804900f2026402c03c8fee8e6f1c6407080d52c5614446cf815111960fc436a90091daa4054807900501162f0c45c40d5ac56144479388712c561444c358d9f0e32035436b919d0d32411c47340d581c261acb15871907e21cdc36680d50e5e006c94690471bbe564461540d590e20fc497081511b3e58acc3580e10a2221c439b835702d203541f888d72009035636685bb0b6a009438c86ab0f7e201c06a87091d3e26742f182ff261e10a4272903081ab1efc40386cd07e213bc38c86ab0e06260406a84e5201d035601284291d5e548482394cb01ca4ae47d380d5096a61d417f885291af58ac07088710e6e1b340b483570b76367c1f88511004a13bc38c88d70e06260497883a708523abca9090472996035425a8c2b9eba58f246bc5bb0b6a1c2474f899d0bc60bfc98784292b323b6239bc5111b3e61ac277873690e358ac288986b1b3e13bc90283f90daa1cde641817a8a2361ac38c85111b3d0386c35962b0e32367c070851182e60fd4057904b0dbe2dbc8b594a31e9a1cdc6e785108e6f118c0258025096a23b424c88d72545144638c817307ea1b7434c8d9f0dbe118c825886f22d62dbc0b3802509de12e400c86730cee3a64a9080df2eca0ee42b381eb1dbe))) (q (ReplayFast.packedGroup 6 0x4b8c16d93130b8a3dfc3ae93229eff11c490e4f678b765ebcac2920a9eab53942c981c727825d8434e958523a13d261f897b69e73621477dc49728c53be624495d289a3134459c4ef1af0a08b26f4d23b0a4a07bc153415f82be37a479981591f513bb605184b884d7164c13598491e91263e43a854305fe0c14b4196e3131d3b0e11590a29d8316ec4798e489a97163c2ea4495892a124c2b083ba8a1314542848d4a8f7b10f43de4eaf84f6484c13a4e8fa61a47cc2cf4e7f84ca358a73dc4831b7939c6479926e936f022c64b89b70b12099442184d9214138de25a97be9c6b3da41134de383aa0aac3668e2725d1371ec45907c9b3f05f48f64d9b8c3643026b5ccf3087635aa6c7d11f03ba403a6c5c19b032a05da67dc35b06c60dc463f4c15a2863c548ab8e63182a403a549d295152657ca67bc17d159933ae3398f66997b118c08580791b81248e2f88de080db01b402580231246041a5c5c4bd2ff5248e057806d809612dc046886f08c20094a048b2500da1604a3b406da81202340128e6d02ce05b491b886f0446012ca04808d004a39b40b3816d246e118c1fa95390dbe2c9425b886f05b632f40368923044e613435e95151b9e2e5c5078b8b00422e1265ed53925e51d1e11382fa8387070ca9546bda1a61d1c35e4ca7994e371c8d24ca7994e465c21c917e994f490421a917a98e70cc40154c4d98e6313488e4c73886610fc8a048ef8096066c47743238ba20c8a37dd1711ce20f1c8b745a98dee1bf4381847a811b1bec0cb84f306e202341ba82ff293e0aac0ea867f096e28e4113408d814a0fcc04682ab03aa0dd41b8804b0b5235649878aa5096e588411145a98df616a245ec203010222f261cd51704a130ae8078f1504ca45525f9c46102152f5e7b48de297ab2f941ac8adc979705745e1c44d176b01046cd4bad9962017c2bd4b8f8a8656022d5cf69196216ac91a4b71ab424392573c53d2efa2b9c2bc47078e0e1be43818f7e96c30ad421149e196ca28245af8b6d2ce62da219cc339089a111c8a543399f2a10fc7cb433186722f945b8833117ad0ce63558b6106720cfc5e5409981322782591c08b29b52b9e33c86671efd29b611482ea945f164cc2f824e93575acc23840eba7d603aa4ced1f323a525f60d481ad14d925b6b558aca92d733ecc2f49698dee0b04338485da74621724a0c5e52a6d1e2e2b680bf25f233dc3c54921814a09ea10cc07703621c542b8821925e923a698691f3273518368e68490881f183420748e79dbe156c06148d78a8e117cc0d48cba5162ed43df48919cf23c8c16b487b843a513a438c1230675040610881008e931564a9e460d8bca036c3a488252e8603f4306870b025221ea434c45726512196027846127e9214e29c803504220742425c6d51df11ef601982152a651e262a197732d2a357477c477d890660d239bc04724b91bce134828e8d87087c04045f5a4fe03ea2e3c75d0b57016c00888ef02da4c922aec17111d5134656583411655132695c965888374ae45ce841a88f71c2443993e502fd0d5e231958886a3411c99d43238d324eea163ca8b07220bb45ed41f7837625ac94d4141817207dc0a0427791fa5b920fbd3f72eed05ee309893e82830d640be413da8b23ada070c5350b550246361817c80f302441f9813d00f2024438c81f706a21b5c34c814106b20d5c1978ff114122db45b1979716c901e604881f706b20d446cf813d00f213bc38c845f0d9652ac2a383f307ca497c0bb957d004a58ac0088013002a06746ef975502f612d433b86730cc603841168edf1fe22c6a0bdc4b902f6414a0fbc07907e605f20a0c0791b3e13bc1ac814082f7144c28593e5024d0506aab81f6827f075415586cb27ca2dea048c091027e1c6409e86dd0d2e01e46cf84ef02f2066c5b7904b318605ec86b817d2ee245ac1918140827f01e46cf84ef012205e409e8b6f22d605f438c9771064602d40bd81bb1242066c825960b098e48cc09f8719027a024436e80791b3e13bc0bc98c316de066c82584b50d2e05ec86b8c3882f701e46cf84ef02f2066c09e916b16de412cc61871900d605ecb0584c7093105ee03c8d9f09de05e40dd817d016a248402f806b027a066c36f817b0cee4bbc036417b9b3e04f403c84ef02f205f4bb8916b16de630c38c83230286066cab382d502830a3c6e78890827f373c0618223162501b617f806d06090246048813d00f2367c2778719027e19dc33f86d70e0205ec1fc816b09a23a24a3b413f804a02441ab835106b204f403c8d9f09de1c6417f830506ea050436b817b027e0fe20bdc4c912d90506048813d00f2367c277817b04ee05dc1fc8141028a55ea13bc35705fe0dd4182802506a20d6409e8d9f09de1c6409fc16b016a02bc268813e82f702441ab82ff06ea386c365802506a20d6409e80790e32367c38491c10c8a0b1c32384b92f6610a422a8b110b0a05ec1fc859f016a02bc94c89ab019253220bdc357060a080c09e86ab02a205ec1f4976309ca201c8288ff1103e16c48fb413f91e211ec09f9555167e1b5c7a6827688f7079ca2c427785b20a342e4801d2ec904fe70d8f5481230d441ac813d00f2367c27787190d56054409f827702ee11ec2e385f50406024426882991cf639fc70d984d2bb24cbc517955709ca202c4038779103e) (q (ReplayFast.packedGroup 6 0x2f221bbc5e5087a036c6464373835e4dd4a19432b922a258a192c4b3097d090e11e8325033621720a3c51706860cbc12182710aaa145c1a1832f028e5cdc1bb4147816e1bfc121832b0296051c2aa81bb005a1d7c6a583728ebf07a4ab943778a2e0cbc1b98342848708f4121976086eb19d4b7043738aaa09cc7f0823d0ba90dc629a852f22b10aae1168227164a230c445426b914e1dd4412864f089e1aec30542558c9e3e7211cc775104a25020d0d4ad0a1a564a0cec223032f003c112417593ce27d44ee408d917a346404683e507e20fcc6b38d77197e068c6b8408d811a0aac0ba856903aa15ec0cb4175811a15a40cb8c93194602342b4819702ea3c9c68c8d5f055608246498d63085233ccaff8d6b1ada35ec28494fa832f02346af83cf191105d6052875e811b05d40d08d5f06e60ddc6ad8d412a26359c04693c129ce092c6bb8cbf0b0a14cc133837306e222f468c884321420d045bc408d86ee0dcca898d671abe094c0cb808d197e00f4045819d02a202ac39c87771abe22f411c419d832e02340ce81d980ca09ea0cecd5b032e0aac6ac8d331afe355a0cbc19700ca24840ec419784a6065c13581d8832f0ddc1b995131ace357c0ec8d19240e14ec4214175916208bc0d08197033a076412a80a502ea09c41ba48b1845e06846af808d117a09546ad8d1925e232fc45f87770e7254146b84375959a09ae79c8cf2834306840ec80a519e6357c68c8f27198e35c211cc8bf1a3106866af81a1032e0ddc0468cbf007a346479388bd0a7648f43bb8739047235dc1358d412a3622c40d58377032e068411c8d7704d635040468cbf1abe346429d88bd007a3c9c91e87770e7222c40a88d331aae0cbc1b9837106b60d7c1ba80650daa47e211ccd5f1a3214ec45e808d197e00f4793923d0ee62074079837306ee0dc411c8d412a26359c42194af2b2d08e629d803d247a1ddc3e0930b0ee6207439c876f24ce546c11c88b08ebf02340ec40f781b203da11cc1ab254a08e466d88b11936136c38693410ebe522a1bac2ab055e0dd41bb837117362ef446a8bc4976b17c4ac94a3d8ab645d2419d5850d111e962418d908f471c548c647a19f96056c7a7479ba2b21ade1e291308cbf116432f46ad82b63ae22c3c67720f511e61e8914e872b2914565807113e107861aa830481f3568c07c418f8e462a2c038896c82a70db4318937c810f114402083950bce036451e930b08f22ed435b86ad0f761efc0d481530f262094ad0829b295204549e186310f461e943d0879b031e20cc15d80870b0e07827acc53317953d2e8a891c28ecf1d9c42496369e93347431f4d6d9abe111c6b64f3982b2356a51ec5310c1e4d4c98549ff857227fc26b8a3c9e430d8cc258cfb21511f863f096449e0353e416c489784063bec79082031e023e6444b92d09e4315047cc8f019e023daa765cf6b1d963c0610182151df702047094edb967e554a765cecb1f2e15147cd8f6b03460fcc7624ecb87ca3e424dbc52511e6627436e47ef8422530a217c42f2e850e6e3ba88250eee00fc2f287ef1281070e1cd81c2834714d44db40998346026271ec04f2a85171e04685c684ef071c13b47058e0a38f2525c199210d16de0e285b692ff1504790486f811a21ba483c08d120d25a638c88c892bb1c0c4b4470189622572031c06312fd172638085c887330e6452540bb809602ec4afc16d011a257a47dd54711f5105e0d084169c9b143472649db86ea51624bcc53f12f1127e1ba849e86a70d4c4ed488586ee2212208c53f08212bee1018afa964b47fc1164b0980962c92014c0291611130e2618eda89a74c7c2694ec78a8e510a760c6c927bd3aee7a590ac94ab4c247f8494f8a7e253a521ca5514853926863901d0a3a441a455c0b911552bfe17b8afe9aa3186cbe44c219d6a50825f6c71d0d124fe47804a2f84f60d0a4c7cfe32e75190e81c8bf68a43092c1278fc730bd1236027845b26b508ae24689910b763bec11583f109de14847638693091651da290cefb07e22644ae38642845753942c985bb038e308438c86c90e1221d477d84b1096a2644979862710ea17cc4c78d5130ea0a14987822b1c39123624695d313221482246c48d1322164c126801b2aea14861f89476891b1c642dd8efb29ca164c0e3848d049a4f0434e8e9f09de25aa246c5bb1df653940e38a2f09de2fb4141848d0d3a23cc39781f312d512361f887190b763beca728593038e1b6c3848e9f0a423f0c82e848c97db28bcae989910e3216ec2c981c7311a2fb41a5869d1d3e148475d4a2faba6264438c85bb1df653942c981c710ea1b247c7943525e611ec98782ff08be0a62321c7190b7653942c981c71c923b04321869d091613bc5174dc5a21237124f3c1a9035606b44f345219df613bca7287190b261b6c7e190dd07e226442dd81c70a424d4275dc2ff261e08b470ec5732201350e75d8d431f3a10dc7ac4d43886a113c7654d13886a38724e0cf7713823df421b9074938310d42278f729323539477d85bb0e323d540e389911e7201e42c98d130e061bfc4628287138224542aa92eb1f860d6c7e68d429a27539438c8f55038e26442c991d11a26561279cc67f2f5e5a3c689c69d1a253beea728593038e556479c8195036e3bec2dd871907e23d242b48f551322505cbd78f671f1e) (ReplayFast.packedGroup 6 0x253e046894e8c2302343084e4f811a58d2713c08d1e49386e0468fec8b3302342cc4e19811a4db26ffc08d1e75378e046961298ff023463f4ddf811a474a6bfc08d21b935ee0468e1a99b3023466c4d77811a3bca6b8c08d1ebd269604689a49adb02347ae4d6b811a377a6b3c08d1c9d35760468d5c98e302346384d5f811a3ada486c08d12192a6e0468a9a9ab7023491b4981811a2602475c08d11d501a60468068929702344a54873811a21ca6acc08d2ec9355e046989c9a830234af54d33811a58ea68cc08d24d933de046972699e70234ab24cdb811a5eba64dc08d2d8d31a604697e498770234bec4bc7811a5eca5cdc08d21b12dae0469584963f02349f54b0b811a518247cc08d11f129ae046932492d7023497148f5811a23d24a9c08d24f9253604692468e13023438441a5811a0692499c08d1bfd07d604681f4911b22344628968923319cc22a8918911b0234276869b12d2561429f926e882b50ec20a97468ec3020406145d1845a02342e881c70c4a1844336893f2fb23d5cbb0429798d231b461d8297161517fe046828512a5174629f98630af9163e7c5910f220e20548014005800a4baa2b7c3910ade288459a8beb15222fe4499965c8adf163c2b78ae315be1b1c522458f94325e9450e456f8356163c5f48a890ade2cb22c7c71112925e945984489811a1d84bf2447f87222db45b297a516d1052601193e50c4e05241f142a188be4ef2086c08d2832008c8f340eb8a6a553a002c08d25e60d541a5888d037200142c0984d1eba55dc70d82f32aaa14840468e1b1eba2cfcaaa80790ba229541f98df7263e392a002d2f306aa0d2c44681b9310a01e4390800501d611fc37f955507ea16ec1508489129a0234184872f0b1e1bfc38180250e4204347d888fd0bfe5054a3b45ffa1c629ac5ab410d86121bfc38180250ec217fc5e3810d033e438c7db8a6b0ba12536035894c8913023439080eb08fe1bfc00d8ddf09112536beb947689134a34a3b42a1811a0d541a584890026008ca0c82a3018e0af418f82a0891302341a583550e5e1224a0c82a32b720bcc6494489811a4ae400e80e31bbe11bc20d84b888ff0234075800525e60d541a580790e4211fc8e095650d9a008c91590a888ff0234075800525e60d541a5888d0372621401280790e4212241fa85b50b761b3467d8fc51b525ecc23f94151736095c2e8447f8e420d541a584b9011a009403c8cfb1b52126c2148e271bc60c0429283092e166234535847e891303ac00285490e424bcc1aa800501d600940938b3f069601e424487ed1e41122600287210dae1a5c59f896901d64bcc1aa834b111a06e4c42807909123d349158df722be507c2128cb1181a25342b282272cb20c024a6cc9b16cd122600287210dae1a5c4b480eb25e60d5444681b9310a01e41fc90a70046507c24440eb811a00149798355069622340dc98850936009403c872107e20fcc36b89692aaa2cfc34b8699163e12c41d4812701d62dac00d83b90ace336c52a8099129a25aa66dcb5703e627825b5c49b28623fc423fcb5708fe2782075c08d06aa0d2cae7950d01d6008c00e863f01952c7e5f98355091312245669651163e3f645b584d716cd2c7e58f8c8d85e617461c88a0916da2d7c4958a68891352747d295b11851001604692f306aa0d2c44681b9310a01e439086d50d9632f4002845f296a0fcc2a3925f27ca00440098ddf049e0b167f896510bd9001604692f30d961b541aa834b111a06e4c4280790e420014bec8709058a122425897b319260bcc324906321be089cb85943d1fe22d5a244c08d058a1c8497986cb000a1c240dc98850daa0d541a5888d27ca092c25c848919362d5a162c08d0e424bcc36580050e125f6436a81b9310a32f41aa888d00f23be42e8828d21be5f5c1628649315a326cb288dd28ba3023497987210d96001438481b9310a3be436a8355069601e498b83f92b0650f4a3b4005a5e61b541aa834b111a06e40129885191a24442e88005197f555c70c400584fa32f436a835500f21aacadc8c930406326cb288f6b1f3600147c14c9ba196271c1e0901c991b02341aa86cb0daa0d2c03c872123be12c4bd98c8d19270204a3b4c8dad5e2d5c7f88df7196255125e4c08d07fa596c075488da5e64bac04681b9310a12d4390867f111a063c1f886cd2f6651da0c7c677111a0be433f81b92b3a01e408584b52f9247845e4810b185232346448a8b031e25b42b88e64991b455c7349149086e063a644c44f06f92f2682290850bd92df60d793be8c7f5f7431f48e5811a239257bcaf7159a2df48664bc3811a548406598709737612c1274b79811a1c7431d84b51f812c96009802300f9262e009898a84870d3412145df8f3e177a547c2ed2dcd279e41f856d2fe5277634485771201262e0118a8e92c7171405e97f480fb01f44a2492189de11c248ac015053a496246ac08d276d230e17b92dc917f218430e8cf6917b03645e147a99c26548c72f47a79aa2186c34d86971d151286046848309410d162a181c50be65c5429286c90d9e437a184c2030102425a11dc26724c9000618485350d82162c1a287a70f52499c3ba823b0002074a458c08d0a7a19b43308575313a0064792485d931621741e383bf1d0521768d383cd1d091d7e54a8341148910f656c8bbd0682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91e38c8c3b0d96437c03c925f0022091a169ccdb0459091e292862706b625e41238bec84c3088c175419d821e03240128079000a1c640ce83f116de1b748b586990d3a23cc6119557049e004c00d82a127ee497c03d82eb0d8a07ac169930f04c2057c566419d8e3206741f886dc833b0fac08780c9004a01e40028e1b0d3a1a6c4798dcf159a067404082eb11ce117c58e8b1716322c841998fa687d7043c0128079000a1c6431f86dd21be16d41f583f711ca2c4400c825b0be2042cae692cc8c7f043c70d863f009e013445f463f81920094479855b0c7e55249a1463f8542043a1bec37d19123e4c21a8f9c821f1c64087869d07e21b5a093ce9f0ce1043e03c81270852042c064925f002a18fc34783af0a4e5fc435085c10852606c1f2810e8d4303240938429075e606c03c810b000a0d6c36f822b1b3d18fe03c800512d218fc661468f80f2001438c8d410d1e555431fc5c106b5141e0f5863e875b588c11241bfa0de056c7b9413d9dc23b8c5c58ee6824f03240128079000a1c644be81bf3036497c0088013002a0fc436f88c90dae555409386990d3a33cc1ad814f027a064ca3f81f31d5d04f638c80250d32141c34e800509e604f425c83ad2cb261d44ed413d8d2e00944e59081093e218c17b813c8a0f156c7db965928e2064c279867f097106fe1f881be87ab17ec16b42359d3e2dec2af95b311fa0a7c35041bf92fa032401287190dae049c34c89c10ab206fc25881231d7506fe03c802512fa0eac59f87190dae1a7434b80c9024e001443f95550d3208d40f7850705a62704abb82030a9623241568971037e0fcc00286df00f21c6436b869d06b6094c46486ab04ea380c23b83d5132d1f3627284dd132a022c0ad8f708a0f4fa4c2591e487ab0f54a1b877b0ede072a1eac3d521723bdc85b8f812aa242ba1eac535247a1dcc40e85b10b12424a0dfc719004a03241d58b3f2aaa1b5c34c869d024e001443f823503de0b4c4e085592aee080c36f807906b61a5c34688c9055a06fc1ea83f3000a1b7c03c87190dae1a741ad82530d321aac75792ed3096380c73385071c550f562b48253065e0ab4064802500f2001438c86ab074a23dc4c58f49045e09a48f2849b29d20f8c14a8e0307aa1f343cf830f13e61ab42838e051c22056c71d46ad9c4a1ab470745078a6a48f43b787730ef6207491c85b10b12391a0dfc71901920094093854b1c8a3a947508e9d1d4e06fc28383e51d3527ce57a89f315de4b6c52449c1aaaa1c640648025024e00141d5887f0dae2cfc34c869d046a07bc2b39827044d08d601283050102428c169855b0aca08d2169d2c105a6008c679487f8192009438c84b7114a0fc47058aff0326232436b81270ab61564467887f0d3a51fc9f489710a1d25f60648025000a1c644be89c1096e0fc470586c5024e15d417d49c1819201e4002871930360fc436f86d70d1a1a741ad8275045e2f3c5ed8ae1289a2fd24bec0c9000a1aac17f930f13820ebc4be49c1800a0bfc1d58197261e0324355897d95f6225e72a9001220a00d429c953303a243ec3ba92bd104a4e820cbc07b0102017c0cb475797b6286c5fa8a8b0eae2f02293d2fd1f3a344c71043ad8e3213cc4b284b8875325f456641419efe50c2087c37d191227046a18f9b03463e42064c5bb0e32151c36b86df1f0a1474002869d00f20d6c197955511920eb41d4850d0a161aac064825100464da46a0810f251a149a064cf85075a150444b828301920c2403d82270281297e03c810a912f0ea403c810b0e3214341d485bb0a8e232459f95550dae1b7c7c2851d1bc6297c14880050d3a01e41ad823f065e0eb43558d891f525434293c5470a82149c44b8c151d963e6260acc89182a2d32644c37d086e113c8a44c15a98e305244bce03112e46bc49e8b0f1cb6056c6448c00828316ec38c85470dae1b7c002869d00f20d6c19783a902813ea62dd87190a8e1b5c36f80050d3a01e41ad832f07521504116891302813626aaa8d889f0b00142dd85470dbe1c6436b869d00f20d6c1f98274969b286c5fa8bdb30da2f9a5a1cb49169a2d0cc368a049c3b3fc47204de38a8216ec38c8547167e23241d495d32f72609cae988dd000a59048fa90a31c39297e7798de309de59220bfc5c104ea151c9f185c12dae090438c86cb1f1e05fc384828526ae52acbc49097044e05065958b350282280c7c2979714bd3e16085808112da3e127d3c4d7221d3e160398e128a43180436f408d811a1482419c08d10653d9e0468f66936f02344db4923811a248a2d4c08d0b5133ae0468cea9b3702346cd45ab811a16aa4cec08d13392b9e0468ae69ce302347384b8f811a2e3a0f1c08d03c51576046855c9eff0234c2f447b811a11ea09ec08d02793a260468e888f1302343c44f7d811a4892306c08d0c1923a604688e89eef02347e24f5f811a47027aec08d21110c7e046831e9e9f0234a284f4d811a45ca79dc08d29bd37860468de09e7302348454f27811a4192354c08d0d513c960468fb0921f023448744c7811a131a526c08d14992c260468b0896ab02345aa4b7b811a2dea261c08d09853c8604692c498cb02346324927811a249a77cc08d22253bce046982c9d8f02348c54ebd811a3b1a75cc08d236d25e604689789d6f02347e74e85811a3af2741c08d20b1) (ReplayFast.packedGroup 6 0x93e2739808810b13ac2738ccf19a611449458ce10f761efc3c987c5100e16341ed83d909be32ec042858502ba093c665830706260a6c66246fb8f421bec6678cd319c614f49458ce10bd71eec3df87c5100e16342f58cbb0d56518a37dc7a109ce1bec6d786b1a516375c35887be8f4311443cdc44f1b711bee36285370d111b16273980d303e36e2358c15b30391ab622886888d43139c64e982119511a3e27388b908964aea344d80d0fa25662338c537007a0e9c3dd87c5301a37541df8dc28c7f18fc6be464d8ef2202a31fc2531a360fc46b98d610896333210bc63f190a085c697463f8426084465545ed896a1c7411845eb89ce1372104c44b08a2342a02cc54d09d613a41048059247a1f2c1da45b180e62df459b81308acf0b747a290a289ef1aec220884c82f3050c1a4817889a72f6c5e7833517ed128e7cc9121198e404224fce91093e0f2c751449f893e0f1c1e28e94893f3a348ec449380d20ee2248c18916f910162028aec87d724fc98642c580d24c7a140c5cb25fd09e687e83c721ed05fe0bf8a8a83870de4567833d15e106fe711890c82ff0b7c5e0413d95160e4413f8bc0821f356c6b340c98d3a1c22055c3131ebd0066087819d0b8202ac1f980190cea35ec13d4019821e02ac1f9819d2902032409e801908be19cc67f84b9002a0ff494a40198b82009438c84f3032610042ad857902fe006209ec13d021e02ac0d3c45f214904f603c80050e32043c05583f3033a52042e080c9004a13cc0ca813d0cc2069c77f87090d9609ea0d3c17b02ff184413a413d801e05d49fb85690af235ecc418581261e156448486fb02be592c56a930f026e2b72055c19d021e03240bf861b27ee606ca55925f002a0a0431d8955058a0f9430d80250b5218ec00a80130022184ca4085c100f21c6482a84ef029e134c055832311fa127c2928ef9024a159c13c8063034902ae30d80250b5200541fe80130022380c12986ab2d82069c0d2847b024a5b94c5f975316f6080c2c2813d015641a47bd90731dd6266c83f40abac3a42cc0e5961d0ede1ddc39c80ab0d5a06fc1e480572446070c8b641bf8f42482209ece03048e380c24885b1103620843e2873907d604f47fb81bf0926056c63d8f708927416c71d413d9da604f40478ee087d7371c7fb8ee8858b043c0bf80c90c36497c00a82810c7625540ce948107fa004c00894ab30364fdc2e08025000a1c6434493f907ca247c7478323187208b455292cc8503043c0ce948102fe032430d925f002a0ff400980112956606c30985c1004a001438c86770cca13cc1f28191032606549bd9755311e421414082fb093e0b640d397531e990a0630982f71212069c4fc8226848f14d49c9923c834f1a643658a2282ff0674a4085c1021e032401280050e32197c1f983e527ee091c2798193032a05fc61d862707560a0417f83052506242416281a705a70ee41db801d07fa51fa0d3c02505fe0c1416282031876189c21486ab034e1b2c74f858505a61e6c8a742d385a64284a0d900c858b07bc0f688f31e990a06140965f05890a069fb865f1d6a4c3c96641a796de159c4db417f848e043c1f283f301920674a4085c1000a05fc1d580251222185c32f916b0e3213cc0d393f704a601e43558281060a0fac13a449189f214a42f543eb84ee56ccb8542d384a61ac416985b10b123c3a169c81b1042208c3e288090ef20b4c09e87cd1dcd0b4e129960d1d890a0619797230e061bfc2e282c504060a0403d928d2ae25b9498782d30922434485083eb1e61124627b903287d73cd41e28f2a85a7468c8cc8f372326266c7d6428189220b141018e03045207545bd858505a6272451480bf05021e443a180d301a20fac32683d1078e428490643eb99924284b6c42d385a60fac2518f31233e428481743eb96022b5c96a89fc85a7264c7d5852f0ed61dbc3b987c5103a16c48d191991e6e31ec8c942c58102263a0bfc19d0b8245ac197810f01921c641f9817f1e75091e08783f3033a1704064871908be189c79d8c3b22d60cbc0bf419d821e03240128079000a1c640ce824709e60fcc1f283f10322064c9fb937b05a61b2c1f5952f0c2619d46ae94ab24be5cc447e80132d7a0b121f5c2d30d9635ec32f83ea87ef40348a78f132296068c89b43eb85fe4a0c5e3847f28ca52743cd83c5162a154a169d3f7004a1b748b586990d3a23cc6cf824f0496004c011925f0c360bfc67981f328fd091e08782a10022117c0ce86770972032401280050e3214242d4865f05fe23cc3849575173906761f9810f27ee091c0ce86d50d96032403c871905a60fac22f82a1002242941fb8229041a38747f884b51eba2c6a1fbcff1045a5944ab485ec87d7067412382d3021e4fdc36a86cb019201e4002871909e60f940c8819326f60fac92f8011002a35acbaa84931fe259447dd8f9487d71b2ca978cdb26850b4e08786d50192009403c80050e3252d4024807b1ed213cc02f83e50322222c44896cc848f091c0cbc049032d091e087819d0d9603240128719048e117c23d819d048e0b4c08780c9000a1c642cb845f0daa1b2c012981b054223140098229049a3e3c72090a313710b4e08782d32e66004c15042d38e32043c365845f0192009423d4247821e1b2c064802500f2001438c82eb04c256cc123952f05a5)) (q (ReplayFast.packedGroup 6 0x1bdc20a4183aab202a437884eb09ce060c0c5818d09d2315462b8a33185e5224612844126c22c1c559833314a60f2c2d8444189d213ac2738c552912309437886f50e321c7492b8c5b18b22c1c19a8854839f0f04054ccc11ac2110400393f707ca0fc425f80a92956360c21481cf07b513862918d1087b7139c6eb8d03301637420e7d80d0fae1f1c67a83db300e3792054c00727ee073c6818d11015233b20e7c4e10d42148c0e785859a5a0f6c69245239bf60f6c6ee41cf89ce02a40e78dd70eee056c40484de89c3001c2a3842924be00542708dd71a5a02a46fd44e18852001c221843709c216142f893210b1a120c29183c9306202a464e458d9baa02a46fa45859ba202a46f545239b9a02a46e144e1800e32146958d27079217c499084831a4512fe6ec8dfd015234ba220cd6107ca35846608d69000e4fdc1f88d79000e13ac27383dd01521f5c6768d2d100e056c1ed84e10852110c35591b91a55105637a8414882710dcc0340a989d60f743e2881b0fb61de439d86f103060634374853504ca325c0548be3254d0fbe30684bf1b2908262f480dd082501663e487d53021001e02c83ef19c201641f78441196a001c67382091afa113cc0183e519a511061f780590882335c0038ce71afa558467044418882082402c800707de339c6be83e519c2600c66944418412016400383ef19ce35f42738cb70a4631f41f28ce119a6110435d981119ba1f5c39b880702a21382291c05907de082422d89df19c6001c67383e519a660443ed87792a210fbe1f9820980b2001c6be860707de10a41048ccf1b7e36e42278cfd1a3e148c3b7868b2b96368a291c7c507d21236c088dae84130fbc214860700b2001c6be844b087208242c28dfb19c23794696848d0ede1f141e198111b92027c6eb448d8d16572c6d243ef8c9a181c01b8523091a001c1f483ef1bf60f646eb43ef9afa14dc1d387bf100e1eec3e2800709ce0fbc26e8ddd0d7e16346d3954b1aa512363268607006e148c0038d7d0d1e1ac41e683c30fce1ab4c0a83e90b5a4a2c2468deb0f86220c3bc8d3f1a62081c4dd46b18c9a181c01b8d7d0a6e4c02356c0071afa37241f78dcc8d1f001c6be8d0b07de3442326c059000e35f46678dbf0d1e36e2303c059000e35f43038ccf1b7e36e4326868fb00619661f48dae8c9b181c64a8db900b2333c6be8441089e10d46db8cfd0cb236ca303cd7d0c9a181c2258439041216146548de50cb350b439b805d00b6257a303c64d000e19646fd8d2d00860f6430346598c9a001c6be868f00820fbc65780071afa01041f786ad1bfa1b0c69f804527ba373431f87250cb11ab60228d7d00820fbc00383c127ba3732347c64d0d1e001c6be8d3119da3214c09942d09f6200c0308d150e4a18fc691468f800e35f402183ef1a2232bc2e3942c8ce308140ee464d9afa0164670844b0a46010c65b460787d2375a1f7c53707dd16b66be8537074e1efc40383d9302637946eb8dc9013e37ba291cd7d0a6e01640038ce719c20fbe1f79812891b001c6be8df51a123754020845107b34b64c0840598a4601646be83d9007a14c41d387bf100e604c3e18779252e34b202cc52307b235f424685ad07ca0164079864c80b335f41ec8523091a16b41f28dd73026202441c8807103e1aec3388d0308b6277c02c8dd91a4a375413288e30c0d19366928dd71a06604c3268d4c8ce3123429183d91afa19c46e898150fd62014c098dd68ce30f942d6c52307b235f468f85ad1b6655846dc45ad9b721aecc09880b100e20243bc881f107222ec647884d1b46351c4c18d80891b148c6be83d90a621bc42758183031a1ba42c483dd0fb61f1439d87791036123468f82650152325c5f185ac891b13ac1ee87d7100e604c3e398151bca34b427583dd0fb61de439d803b04ca3534a7a8d0b02a2123231fc4eb09d227b22f5ca6b00f5148e6b984291afa0f6429884eb0d76112c21a844f0bd601646d983e51a4e148c6e845eb8882112c35d853109d636dc1f28d2b0a46375202cc3d91afa1aec29880a509d6016431f867119da0f942f5467189d60f94a56850d2b26348c2918dc28c7f001c6d5809f07f1016635d85311ac20f94275805919da17ae681852384ca1fe202cc9df1a3613ac01d82650ff2376402c8d3709f60f2464e43db811613ac2739805049d0f660038d7885370efc6e695c1079a32ba04fc4830772027c2778068839f09943f2400787e2001c6b040859b760f2464a40078bd6073c1f38d7d0a6e001c34484290872112c1048de501ca02146e495930906145429183bd06ce4ac2042c3c32b1232a2003c5eb039e021431f83f51afa32d4003844b19c1001e67084eb09ce13a433887bb0f7e1c943e287e7100e0f6c1ec981509ba001c27e8cd70d560ed414d8cd08bd7073c1f8863f07ea35f424b8d610a6e16143448ce10bd619c60ed8cb68b0b1114c1141cf810a0fc41f3863f07ea35f46698daf1a06375c27388b908961eec3df87e7100e605426f8dd102a2073c6e183c3193a1cdc33841cf8d1e349422588b90f761f9cc0a8dd10f861de4355829b092e37541e58dd90ab215f4a318203039e352214dd2012b2502161f883e70c7e0fd46be84e7010a0a6c6d784510d610a6e6be83f50c7e0f9c1f880850df614ac356879b0df614ac04286ad0d89) (q (ReplayFast.packedGroup 6 0xd5c02640ff81fe001a004c009013d0d5e042818307b6001c33b8cbd03b637e4686835701fe379a1abcd2f0a461f1c3df91c683b70f3c042c183000e139c1f0808506ae32946428cbd1952320422681db0f761efc3f388070a46137465086ab042711546e040ff88aa120c25c40858006027c0428c911b5a365a042c3e10306000c0038085194a3264642821719521e5c3bb87c103b6471c214844d194232042f894c0810b0f842058183010a34ac10980ff0fb61de43cb40ff8306027c1f48dd5302203fa042c003013e001c042840d07463402206c40b00060f840428d23114e1ddc3e0840d089a3722206c3e1106e102e001809f1b9636b465543e18006027c00383d907c252d46d68daa87c30f6404f800711ae32521edc3cf1be10f660c1809f07e636da0c1c3570306322a1abc09f008a4f74127c0031ac9060e1e6804d809a3582054c3f31b5502166d6809e801714fcba24003810a002c00180a9078237c207fc3f51be902a61df80858016000c0268dbb078a36da005c003009a02146db83570fa61c9c0054085813e0fa407f8003010a1f243ea83bf1bea60446ea40858ad2000c1e1863f077e02a202ccb8f0d92254a001c007000617c402c867308aa533202cc09f00b20fd402683da80b30f8402680851b5e01641ec4085810a0f841e085331bb260443ed87d30ef21c9c1278081030634ba042c08507820f0c6554085809a02121edc4411b7d000e0268003013e001c6d983c10786379c65080ff2b0e37ac69c863f0f921f54c0883da87c30fa404f43db87d237421abc09f07ea0fa42468dbe82b311545d7404d87e6027a001c09f07e6000a004c04d0542001a001c0090006001c6db815919fa118c1ab415982b200240018db701b6601c3f487270c7e34d41ec80070a7e19ccac380ff2faa32546df8d930252347c29a87ee87b318fc69a809f1b760f2464a97d717590566001842906ae056421b8db886af00240018db706ae08243f487270c7e34d41ec84fb19290f6600384eb09d2015c1e483b51b76152ca9e435781e63604071829a8013000c04f800908560fcc6dc400980121fa43938003013e0fcc005c63f1a6a0f1c1e28c950d8636ea004c003013e001c27584e709d2601c206840b0016002428184ff076a1f243ea83e102b24fdc32c429b813e3a640acc09f07e633f2001c3bf000610cc6f78003086610ec1e18ca91a163da41ab400380061eec3e187250fce1de41e1863f0782601c14d400389ce13a40ac840d0816000c27c83a686af0d5c00341598fe21fa43bc8727078618fc0ac83c1053702a4127c3c10c7e027c003824f0536561c67783a388c616aa14dcd0d09f634f2127c63f0786321c12783c11955093e003853f0ce603fc99f8caf190a080c021972c82b31fa4393863f07861fc43bc8007078202a40ac8cab190e14fc33980ff267e32bc10185332b3632120acc04107821fa439387f10ef2056469780810a76060e101959a82b318fc36180ff10a234fa07fc3f5013d02a66528d3b0d8637c204fc1830152027c07f8d0907960efc1e68d0d1a02570464040ff813e55641ec81830152330437884eb01fe0bbc127818b160a30b40ac8c4e849f060c07f82ef013e55640548cc10de213ac2748b07185e056462b40ff81fe027caac824f0152330437884eb09ce11dc6188c5d053605660ac815b14a60f2c6f7429b87b202a4660930b0f7e201c27384df2522353a0e7c2df074503fe12780ff07ce027c0548df5079637f207fc09f049e02a41f3829b1be9027e1ec824f198202a42738d7301fe073c0ad84df1006201c3f387bf08264c2c1f3824f1b9a027c6f541cf830602a40038d0107b632041e787491a1903fe66080a9049e060c00381cf01fe34341f38d11261613843dd40ff998202a401e84eb09ce13a40ad84df1006202c40387250e9a1efcacc84f5076a002407f43db89da001c03095751b7a4abc8408d6b187612c4c15869b0c410f6605483d9082a113421d8def1bca12fc6e483db039e37e21edc0a9082a11341ec8def0876379400385f107b510561ec81830152342c68484331a0a12fc68081cf082a3432270c725078618fc640958719dd12fe04f824e882b001c0c180a91a1610cc68285f107b234241edc4290a7e2ea21ecc18307b602a2127c1830152093c1ec83db888e10fc68543d999820f64c0687c50f76060c05481db097d0f66127849b030602a466084e71bae340c20a815b09be201c3df81db1a49093e0c18cc10152001c273824f1bae340c6ea815b089a0f6c26f88070f7e20dc9858dd91bba19cc5c78918849f060c66080a9007a001cc0687d7100e16142c683d909c2093c339852d971e562a127c0a919821a2429681831bf2093c686458d830602a4214858d1a1610cc68285ad1a1a0f3c64083c11cf634022d6c0a9074a16b4003458d885202a41d28007089a10ec6f2858d1bf216b68dc8673171e0fe22c6c0a9079e32a41e08e7b1b9116160c180a9198237bc684844d049d148e21d9806882b060c05484151a0512fe2c28cec88830f046fe4415888e37520c1c1830216001c0c193fb09d613a403c93610c4a12d45f4418d80d62e720c1c0f3000e1174231818309d6139caac818b18ba30c451a818d09e6064c55a988f25b6317a0c6c6f109d6139c0c6871d18be256c55a418b8e02) (ReplayFast.packedGroup 6 0x1b443c095af29c20a9c95e988f069e0c4c00a801d1eba497c09f80971ed23c0cb288e1e827f1b2c36a81111aa2026c95e85f32b5e623ca70834f0c320a9c00a925f0f020534bad86d1003a3d7418980970f05044604d811129c20d2c09f82ff157904fe08885f3013604fc3138019244104fe08894e1069e0d2c18992bd0f021b5430f8547012e053498882ff04be2e42088c09b0222110416082cb029214fc20685f3027e052430f853f0222110416582c101360d3c1aa82a915763da476190fc8293006408884410daa026c2f986272dee0d2c0a48429058204fc04b818d04064f54538917c831b026c2f986270292044422082c123ad044609f809b0da21b2c00c811119b62f1c91841118daa006404b809b0be6585c30f8423022206342f982a9004658220c6c34f06260c1c21193d52cf2452c62687848293026c1a79423231104fe3238441013650842f9813f2ebe189c2a396e12f6d04fe04d928325720d3c2f980ef2b9e1b4436594211296191c22081c92dc21b5420989832c2e2444ad68eb505560c1204dc6d50be6026c1a7813f0551026e36a8097013600541fe93d519be00bc009801907f201e42f996170d5649d4028808104060524abd811108aa59447cd8f8301d63daa0a4c6d5012e026c00c807924ea014400a83fd02921b440e484410d520b2c322857b0a7e39c20a4c6d50be60a9c09fc0150137006404b85f307f204fc285809b054e4cdc01183e2813704fc30f850b0032025c1fc85f32c2e1b440a4829d031a110426182cd02220f8c04d84ef0349063604b801907f204fc30f818d02931b442f982a9316605220c6c13f0c3e18642f99617053a56f443e84ef1e9e07d4776413f8032025c1fc86d10d9617cc0e4818d027e18f4bfc86730cee166447e92cb16f657cc48b84ef251a04341a7820d04524f5458d413f8be6025c00c83f9031a585c31384550a22044423b813f118a55ec011809b251a13bc1fe8f4f069e08a470e413f8be6189c04b801907f2072436586d1031a144403c8e9f033a0014277813f06b5067604b801907f2063422086450c8e0b042f996170c4e14441a7834b1d6a072473884ef27aa0c242bd83a31635063600c809707f217ccb0b86d10d960724a7082a7266e0c4c011957b08f621cc1fc80232af60f8c28984b119a904fe4a1810c812f025c30c853f064601e4178834f2456067491a85f3054e0d2c18980a50da20cbc0c682bd059604fca01808105d6244c5a18217110651da0c6c6190a7e0d3c91592350be60a9c1a58313014a1b441978309031a11043548647044a4c8427f418d8a7e48ac38195bd2ae60a2c022819f07a9025e191819d0be601e4178834f24560a9c6fb834b0626585c36886cb065e072431397f911fa063404b93a925965a7c876418d8be6072415386272ff223f491a93911d02085c2a582bd09f20b246f4818d1ab213d42778e8e8a97029465896891686425c79080c2864713a40cec2f1069e0674191453b9cb2358c7154247806a091a288c6d10d96072486f82cb0b322c42191c61f0be601e4178834f24560a9c6fb831303920fa479184410c3e186c36886cb19b655d4658947685e302942f996170da21b2c19780790392508c95c82a9054a0054011811b245609a41aa83f307d20c8c29185110c3e186c2348f2309de0c1417889168a4714fc5b5857c8a230aa495692b909fe244ca86909689ff085c5a144f9a1be07f2191c5f305520a941918e35057a3da4116432380f217cc15483e907e648ac13482a50236007401180152572585c36886cb039214fc5b58f230a4a11041918d59263e126427a8375122d13d610f84ef2081052601183e32752142c0a4427d80d2624a08cc27d023223f2275c0132add13a62a3981a89cf2f2c80244e19ed63e6c1318f8a82a70894116805f13f1000e001815289bf000c3b340878006021a26ec00324d512fe00193ac892b000ca4d448d8006205a220c6d10d961c2221dcf9b089a4552215cd5b0445105611682271aba535a209d61b257110362bd8a6c881729ac65843e187c23f6c80243e1808600fc7c643db8eda49621ecc7170a210e8e1d18d5b044d0e8eb2096ff034a026c065430d82ce050c64142f1a5563ae2171cd7f28ed0a6e1248b2e849f2c8c3704217aa0e4f5cbbc41db87f24c5c7f8418386ca0d0c0c185f91f69060e1b283431f6504062a6909081ff12541dc40a988aa364204fc6830c7a0a9a042c53f18761492026c16b0ab90026507807314ed001e2ac89053069000e0c18d6f0006093c3a480068007000c04f80090152000c00481db1b950026042818300120f6c07f8009009a0214037800709d60a6c1718df91b3a379c10b810108663434231806b04522d22171c1db00110a6e004829b010903fe004808501fe0a6e1e78d2e81ff060c042806f009a03fc1718883061903fe004804d010a03fc1e78d9c81ff00240428183000e03fc1ed820988aa1e9207fc009010a060c07280ef0f2e1dd41e7879d1be234346c6888301fe04a41788d3c80130134042806f000e13a41ec80091b76347c6c98db9042a08246d9845509061e944418423045234d4a158d81055e2cf2104c3d9001236ec0428d1f042a14bc0268d9306ae33f414d80e31b020824a8495108537001c1ec800919fa118c14d43578252036c21b94c2809b)))) (q (q (ReplayFast.packedGroup 6 0x16cc0fa468994d22db4b138b5e841f080c2ad953d0b66152c7c4864b00ce4004882803f041e07443b787750f2620944a090fb090e03a409282ad05922dc22a5c5b300ce037c2a586890ab607fc091868b267a43f49a48a628d17152c99e85b300ce037c344855b2bd25c82344d33d272e1504a74804f05d6242c71e8ec88d0752f4531465990e24d222a5c21f040616cc2ad8e55200200d432c8a9f0a824fdcc128579220a43ec325853921fe0744a58854a8cb357a4a7497208c9b400487d94c522090ace10f855b04ea15e4159854100a118fe0cf819303320054011925f004e291a310c53f00ce156c2bc94bd2f824a0c2054389a58e0e2437c86f287df156ca9e853f0af2019c0cf81c503ce242430681250816184c2f883ee8c1b14fc2ff861502320a3a303c4b5290517ee41e8a21188e2fe4548811717c206c403984a525662faa1bec37d0ead17e633f92eb29d20fc41f988bf06ca05f41ae8143112917a668c8cda8bcf5eac2c045ad8e261c3c63c45ab84f622fa2c6d7f12fed13567158e6911be394a205d5030bfe0cea070c0811e1a55dc78b8ed507e23c64101821b08163bbca5a8f1b1e2a038478285e709aa2f5c76244d59b0e26ea070cf190d763b544328ec513761dbc3ba877b104a48e4156844f01c215b430540e19daa26ec3ba8825007e3c642278a6504be140c78880e127aa53aa205d577081512f6132900888eb3d3c75b40ed81da59ba18bc709062e33ca19bc01d2641070e0e1833687bf215c908436d8a7a08b215cc2b913fe136c26a436b957230dc6318d9918b50d2e9a4822281f31ce43a5815b01f10ac680a8ccd22490aae1b6836906d6300a150ca99153a18d4561424f8a6a099442141fb9f120fc412791051b060fcca55842907ca26e40fd803f0556609c15042ab9e6e464c8cc91a301b60aaa150c3f1049e44146c183f3295610a41f281fb137201241508f890a6a0ac47998f2d1e5e3cc479584bd08ea26643b789c32c190ac61f8824f220a360c1f994ab08520f940fd89b91f1200e429a804903a61ddc1ef89bf02b6036c8c882b1251d07ee0fd902c849f18041f983f113720f941f983f1220a3e241278f37232600e48d1815b29ea1ce43bb882d2069093e882853107e63e2478390ff21f200e40ad86bb049d0aae0ad82aa83f73e2406d89b920623b644c9902b00720aaa0c7d555167e23d42bc4179836a05e2087d2f3021e063c1c282030102425c33f871f09e5063e1018760821f5564101871f25e64bac1c281fb24a6020424d867f021e063c6b38c7100220a1425a84b72bee27847f894a728ed07ee0fd8079241d063e0cd81990dfe0504147410f84064bcc975838524a60d2c6ad81ff01021c7c087867f093612d44f0818f00f25df4a3b97f107e63aca0c7c6ff0cd60d8c67d818e8697080c97992eb070a356c0ff80810e3e043c33f849b24a60d2c18d84b52efa27842c2d0cb138e0f24ba0455d8cca1104309861911f907ee0fd8d5f25f6439a01ec03d006e010c7024553abe607bc54944fb844a13ec11644f9b14e299c1768b4688472a0453d8ba6871f045c0d7807325650dd633f8e608267108caf992bc824f16ec2da81be813b049ca24801b0b26092c34e809d09f20c2403c944b1596280c58983f1251a029c33d409da892049c04e878c824f1c647aa409d8b26092c34e809d0da6049c29e8cdb16d619a47934127a892006c009859307e201ec04e824b0da6049c34e85531e9a4ddca3b409d8b26512404e824b0d3a0ca409981272892008c286853d1966154a099d4490046164c125869d013a0ca44ae801b0e321c2409381c71bd2154c1ba86da824f209ca2480130b2659ac011809d00f2041c125869d0036049c1f8858d071e04cc2ae85850cee2e3c184458d85f60c14277863d0e2e19fc4c09476824f209c2c9824b0d3a049c17d83050b1a3a1a093c497104e164ca24802304961a740e3838f0e36049c2c6c3f126ee055a2c2c5852bb61b549794585a89202742c9966b049615743ff90e3165e12dc182455d92a20bec277831e8aa75c2ca24454d81c633c22a5c43529a914460408e6489ff25b452c44f5851e4e5a261c46718d23a2a23dc1ff09de3a0a209c081093d103e19c8f8d08864472206c441260d102e2a98f1687ab0f2c86343bf84ea0d34c5043a386be48641b24323812e551a178c4d3027a2f6a070c6bb01c10b363ba85030e550b2e021840e8583446c0ee900a84bf00fc12f42ab915a1ccca7a425f93761ddc3a5876f0fce54ccc2084d9250d094658f9368841b011ca1681e3020d07d687a9001220a48547c441c9a6161f0c3a680fa833b26e4908418d9fce50748358755199a1aec88d88a91cb10536036922b24690526022928d2bee2034205413f812a50f2088d23f0bf503be94e889e8137008c14e8250812f1b4436a86cb0222186409f97f9031a026c04b82748137006436586d50222354409f86d12ff2026c2f98619039223f40a480ef25722d84897842482931b2c36a81111aa201e409f810b0292186436897f9031a026c9419723029a5d6c80e83bf138d052608886190da21b2c09f97f9031a1b5404d80971e06026c36a80970222186436886cb027e5fe40c680791aa205220c6c5f30626337c0118276829309d4b289280827f044430c80790d961b546a8809b0be6) (q (ReplayFast.packedGroup 6 0x8b470697b728ee0044975908127d9166e2cb859b12d5179e8028e2b079e40422ebc71d15a116ce42d82988a37067c72843538a3649220f9c1f312520d4a2cfc04f00c912ce259810a8aff1b94552457d8e2e1b2c2a5c6191f1d12b64698e6e891f1bf474b8c6505a912265078a77172e29e45cc403d865e28ba018c03d0ee238c40188edc88db1c5c2f1870888b317c475544259cea0d9220bceaf24c1102ea16822687df122421243adacb62c2a1d5c7171b350e6e8368b66871338ac1e490068657620c9af432580ee27ba178c3f30b550b2e6208aab0e5a30ca15dd2f317010ace1d6808084ff2e4c53a8a0d14e20e3c5c441d787222a445f081d717f109e635d844f17ed08e611c89ba8487010c428420f8a7e5eb2105c5470cbd070e0e18ace83fb080c0ee41f7aba659aca4941cb8852438c99c82488383157c6a541bd8216557c7c4413daca2042c7c4412595b63e2a08ec6252fce3e72089c71d11d103a62f384c080cf019c074853f003a156c4438023002a0714a9e85790cc2102cb388683230d019e07480670a7e0074bed855b040200540e2857924be19b433086150bfe116449d860d1aae166447e819b0b3e03c47a894e081d303a400e97db0406221c2ad8f89003a035c00a85692002441472a89bb0a721dbc3ba94c30fce20941ce811321ea5c841e182cb297e43ea089c5410af2497c3258453128243ea074c0e9022610a4bdd932e822703a4214801d2fb6156c1008f8903aa15a408985770a7a1504ba78391023a0a0c58592eb036e070208ec9b904ea1a22089c0e90852005492f932e81d3007429f84290ab6080400a8067038a03a447e81132a7a15e42058fa30cda254cbdf89291de5044e29f925e81d3156c214853f002a17c492f953d1f4502ce830886d1f41019e0928199032635c410780b3022607f42a585b3033e0754033801501d20474727813d288e4c5412181bd05e104f61c88f890ad230a4388813d037b534471f413d95162fc4a368bc080cf019c09297db040606640c98d71110e083c059811303fa16cc2a58f89033e07540e281bd015a0e240e58ae12abe04f41a0889683973e242b481c182ea0e44614955f0e2236840e091050f621124420820b1505070625692550ea106f603381252fb606640c98d71041e044c2a5855b09820aca092c12503ce0caa092c11b024602cc08981fd0a9616cc2b490290afe45dc5fa8a8b14362cbc5f892730721044e0598113037a04945458bf50382048c5f884a531622f6c1b98a1a838302cc0928a8b0b66221c0e08a1a824b02cc0fe85b30a963e2403385ed03965f6c0928577002a03a492f974e839716cc0fe85ed02361b0c0e581fd0a9616cc467944f22ed072e15681bd03fa16cc2a58f8904060c920dec1fd0b66019c16485ed13a902ce05985810b66019c2a5820f03fa02cc2ad81ff05921b0c21482531f12192c13c40b381660cac0f386c30a9616cc089855b03aa06f471781cb15062474af485790a8257620e5c3911f1215a431882bb0f321eb441f81cb15224bac54388a113c5072e318812b0cba082c9758be0837b044c0ea85b300ce152c10781fd0d8610a4059832b03ce0e441d5863105761e6441f87ad04063e2401f825303961ddc3a581930ad24bac0de98ad03ee03ec54a93d3150d07de089863105761e643d6963f17c22ffc13f9411065e07dc57241bd807e072c09280d701d206f41cd8bf917c21c4cbe6439b8c621c4432e946f025614e41cd8e768757080c7c48a830756275419243ab89620e72195c2030d8607f42d9854b1f12064c0cc855b17360ab416483259caa439480085d7220902ce361842903fa083c129854b0b66156c325832b016615dc0fe820f0a96019c2d9819f0326079c484863707de275c23640b3841e064c2bb864b0d8610a40fe82530b66152c033819f0ab60cac0f38909082e17f44ea83250cb20eac05944178c6e064c03385b307df105c25b938e86573e240c9819917360b2413cce5521ca4004882803311bd07f610782530b66152c7c48067033e064c0cc855b04f207f422c86c307de080c195860d17360ab4164857c87df4e5c306902883fb083c033819f032606640fe82c91c9e123a0fec279294a083c12985b30a963e2403381930332156c1f78b9b03fa0ab4091811b040625542bece5521ca400487d80331002072a1f7c55b07de13d629f857c87df09e429f820f0ab615e431f83ee84f3083c0338193033209e4091811d091f5f6c1f78d7084f3156ca9e85b304f2221c5a042798a7e06642ad81c5023609e416785b30a7e152c69086731f46123c54586c30739123e29f8d210ce61be42d9855b038a240416485b30b2a427a167c5f1084e14942ca89a084f314fc2ad82790cda15e213cc2cf0e12156c0e280850b36166408d820f00ce09e401680b11cf109e6107854b04f2087c52b4279838a156c1678709010a166c033819f09e9083e03385b3041e188410f848f297a09e2247c621041e16cc304821f0406152c7c48e5521fa0e7432683c7091e43da310c5b3041e475a304c20f0b661b0c310827984f23952195c53f1a41083e2ad953d041e21642d9854b1f12156c0e2973709822b9c101864b1a321aac1959001220a178429c86091375083e361855b2bd216cc107944f2e41083e2ad820f0af21504101953d0a96) (ReplayFast.packedGroup 6 0x19fc2b482db0c7e2e64386864d16b617342ee88310f6e4bcc5c188b714e9193640c8a0d1712376c5c1463f9b9e126c97984ed0c7e2314675463f85b61af45079305170914866e792f309360b6c2b4867f00f22b3432686591706148431f46598f4606b4c3781370b9a2d6a326c079159a19fc2b482db09362e549798b81035a14846d8463f80f22b3432d871130de21143d1882b0bba17340028b588c4319fc65e86df0d7a29dc5ae8a0f17324b945cb454b8e2e152a2a6c7050a99097e21a825e871f12941c746158c7220ca10cc2e9043116b638a85ac8343114c0d04609804624522ffc1b1151d122e22a848a882b067c20a418b8962062a2eac0811c81174e1f08c048b8f094c460459fa83e11c22cdcc69121d165e28a8e4c87a70e941e9457f84e2367a2a6d3a51d71148e22888ca8a370b6c55240d58e2e035227ac5bb1eed131e0dd8b76896736f47044491898e24ca245c19f124510560c98de083c702041df942d00be089404083bf282a01e4a16805f082a078c2e3805b1ed209c42c98081146e6004a93441595ce08921dfc3bf285a006c00e84152b121d7421481e300ca01e401281b725e6503c47c8331061a46ca20ad42d00b6017400d806501750efe230931a86e7001490043679ada5ce4573866718fd0d4e1a98fd91f7e10cc7e84353af1a11349144301ade63c1a161ca67140e2d2c1c78b5084ef01ccc68825183120dca120c0810ae616342c08e6484631244a194201812a5b120f9c35d00f20d6a0c6c54718d504469cf8a94802f2c341768a508027094c023804f0096005c00a8013002206341008241046209ec13a82770a9209440f9987723e213c4161912322420d4c35d854d0222089cb878b528587358c2f34277809e012c118818d04ee090410092e104a6011c017801500220b0c101821d31064da418082ff06420ab4b2c8429297a47c42788353074e358c7ef43018462012c00a82410586620c9b482030402013c129804700224614c3b91f109e24c7c1808353a00a448c35d892d21d10c066b18fe6858709042c0427784ee011c0278011263e055a0f9c203212e0c141808903068e0e1c16189310e124f6c14181f284a3063402582310482011c8c295c306cd09060c6804f00ca0d4c0258241031a09ec128938d070a5812128c25129050d4e0c68353009609ec13a8013313e166cbb0896a86cf012c13d804f077d0d4e1288277809e011cbdb4251831a012c13d8275008e013c00980110cfa19fc3358251313e40ec3844251809e063433f804704a24dac25995d684a3063433f8047009e004481d804b04f60634120938d02de05a433f867d0cd609d4023801504a209dcae9848b034a0a0c28d874684ef011c02794768483063402582750402011c0278017002601e4b87827704820d4caf0867f096619acaaa890d2ba6174ca2a81eb05f50d4e0c68201009609d4009804f008e09dc12080170e2e3d1c1a9871700260d9c4b5869b13510d9e464957a86a7013c02583f884ef09ec1a782751d5e627cb72859b18e25eda100c18d040219d40278047197a5eda118c59f031908060c6804f00ca011c027818d197a0804173953b2f6d0806025827b04ea0634023801300f25c3c1a786cb0da2042c18286170c3e09dc66d8415088106360c680470462088c025829b002a004c90c82a326d2079c1a9418d808e08c411682230ab6012c14d8275031a165c7ab85d4831b011c118822d0446156c101825325d606340f382012a76013c172d30f23f1080602382310446012c14d8275031a0a0c120823d03ce4bac116827b002e00442bb8937123e0d7c5bc89a4831b011c118822d0446156c025829b04f609d4027801300220804c4f9295031a3464820418d808e08c411680110446156c1009295297a012c14d827b04a6013c009984d2a7649c40859721031a4102118c0470462244c025829b002a0b94467936885cb011c11889130186156c00884f52fb60a6c129804f252a52f4b9082e50bfe063622b818c85cb012c14d804f008e08c448980c30ab6004427a97db252a52f4b9082750e62094c00894bd008e013c82084b90cf22d540c6c249031908c602782310536011c025801528ee0b9490c8eb505450b961188047009e51dc70682e51dca15fa172c0470462013c70682e504620a6c023804f00960054008903b2f6e3834a3b83670a461824259918505b9182600980112ba60ef428998cd05b9148e77298be86cf1c74128423180960a6c13a8047009e005400882310df21bfc3988581119e148c9b483670bda52f21b3d72125d62a92118c04b053609d4023804f00220d9c2c086090cda08c2304c5810bda41022ffc011009e011cbed9295208108c68208157046215644a7436780960a6c13a822f04f60d9c03c970f069e160468c868d166a2b2c595944d16510d9e14d8581008e013c008867316720d9c25994bd20710d9e023804f002e004c0088e6d165e40e4a5f82488537013c02385ff06ce160430a86790ce65ce425b84b516aa182414d4615809e011c2ff83670c1b26140ab4367802e17fc29e80472f5a088c2ad85b906ce1c74a41890102150d9e00b85ff008e088c2ad89470bc214f4bd6864b0406094c027802f0ce60f9c30685ed096e042c1b3824923e252cc7f3460d8bfe004498f460991ce5cda2ffc04f008e))) (q (ReplayFast.packedGroup 6 0x12dc0e0977d076e51dc1df8f69251a167c9c8872f0afd0fbe00f81c100ca11c419691ce87d7019490081c1096e007a0ebc065004a070c0eb84b1092e11c4aac83eb06ca16d40e0893f2a7d0fae0329483036e01e40b482ff2efa23aca1041d787ce019401281d7092e5564745939121c205141ad41d787ce0fd40328059096e0704bbe83b703ae51dc7b4837f8b3e0bbc8f441d780ca12dc0e0977d076e016410694768383001417e837f1ada0cbc21480790386080c00c81c1045601bc946943d0e5e512418995a5041a0e446c781d70ec6293a0e0c5b50b76006400282fd06fe35b4366802500f21c640e182ff06b63bd474f83e727220fac0f381c087d71b34444802500f2165c113859f07d650b21bfc429000a0bf403c8f3d06fe181400c85bb098e0fd4125c6970d3a16440e182030a0e103c1259003220e29546b141c3893a170424e8019095a070c33b8336838712b424e8005010200641f785b50b7601e4012953f09ca131c66193470a2a1a740e581c3203d13962568025093a00641f788dd0bc631fcb6e8c92895b12740028304893b0bf43c4824105fa3df4bbe871d0102237424e866b1c4e15141db9476893b55649f94489821e0bea207cadb0d3a0d0a1f7d60f066d0fae00e875d0b3d0f0e3de8f10823b1aac08e43ad8a825d121d4c6c90a950e1e34c8697127e272a1a5c10b0e463e2203bc34b00ee01d44f4434b940a0cee0398a60810b0214336953a86735da410e87af1df90a2e1fa889302ed007e00f9231003e55dc0ab401f80ca125c19b801f065a15d4abb86690b6a38649bb89912b71007e032833705ee125c19c833b0516007c2899660803f125c2e193771bbe146400f98931c310cee0e3859328c65c2c442824c867307142b295fb0676164c54d433781021834bdb417382e63f5a196c9770e0e16444b5984c86530ce4207911e857f408c1e0901a855b12b41e183cf22d1051e15f832b0cc219b46ab8025127e19cc4e782ad028e14fc90f85ef25d6520c279835f03220cb2178d40b0695051e15f832b0cda19846ab81bb127e17c42ba80850ce614fc71388af29060fc44828253028e46cc24e910c857f2e3c2e086d5037622c2145c28d05161be468e42bb8fe60b1a0bccb3916522c9c5988b330fea2cba034c1b502f201a498c42b98f86029c93142ad8cea14b214ec69f0d460faa106cf6904190a5e0dd91ee84fb0edc1dc8515066d08de2ac84c0827b01e409e4167958a2b2453a40af875a0fba014c16d02ce01a4014821b043a02bcb7f81e71936276a057c25b29060bfc12d95588053059c0b6804b0bd6096caac8069044e0fcc03c804b07d2096c0b981bb02da520c27982ff0dee1bd40149373015e2c248f29421046e620c745406980d2096caac830480d3096c040829700d20fcc24f4069815e096c0b981bb02ce05b40258b0900d24fd474c94b701be625c1de90db04fa51fc17d871f0d0201e4c3142978b02520c12dc29704b612e405c825b0cfe059c0b6886f07e6124ca3b4297817201b212dc0b900da012c0b6825b208e2f0a12dc17325e6012c9fa84b52b4907de139817304e907a65f0833517a505c625d9082817700b40f48944811b042c3918f8b142e282419e89f080b3023403c867f00b209146b684ed016b001473a408d8cfe01646b68245052e3db412d858104065da4c269577011a13b41ae842505fe054405a803107f6431c7f88c2b27aa0c6c22583a72cb22dac3df81f7100e40e427240b5828609143f6817101763d3c14e86a92da602d443e40bba1c60ab4b2c85d31d0a07747f3408d852e096c33f8059048a16041018d6d31066134abb8385070e0ae43f682bb057e0d8c04680ba857f438c6b6988324a20fa49158df72722167c98f86428577438c37f83e92c220aec928922b1bee55d42cf864285771bfc38190e306c6555c0b5901d03ba26047f342b98cfe16041798059070e0a5c12d8245040635b4c2683fb218e3fc461585c71f86112c8da8fa505720aec9288cbe85770a1c085875d19b10ae633f858105e601641c383853106613404692510636042c38484b1202d0a5e12d867f00b209146b6976930a261342a094e907e65b7c7f88297070a0e1c046831b0bd1096e33f85810936096a14bc4ed06ba109417f957d0d523eda12dc2db16da28241c89305191a2d8a122cd7b0655048601b80431c5502ee725855900990166bb4867f2aee0164b6a8ae70176264414640bb80b22b9c03c867f07ea55dc05d984b2892096c5ab40bb932215fa02cc2bb0cfe613402c951510c2188445f40598a420aec33f805931065da4c26856905b613bc97986bd052e171414396df197e091415c83e9272202ec0e582870dfe5bd40cc98c3065248ac15f859f182228ec63791b118d902ee483806d0176048425c42b990c2517c1d48b97026e2e1214bc0590cfe5da435e92f309da13bc29082bb0b02080cc41984d05b6126c7e38291011a3dfc14b94e9057221841fc84891f920f8a15cc06d00964fd419042978d7a4bcc45f82f113a602941f490e324564e446c7859f052e0ae461f930518dd016633f988300b214849af4059918a01645734521857619fcc2686df197a22fc9e5955685775da433f82bb0a421b6414642bb9b9e19fc16d863f172a0aec5cb856909361af43008db1036229ca31fcdcf2ed2) (q (ReplayFast.packedGroup 6 0x1640e2829111ee5dc416c80a5017a08bc14a83910cb6211c41f88490ff61d0c3cf87b7023654b41878c191456307c55086c71839046eb25811b260a287450c964513c5046e0ba8a17019a01cc5434017802e19cc1c840178ce6620c00b84b12999005e00b867300f20caa00bc1d9093618042b4801702ea046c6d882ed156e29fc45a8ab2823728b45d88c3325ca2a9a00bc01703860764339849b0a7e18042b4817509da336c346811b0302108c4f287110b960dbc97282a109b9046e32d8db1108a07c4415811a838754f42ad86733106070ca3f824503324c9c9af41c3a0be19ccc4181470a7e0c8c9e5935e802f0764a9e855b0ce66134012849b0a7e18042b481c302ea005c08d88291082196c16d841128e1005e0f887131b62005c176862f1581005e32a88490f6e0e0c00b838083e331045d987e11555070e0ec953d0aae14fc339968f093618042b481f1043a1b8c375868d0caa1c2442287191056070c579421d8556087438885cb023612fc41886310c5e1edc6038c0927162baa10ecc1318161c4c0d684bf1b62173c1708baa835b06cc0d689fa83e319cc0ec81f11af6534c9fe41f18ce60caa0ecc673000a0caa08dc5cb023507160d386730a7e5eb412281d900b1063e2e592cf2695005e00b8333184e0bb4551411b8e221772083c147066d03262ad8579006300c429e8051043a0aa41aa83050cfe0322072c96f0eca039477e403180a20874018853d0b021c5cb0795551a3a0a3a018c2a904d2014410e93650a8214f4a2382530b02583c04080310236042c009810708321e9a08dc21d0b02192cb07833908e201dc26a40518236080c028854104a647e208dc54100a2160404085ed26925c82028c32d0a8214f414b827506e601440f398a080a316041b9853d052e09d4154832d0a820714a2387170102063c31e8285050608fc0f886850236042c028890b24b213bc727411b8e2e18f4384869b0d0a0d541c9811b11e2004c1d543938ace123caa6437385520d5416e857705520d5498742978a7a0dcc1c981e70192079c2bb85410a7a143428594470ad20a5c59f929505aa12e408d89692d2e167a1c9c32d05520d541b980a5065e150429e850d0b021c5c0c7863d03e21a1425b8965016e02c4464841f07b630345a64373855209a41aa853d2aaa52342bb930e865b0d3c154c53d0dbd0a5e1cd97fd05524ae49f4809b04e60cbc606846f17462fd42e68ae114a62f6a0c7c50d0ab61c5c2bb939724d262bc00e82a90d3a0d3c49740c991a207142ad818f01920874af6815681930a5c46881c50ab6063cbfe8719065a16041c981ed06e603240ab439b869e1b7a1c9d503261e485a064d3492aea032476b437391a2191c9a48156865b15dc34282fd8c7a49a214bc55b0af20714204418f8a82063a145d2b703a509f61a793ca821f00145fb827d26d62f9c5fa8a8b021e2d9c2d381af0e1a06e406085db105e1d0c069947300ed043e13e81b911fe4b240878a0484fb2fd4545800504fa2fdc3868723035e5a34597894917cd09f6975810b05f201dc77d425b9ea61a149c7846d167d075e0858c291f11070e37186ed0bb907067b4964081db4e449b9835a8133114c046c48304f901961e78f0a803f0bf40e18065028e009470d808d0e3201e436a80050b6a0fd400f861b0c2e2c4447282ff0c8a60dc04e857f0eba102a00fc3f5011a00642da807900ca150c0128a5f013214943138509003d026636a85f1042e1874570408d8f1201961f883f500ca070404683732ab20014bbe8ae703ae0264c3b81b902ee03b460641d7800a070c17982f90216411c315952104b626341dd942d04ae0e6c75f40998382070c04682f905e62a2c5fa8a1b178224ac1c8408d83ae026404681c100ca297c14b8c0d1dfa0a2c02c8fdd1d7e374c228844f31723afc7498dd2852f0b6c0e081ee851709f4241801f05fd09b6197840f0db5092e05393ce83df2fd45ed8a1b00422f9a0ebc09900f21c6404681c10216438c1fa8065038608842dd802503ae56b4259975f1296158427a824a83af410c3ab409980ca5df404682ff01320cb4a4188dd06ca0d0c1db826c8133023417f871d00ca19ac57384b509364804bbe81c1076e075c1ae8365028606dc1fa828b10d254841068d33017a026412b876916da2e1c5ba98551719075e032808d05fe07042d081d70686042c1fa861d030627da0ebc0652efa12d41db8ae7038206dc1fa828b281e28e4639408d838201940e185a105ee075c09183bf07de07bcbbe8ae707d6023414b9521285a0eec0154297836e0a2a046c10b011a3e2c614955f2666059455892db18a107be1f783bf0936075c09181c305ee070403282db0b421c6403c85bb052e330c36d810b011a07bca3f840f1f163714614955f181a0e4c0b28e3318a10fbe1df81d70246191c0e181c100ca00941f7871900f216ec2da86cd09ea0d6c1f384ef27221a4c24b81e716f5125e32381c305ee0c842cb8dc51e4a2e721f7c1c305ee01946b681d7024607041ae8365036e516c1fa84eb1b165484a16968301950fae1a18331036e503ca2d825b13a50efe0eb81c1250640dc95c8e8107ce4e420ebc1d703860bdc0e084b9044208dc0ab41d783860bdc0e084b903ae12cc24f41d785ee12e46de9230838301941fa83e707d6075c1f780590962) (ReplayFast.packedGroup 6 0x4a34492802f016602a4a5a9051007a020410180b902362a5c0a28edd1ede4134824901902b633e465c4145a96a2a5c00b905107a61eec3f394b5152e3da466f80810782051410d8625052212c417392d715d20afa0a2d2eb06bd046e0408203296a005c04290510152023c129827b1ed209d466f8477097602e4059803d0ed61ddc3e0811b2b560f4a08dd5ab0eee20243b787e7023632e47cf8f1d3012459208dd1e31f72602479f40b986a6517405c904f1f7e3d0c8b3815b2ad502e61e98d631e3e1eea049c08f0152021401e8093135e09d2049d33116ad023e1f484ef196229ac00b8bad197a014c6d680450152021427694b5007a02041018f69017212eca4484cb028a1bf437f86a3012648cc03e8253097254745e4842907320f8408d82c101b6053c6b189612232023c85f414f9ffe404c8049293200902e600b8bad197a0b6c2778cb114d6016c02f805d008a02cc05494b5010a414424d803d01023da4946860100de02e4a2d8093029e189413481c5063a0c5425882ff2ae65a6c0ba862d072236d45cf91830595053e1298203042e046c278858f0582057406d966309cd02e600b8bad197a52d404082031ed24a340a780b902d65744a648dcf042e13c45b68dc1096209fc2b684a2816702a42778f69251a01e4059878f19620fa4a40906714d502ce0598081043602a404294b5007a3da4946817b07f212e42768005042610c432394d2842752241fe832082f7001430f80810c2e02cc65e821b010a13b4a5a803d251a0bfc2d580970d9605ec1fc8b4504ea3fc447b8b5682f701e42898645149660dc20b40b3810a005ca5a803d0102080c9758bad016610a40bd930f033905ee5d680790102080cb27819d02ea01bcadb8a291392173405f8959072102ce00b8bad010213ec97580a9010a52d401e82030166085c16340b3816606720afcb6f08a102a67b484552eaa02142768017007a0204054822502be1a6c36e8097000a0c820afc017010202a4109822481533da422a975509de122c05484851cf602142768017296a00f4beb92eb0c4a020434d86dd012e5bb47c34085807a150c5138017003e2eb4975857b03c613b4a5a803d01020f9c035808502be0cac472943882bf16dc0af82712b6635da0afc2530852007c1018a4d2c9e4c3c7c491fd1aaa493c8ca8d6302b6210c8bc408583c6005c00f8bad09722e74a67801f1b0a01e436a80478d2a057a01ecf6901021c74b46829d008e0114024803d096e198c25a80a9093a02142a183e702f6389c30988e482f7005c2a186770b822354b27821702fe4b32042c081007a12d47b480a90cc612dc14e928d00920114023968d0e3a0fe44d6859908620bbca448049008a011c1018025042e16ac08d965130f215f49c6403d853a0124022801101025a34012803d0aea051c2bb866129064c7c0bd808512a6253c47a86a504ea0d8457b8f7882f70204a4181472d1a00941b9817b2ec24e3416743738b2a0fe201ec3f70776564430d829d00920114040968d251a0094200801f0cca357401e8e732a5e0dcc8fd44018af618ec9a4923087ef0a74024975f24610eee14e804900220fdc0c992310e3a3da404084b31ad60eec93d988e87ef0a740248011310a48c41ddd86307750b3e01e83651ef10a76040807b00be12741fb805d00c238dcb46871d1ed24a3401284f326c2064424b80f10aea15dc3308401053a133c218889d2d9a11a4194817f213d0a762f88427059e0a74384449787ee01ec02f8081092e127600b86770449125e030923088a30fe4218c59907c50fde03d808107e252d41f983e5001e0acc030820307ee0384218901122b2454c0d1913a8863080c35c83c5225a506c1e281a3226110665568c35071e310a208d40b26920892077c0430d76112c077440b8d76148a17ec2fd14790ab6156916722c60f2473540a18142222a0bfc17f17b506fe6b19032837737fc2a181bb037e170a1f7c08b01b61ca463d43eb84062052077c0ef10a1063622f818c841719dc10543db8e9e5b241e798b8877f056c22785f51375057e0be815f1e122b321d5cf69084d0e6e00f806b046e08a21c9ca211da22db215fc569079e0afcad68e2c86e7007c9c6855d2aa508e629c823886df3d2c7c540e9803e03a219cc35f0a2e3e2a08fc2dd0e06047c2af851a865b14f42ba86671e4d0cae30b920086475c5c2ec430f86120164b9f409b81364da2170cff922b10aae55d90fc846b36a411a42a9a7324b9a150c22d04810a5e9c68364852b14d40e9425b8aae155463f977c81af035c10442458d76213211fc01f25d5087600994b683e3007c11641d9a1fa3e2421884492335071e38b825a838b0d1caf841c395ba291416f8ad8820f005c08341a794fa2ab455488b5155505662ba86610cda03c400b81c70c22277208dcf6b1ac63e32078c67501e214fc2bc82e720ae5f5400f80170e3255649e584f305fe064ca3f80192ded03c633a8244802f03c429f867309da336c00b905f2d1e620cc26953d26be1a7428340f1823614fc33984ed19b6417c00b953d0ab65a3cc418159034e2c9448488f70336067c11e935f1e82538476080f1016e21f2059c0b31f11046e29f867309da336c346905f0e92005c0ec953d0ab6155cb47988302b2126c3008569173a070c25c8463280a0b6cabb82451f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c3ee8391080617b4916416582ca27c450b8281143105962ec882f0e86059456e8bd916c606ac125416583660c8a0a3cbf514362f9cbcb8bda824b041c03384ed09de007c2d085c1258e04945fa8a1b17ce2f6c0b2839f2852134a092c3f1020e438c10e8248820f0fc41f3806709da13bc1fa801f085212c425b80ff010236f4101811b04a616fc2dc92c7020e05840b582e48237019c04082031ed212dc25883e707ea007c08d811308fe3c2410681f48237007c1c68005041a48041bf4113872256dc514948f0b960304bd2895b1519041e0408391003e4b1c089930f2c9e041a089c25311660204101801f23b6044c6aa82530102080c00f81dd1e5245e461e884302b6076a089c1bf230103fe03384ed096e13bc00f92c701fe07c42c690a3057503fe03384b701d1039603384b709620fd400f80e52efa0edc14c92eb003e428c987822903ce041a072c079045615bc23f839b04ad0226a9095910eb9019e07f801f01ca02242f694850c725cdc178853d0c6e343c9c78113047e019c0ce948307e2563c1a18f788113044c11f80ff0a7a039403380e909825a3cc268d6d02c2003cbbe831d00f21c646618ead2d46064c136931302be130c044411381fe039400f8253022603a42c0800f04060e448fc931323521944158411381ca007ca4286370c72046a083c391003e272451495b70f164b9454340ff81ca0afa073c6870541039611f80e501ce01e407f875d285a0b3a07fc0e50daa039c1f886c90d9e01e42a1801f0b6a08540f5839101fe43f425783f51e1229a207fc067003e07ac1c880ff264e2b6c09291110ca615cc81e91ab07d6471207fc1991835039e2e080e58a860394311988307e218942c182e7076e00bc24f40e581ca0fc408340e58a86007c98691f30e3a520c30a8c3b1a1e2eec08d952f01ca475c1a183f1005e0a8c42e40e5851e0654ace406781ca019c1538515003e17dcb66948509820afa033c0e5257a007c00a80e301ce044c7b4955906da08b47788067028e143ca5380fe8227039c00e80e503fe144cbed81f9257a0954071801f1ed20bac9e382dd0ac6007c0ec81130689076634381d908d60aaa07fc7f302fd039e1f880e501ce3da400e92bd046e03fc24f423781ce3da400e80e5257a007c14f9217046e623ca5e429f81ca0a7caac82dc853f007c7b48222829f0d6c1b2829f0d3a16ec2da814f0da660dc04942bf803e2c0a15dc5731cf9039600f80e527f20afcc4285b5029e0aec0c9834505ad0afe00f80e527f25c5415dd559003e03949fc83f107ce308440984670eca0aaa072c01f01ca18f4a428147057d0396aac80e4856b2aec08582bb21f9039611b82b50b02051cc41801f07e20f9c072881308ce0aae16382aa863b62144bb4315a5c240148928e590c1e52c442942cf803e0bac0a393428597094c00f801303c64fd4778858108522b4a151c01f044a0a8ca8142bf87e20cda151c01f044a154c9a4427f803e16ec13f81a6853b12dc087428b81020a6212ac2a3054a007467241db84aa3e220e3c25303b5009601281c684ff00941d44271804a0e1a130c02508d9049e0128126815b00940564235804a08d212cc0251675086e01283d8842b00947b34213804a26da0fdc0250b5107ae012899c838b009473841a7804a4d420cec02524150606012840882f70094736416b804a51c20afc025124d053e0128ef4828b00944d1411b804a251a05dc025127d02e601288f88153009447840a1804a23b2016c0250059024e012852480f70d0c20786dc80c30964145889e80bb08548014049a1ea40141088e58808f40541088e68808b005c13040278e3a160cace81951212009c2bb97ca805f011403d805d0102021410d802f2ab200f40128049008e151c00c88fa8093011403d806101020214110802f07e648c2022c085008a012402340858126003c0424093805e0acc2bd806b2461021601795590126021401e928d0102051ca9d984d07f20f8caca82e6810b00bc01e928d01021804012806f008a2eb46d680850ad2087c29f984d13a2261c21189e503024be40d392e50831024e0178081040643f404990ff21ea10fc0508dad16e5028687a900107be06746b188751e11024e9fb81fa810b3da49468081004a01145d696e10175011e017808104424724040801f005e556401e8047010a028427986f70126067c6c585ab003e0bfc1d196ec8127020411080930c4a103417f82e708d2143423a96ed2f8248c2050c01f0102088410d9559032606dc04982ff07463c049184093803e16aa042c01f010200f401780472ab24a3438c84f30322065404281df02bd0216040821b052201e400f928d012e0fe405082750b3a3aba023c01f2ab21c0c37c85ab09e64d840c982ff2dda025c1d1402fa96a021404783f90166011c017808f010a32f42d594b526065d7c0548017251a55eca4482ef06c6046c15b4047805e023c05980a9010a005ca5a8081251a15ec97584fb0b560fe4049957b050a522417791be805f023c04294b507f213b404280171876023c05980a9296a00f49468081012600bcad5804704360a3471c8476808f2764a1684ed040615ec975964f03d602e425886490e1210c435382ef06ba011a05cd311033900be0478085002e024c4ec942d04ea11dc17784bb04f63da466f823d04a6) (q (ReplayFast.packedGroup 6 0x2147b185a30b4a1c34060856b102203442f0860327323d940938f5a8313060c0bf81888333060c0bf80190313557c0858fbc83072f645f085cb142e03040c48be5150e03d40c14189942e05fc56e81ab17c22f64060818909b22f7c0c58bdd26f21f7c3a98a8700e6045c20e84a502b604c20c4ca1717b206245ee838f150d06265ec8be1142e05fc56e81ab0e1a252459584b103320e445438be10ada285c03984af12564b949138eb1177a06245cf4199942e05fc56e81ab17c22f64ace8a87032601cc71b83b126cd0626abb8c4682ff05fc5ee8607150e2f845ec85cb142e03040c1c95b072105fe5438bd9071e285a0becbe517aa04ca0bbc56d0e2212bc0bb883110925f1a0bbc7450eb208c20b5cb7d150d059638e81191ce9057e08c80791356004c23840f580f205ac0b2801f01ea046438b896902ee2294aaa8193167e1b5c73a86810d2e1a6405d82fb02be00642614177803201e408581191dfa2a2a0b5c165003e03d403c81190e2e12d425b896902160064aaa8ef3181a2a2a0b2c01900f2059407a811930ee2a2a0b2c4b7023200920afc133069e1c5c0af80312be903d607a87170232019c464807902660cbc0128b3f2aaa5f2400c86810d3a1a5c34c80bb05f605940858efd028d059627989210986319481b40f580f227d425a80f502ca2bf41c78af882cb01e4099832f02ca2b9438a93af15bd05969c48ae481eb12dc25a849b00f227d4099832f01ea05920b4cbf50e2a5e5c9c38b8681eb05a407a814682d301cc0b4873f0e821d4c3d9971b27124ad20b4c07316fa4b9c0c4971b0ea61ec49c48bea82cb05940608bd882cb12dc25a849b00f2053e5ee955f022e046a0a2c0190a9104ce0998119003e1b7a099c13302321c5c13886da8267006409992f3096e046404080790dbe61dc00f813da78a01dc72a41338232019c36f41198232005c09941198232556408c867725d50466042803d026619dc1168913027a184c30c861b00f21c5c0a286dd10e6025c08c84ff023e3e220a2c03d026619dc1168913027a186c03c86cb0d3a477427f8f8a826704f40998019065104f603c861b021504ce30d810f00f22b845ed8133067a0ccc5b39481179d04ce30d810f028d049e2a3845f0c5101160788044823b10a408e4069869201a2028c53f00a1001e0938006820f1bd408340e982d203a2018c53f0061049e4bf83ac824b01ac169411b835e16c2043c531010d044e2c085d481f300e407c41078dfe123a07fc56d0f5503a6129830c81cb08441ab400184ba0002071cf05048a3c5204fc535252e0b349ca409d93de01d45334093aabe3efa048ca290695021604980850122150c36a81068123019c2778093065e021400f85a107e202442b4853d013a2b9c6b6836704b61b3403c80050b6a567419682611236053c08585c5181a2fd44fb817f14a606f204ec0910a7a0fc41f3806709da13bc049832f010a08fc2dc809f2bba02746068146813f021403381e3002603a4ace93f4813b024c0428067003e4af495c85fd026658bc20a8e970469024600f806709da02442df85b9028a08fc04983f107ce0cbc042809d2bba438c0a3409d8b7e0fc41658066812308fc00f80910a2a4804093807901260cbc2d081648123024c197801f0b42024403c85bb0b6a069c0b24091812602141f883e707ea019c276801f06ba0d949c880911b8a038c315820d0146027c07284b881270214033801f01fe024c1fa9201024a0e3427794d900ce2b9c1f8818302360392049c0ff010a04f42f98543003e0e341fa80670b6a024c04e84b7096211fc0898f08813b386c033854300f20fd438c81fb306e027493a857e827b01e438c8067003e0e3466186050db609b41f88dc5163e1a741f393e92bba0dbc0a341259c36150c033969510e65c5207fc3f5010a019c07f817d047e0f9c1f885bf0b82041caee81250efe3032092c39f028d041e03393cd096e5c5207fc085003e03fc14d93f481ff16fc11f808500ce219423184b704a6019c00f81e31de22bec85191f88123019c277807924020242042c01f07ea0fc4083823f024a04f4042884b1e122db45048b6500422d8a042c3f1020e08fc092813d003e1704312808501fd04f6033801709da13bc1fa801f0cc618ecace813d0b82618c1db8177051504f62a1801f1bfe389c784813c824b019c083801707e213b4277801f024a18ecace816b0b82618c1db8c9302ef00bc116416b80ce198c6ab80170a86007c70d8e27037621cc13f90df093a047a092c01f1ff6044a083c06709da13bc00f8107024a05ac2df85b9258e05140bb8ffb097105de00f806709da13bc963810707e205dc0468ca703dd05de1f8810702d6094c00f806709de13b4963812511660fd414c8d55249e28e4a228f89265e1ddc99a814682d7007c9758125020e0fc41f3806709de007c0b5977d2402060c0bb85d70c76272cb238eab0332072c0bf4199803e427a0bbc3f100ce126c00f839109724a54987817716da28249828b6282ef0fd400f8f0910ae164c7e1817711d630f4a3b41838686051c085818282d7019c276801f0b4216d42dd8079028a09b40b2c39102d615b40b2416b96da2b945f08a2117d61c4c4ba412580ce13b400f85a10ad20494573800500f209b40b28be1072628845f581ad018203449d3873d0dce) (ReplayFast.packedGroup 6 0x3c54127873507da162484183dd047606ac09d81630eb61f7493b403b87e600d600385310076396401a911f0d7600fc88c806129fe42fc13190c72a96441a01fc3d7000e00ec88f86bb1cb200d401985310c02018485f83e91e16431c94b9395013e1dbc3b984fd0a060924392881d1fe616bc325871108ee131425c808d09de11cc24391170792069402b83b5017a063a01dc121000e14c401d803f074e33341fc87bf04a609947e98861104a4c5c18980e2807f180422582491aea1df4835403b800e14c4300803b0896092401f8c9f0d7a04840e98773103a565c1f49138807f020c003403b824200cc0038bf5007600fc666808384c62714aa5910e807f090c28f86bb199a1efc2f08253100e4ce40a684bb02a2138a01dc121000e00ec28f80ef199a179486282632a96442a01dc0072286398c66680370b4e22a487f40338852118422b80330076048401f823300d900fe0038531074e33343df82651856209485a8f108077001c29886011cb2447c88d80350d76179418a860f21ea20ec3bc8295006e431a019c45708c210a400385310102080c0ee911f22361aec2f295330c1e00ec41d8f0b0ef201b412981cc800f00cc0038e67202600fc040820300be10a423081dd2245017e0038e67147200ca01fc0071cce453c01f912300be609c898405fa29e001c733803f2246003c1e29158807f001c7338033007e457402f842d2972451a02fc083220600fc8ae9013000e399c02f853f011608140b09098811707748094083807e4574078805e807f001c733803f220655dc02fc3cb22b100fe01f9099088a19c4809403f800e399c1e58081043e456201bc0290096094c3f680831b9d001e01b912307e63c64019803722464fdc8ae804f2026001c8a794e908c245641e4913107ca06848aa913d228e00fc9fa90f0807f10d4a8880dd115a1dba003c033006e448c1e883c722b244c44ef83ad08b6001a01bc06f074a0f341e7941d229e456400b877d22ba451c21c9013006e005c8ae8537074e1f0c3bc885301ae440a019c03f1cce017c01991230116456407891ad20260f348a780d783fa583a045c033007e4082019c03f2026022c8ac8e6708f203948ae803f2026022c1708f9b1cce00cc8ac880f0eee1d2c06b805f031a235c8788f1901ee056c8aa40e5807e404c04582e11f36399c0199159101e1dd441287770e961dbc3f380d7079244c41e8914f01ca00fc7338f9b011645641e8914f06e20ddc04c914681cb3e6c01f8e67006610a422980fd01b6451a06bcf9b007e399c095914f22aa0fcc78c815b2026022c170837100be3dd48a3845301ae113c105915c81af00fc170901306e2017c7338f9b2ad601dc878897b044d022e02f8f9b007e399c01980f122ba022c095914f2c1e080c4dd87770e7201641f983e504a63c648aa89bd2279022e8aa8f9b00be03c48ae844f0a8200fc73386332132081c4dd87770e9603ec0ad83f31e31017e01f8e671f36440c094805f229e0f341e883c72246456489883e507e640942ac83ad227a3c648aa82030116404c11183bf139a57ec8ae894f1fe1017e02f8f9b007e399c8818129202608440c4915906e20f2489883f31e32455407283bf02b6451c8ae80d71d51062601f8e672206404c108805f1f3604a400b854122ba5eb43258239228e114cbdd8f19077e455202fd103007e399c891902122b2005c8d69013008308440ee403f9f36020401f914f0082456402f98270d6d017e7cd8081007e453c02091590796448a020c203001e404c0cc9122807f00fc0078040807f02041018f9b22b2404c01f805f0f861de4407405f8312404c1b88f690102080c7cd9827255252d41f9913100be45748aa8f19213226ec227825f02b61dbc8a3956b0ef6380487892390a1a22020ccc44703b901060c487c30ef23e6c89190130082005c8ae89c3137501068098f9b008245644e1880e8313448c7cd928b22ba005c8ac843b106d060e078801723ad006e00d971082ff046476d416b89924a0a02ece5700ba44420a7d2530b6504c603581568203153c080400d87de10dc28085050019049e0408e54823701acb5f829281a31aec227809e819b012ca5b4093895660f2047c08f17ca285c5f08bd90b96030404987d9105e1d0c0b5409397c2023c5f2870d142e05fc56e81ab17b2030404983d10551024e5f0856d07222f6450b817f15ba06ac0478be50e1a2524595818301822a1caaf814f0236230c500408f942e023c07a839117b22f84388856d014a0214060801907f20f5c0c7408f83062f6c50b809301ea0e442548be10ada023c0bf8bd9010a2a1caaf810b00e610744958fd91faa38845ee8bbd111a55dcae090708127060c5ed8a1702fe2b740d58be117b203045f2870d12922cac543955f021601cc255841d023a03345ee873f11861d4c5de81150261023e04983a503062f6c0bf8add010a285c5f084d709b611345ef8be512d2077c07a8d7b072215b4047810b1d9d023e1f4937b19d206440cd988509423ce40478dd28127060c5ed817f15ba02145f08a1701a2135c26d8bdf17ca25a40ef801901ea35ec1c8856d1e860fa49bd88ef012503460c18bdb142e05fc56e81ab17b202145f085cb018224d449c819917ca1c34a09894903120fcc7b18ee70b4a07343b780d11ec2277caaf8ecc81a3))) (q (ReplayFast.packedGroup 6 0x2edc607817705b613e4623836b071e3112054c1b1257d027e03c803d0b5a017404f92db147d027e0d882ed070602262578e3280bb00f404c8079158e2abc4f78ab90222008201ec03d00f22a5403c8073144900f602e8203013e00f405e84ab1cc212d47318085000e022472c80a9089a10cc3d440bdab2201e45fb40a99cd239642258e62811305441f98e2b1c0e093c1f28e5c807b0174ac8809900f23da404482f70442562401e83af29560fcc28688dd29060bbc1d5849b06f900f67b4958917ee00f48714089ab2201e40cb803d011217b451d8c67071e314a04fd59100f22afc04f803d01520224a528050811300f48718089285902a603c8ac713de02640548aae813f01e44f78099155e2b1c04f80a985b602a204fc05d013e15a4116409f80f22b1c4f78099155e4d8c55c405d80f22a5403c80990102027c05e80771caa01740a882e902f902f6040959100f22d3c5338a07095601cc73084b50585027eac8809900f20b6c04f8b35169e299c5a38a070e2a12ac03982512705027e16d809900f2027c5638aaf13de02a60108ab8813f01e403b9591013e020451f8a3b0ae212ac1ba8510813f01e403b94830c0e583c288857118ea0e3c630405d813201748eb84b509360204ac88079058601dc73189130186005c2fc81d51cd239642258bf5187e086455f407780ea0c9202ec081013206dc03c80772906181c24d805905860c24035947700f20fcc02e9319066101de04c81f30286020438e9591036e01e4a4186070066126c02c8e8905860c242a68e29003e51dc03b85850ae22db204cc07925d6463c04c809f05ea12243038a67140e2d441c78b4a813f090404cc07925d60be45128391011b4bac16d8bff02ee2a52019cdc10119002600f8007005201e40198a39202a38ac00486bb201d022e614811d17fd01f67098e631c56034470340298052042c0148cbd01e21194a0a97b6805300a40458099020a040c22e8465005232f400f959126c2556417f86f9060a4a0c04f827b069a01f40fb9513292d027eac88a711135026603c8cbd011b520c312408b997a007c430808b00f205bc046947d0c49023600f8cbd28ca03c4a4e846507a9022e00f808b282a3aca045c01f01e2527404586f70e06199475e808c81170264037801f10c23fc412980f101160e1408583652a5e0c1422095b3044d026600f80f1293a037c71e808d879e431a045c01f04a63fc44308f7f0d26110493c83648107089c1204077a02201dc8a68083009e0fcc78b915b00a2007c00390ab252e1dd4412842f228a116c9fa915309ee43ba041c077229a0fcc028801f000e51a48088f1722b63e648d08d4d08921ddc07c915280ef020c8084051856601dc07380510107022c8ad85a107e63c5c01a915301a23e62028c07701ce0fcc02883f1000e00d4041864f0602076c06890fe810701dc073805107e6168401a80831e0e3c541358ec4810701dc297891301ce0fcc4d885a1006a07443b9881d00a2023487f90b10132020a046c2650d76296c281896680a301dc48983f31e36455c1f883e500a2001a03bd01100ee1a1c8068241078a0894035900681170fc40034077a022400480a864f0a560fcc76a900f00ee402c22983f1000e1aec1f2900901163dac7fe8039089e30043058fff106a3a043e281708117068461e838880ef404480783f31daa400480a864f0a5610d404584fb08c230f403b8e2a811740547b58941269e25ca041d1571cc63e5c2a8914280cb39a435d8e6280c301e438c8005010a39d202bd741079a407202ad015001e21ec1f983e52136018478d4051834644fa01fc355007e0464182403f803e014401f8031028900fe028801f028a0154028802b06aa02dc058834f04a6150401f830480ab00aca78405186b200ac085834f00aa014400f81e10e2e2324325802b04a65f240c0855b02fe12d400c98ab042e238202ac02b06b202dc0f0925f06aa02c41a78253021600fe325801f00be1aac7b683e101020bec31e80a905b24ae4606803f140a0cec29d403fa13642541d3803f0f7e140c6f94051857a0952015c02b06aa09bc1348051096e00640af40518102094c182805515f63b7c02880c280ab428c04083051caa1aac00390bb2002162c123404b8b1600fa015c5c100950006b1e802b1ba60f6c1d08bfd055a0574000404b8dbe187c214813304a64bcc040830521462bec00c9210807f14cc94f88508077036c7ac4033803e00fc019803b006900ce00f803f006628e201fccbd007e328cabb913322b62f5c1e09124807f007c65e8035009600a401b925d17e609241584035806a00fc01a800700ae015403298651cd2020c10182112c1e4412041c06523e21d543be824880cb53a449e83e500c344fc0d1915680ab32f49fb8017122600d402a8e590a7651dc5da8e5f0866398a02ac007002e244c02a8e7f079e51dc5da91450866454a02ac007192e1dbc00b912121ea1dec1e4911700d63ad4847878100aa079415790e880af3c6c00b8060806b001c1328057006a0fec030d2050cf500d6003805728d23acc1328c2b00c2544401a877512ae2094788843501c50186432806480af005ca74803507f500fe00389b1006a53a402780f307ca00fc35d94ff1e1e027c21a9243226900fe29889b103a61dcc40e876f0f8a398c58791532272) (q (ReplayFast.packedGroup 6 0x94c3f68039006a052402780591f2a403473089b52296447403b8814809f094c0068149000e003c01c803530ca026c6ba86bb28ee5edc129806b061e089c2778b4f2b3a090201cc00d07e6013c01c849b001a094c3f6800f000e026c890957725be029a027c00d04a6013c1018149079a5242027c007001a094c3f683a507c221443df88250102435404083a5001e001c90183cd0b02192c032860a807300341f983cb04a60f440a48e58801f00341298149001e00d4129800d0fda001c04d803901e2060c29f839d260e02f40ac8057195900e600797b7006b0fcc006400f801a094c0a48035001e005c11386770136189400688d728ee12c49a44035801e19dc00688d7002e0204ae38082801f003c00688d7002e00d4185400f802e0b6c0078035801a094c0a4822c801f005c16d8edf000e026c59a85a71671003604d803900ba014c00680171dbe1894214800e801b0fec02989b910c200348638007009e3e94451803527aa218400681c680a70344430800d00ba001c04d80550852189402940559386001c129809b10c23fc402a8287032a067c0a08087006a0b6c00690c725e221443e1877900b600bc1fd408781561c846f6405b80aa016c430800d218e4bc47f8822f000e542c76a8d17010e50b47d2405590c200348638ff1045e001c02a8081040603641fd809d05b6031402780351f4a485476a8d17010d027606b805501022184006805d1fe200e4003809b04a626e406d84b125d64a347b48411013a61347e1824d09de02e444a829681b7026c05e8bf50b4e31bc17692eb187d035e06c80d707f5036602a805d013656ac04d805d0102080c312800f90c2026c02e803910ce3e9400690c725e2001c2998ff104a61154615885103ba1eec76a8ffd20161f143f388bd01b634a401a8d07001d015602e80550852026c06b862507f5035e430800d218e112c615405580aa3e94027c861001a013a02aceb3000e0154094946701a33acc430800d218e00e412983cf00b25272062cff110c2026c12993d51bda0d8c72181b5063d0156430800d218e001c02a803527aa071a02ac09b00aa4bc429980d9018a3b5403a94c2818b0ae498540c384a62184a068dce809f013c00340b5a20a001c2998e15074e1efc41297a70c15029e23880bc80bb00e402e8677014e0e2c0068017000e51a486380b5079e3aca05acff10072017433b80a7071619bc9958119002e094c040857b06c60c4c18d98b110e60a140a940a780ba046401c80170cee094c4308ff1137238a46f68873014e08b4112928d2e65029e28d8285023d027615b82651fd5017604d805d001a218202ec00700ba00e4029829c80bb0fec430800704a60d9401e86bb1855013e1fc85a1009e51942d0832f0136094c053809d00b2005c1fd90c7135a112c35d845725d6017204ec0b50b4226b422b8a39013a3aca05ac5a1218d014e2d090c700a6112c053c5a1185502762d083cf2939014e2d083fa80a304a443b404f893600e60428861001a001c04d90c728ca00e44dc804f1daa01440298fa5025a0724053805593de169c4f54053801a083452e4051801a431c21f8c2a809f00e4a32800d218e001c132804f087e3c52027c25323ae080c0ee90c6807300348639465009e55dc01c404f801a297201cc3cb29390036003809b04a6014400680f100aa016461586bb007a55641b240359ffe0994782400d800e0144a4e80391856026c2c383fb0d7600341f2800f00a6118402793f5006a255c0858fff2016054421a956280a7001c02883e5293a00e4615809b0b0e0fec35d800d1d663e94227805308a602d2029c0511f4a0034759949d0136001c01c83c9185601dc02984b9210a19dc13c913280a713bc276803d1f4a3acca4e83c91fe2094c23984b516a61894113836307f656cc031806b060e4f54227849121d61e548944039801a5372007c4bd1e1d0036c13825300a2003ca4e97d702023fc400380e1041a4aa494682651f4a014c02d90072b1a0e5c18393d51ffe0f948048c2b0072001c132800f293a14a42c4800d11b6402c6c183fa80a3065c04e80510a82001c04d825313723accbd685f928ca04bc43b409d800e026c12993f70a8e3fc44dc8eb318563e94094809d2f5a060c00b815928ca110c05e409d813608b476f8b350b4e027205ecabf0b4e2fd205ac15504ca0f0a04dc08500f2094c04d849b016a55640b284af0721026e04d80b580f2291454889e3016a0014047833d30da2a2204dc08500f2026c05e84b709620e441298005013e05d40478601273e129c6d8856d17f1026e00c8085016a030c03c810b30ee085c08c839101361c8c00292db011d026e03c825301363b147c5922b07d21b2c00280ed2ea9030e03c8ae1000a023c19e8b4c817b02d4042807904a63c4c9159697017a11c41008cac817b094c656813f040239841ce92df079e03c48a640b580f202d41298085000e099c05e89f1000a059404792db072102f605a8253072606a4053800502ca023c514839101124e2205ac9e3014e291204fc7190169026e19784e08133026c13a405d94762fd461f979718a500f603c8099007a017404f8a4118f2312c05e802118c502f616d82df0482305c6318a4100e606bc1c792e718ee1cf462395f325a603145dc409f80ba00f404c8079013e312451892e51256) (ReplayFast.packedGroup 6 0x45ac0ef94812eea0064007847707f25474148802f0261003e00288990003021400780050266002c38c80790dbe1b748b58b6f27965b3c82b8ec70d2e084c2a38011197e046c146828f03ce065406382a509e63b04a1e814d0001004600287190dba4f2c61186df0d2e2dbc005813320ae084c2a3800f040601e4355800d25e601ec80190bd220e017c02180ea801f00140998038800b00142e0832f001a001400f92eb001e0fc436a807930ed003e03c8acd00162dfc5378a0b00e605a2002c011001e0014beb806b0032055a007c01900220014beb97692b8d0016008871900f2003c08c97c9167e555434c8697000a109400d84f302fe064c0ca80bb05220bec01f809905b1006e00781190e3201e400889692f921a7427784b50cfe006400e83b90036124a00ec54904b1003e008800b0e32001418282ff001e13bc25c8321012e1b5caaa869d0b92559c20d810d1ed20b14b41400f8022001417f871900f2003c0b5903704fa025c73a400f8016004452f800500321c642798abb03260bfc0078b3f0dae555401a82d923c20c5c011801d214e0ee44d9400f802200141828d7b001d00460058079021600ac00c800b0e32004408c8025096a00d2008c00500524c3c01580190022002c38c95f3097200d404b82d080570014014800b058e046410d93c480530cbc0058079000a05d4085834b03ae06f47c4837b0e2a03d49d78391006202247198449156100460148079002200ac10d8019000a01ac04f80c91f0d00ae08c802b0e321804197800b00f20424018c175037a075c1bd87150f621ecc420882b07225c942b686ef0cad00ae01487190212046498740118052002c38c9253005604643658d7b1ace4a1400893bd000a16ca015c719021200a438c86d70d3a25a400c802b0b0202040a7402b8e3201e4012934d08f500a600587190052064c0cf8123059213cc25c81192f92035410d934d05fa555434c869d003207140188cbf051d00a601482d5012e1c6436b8107001625a4740802b000a020400c82d5012e303409e402b80520b5404b800b12d23a0403c821b0032001405184b9056900a659f863d0c8a191c014937f0032002c25c9349082500a632386450c7a2cfc0ea832f001601e40f381ed005214fc2a3802b007600dc0488175139256dc05f85cd10be1e4496987430f5a034c9c4806f2abe0ef46e9403b8e320422015cb3f0052151c01580378016297a015c2031f1243fc800881521e900a659f863d0c82002c313400f805e089a005c019000a003c08c802f005200ac005801702ad00ae70694771d6a4c3a014c00f005e00a4a408019000a046417f802b01e251da015c06b005612c40b5402baafe0492014c00f005e046400c8029005635ecbdb8079000a003c014802b063204646bd86cb003200bc38c84ef09620b8a014c00f010a003408c80052b9a006403c802f08521c643558029012e35ec1ad888b0322052cc42803728ed00a6003800d00f643cc88390bd0052385c025402b810a00649e493cb0d3232fa007c71900f2001400c800f002a008c00e951f09de12dc258803b0b825dd446486d72aaa42a428e802b007a166c065894d08dd00f60e080c9051900ee011922b010a42a2007c01900760214007403b80321c6403c80610b825a5cc2590a88073003408940378e3201e427784b1178e124c1dc869d133d00d636b91e11819003e38c89692aaa11bc634859e801b021400683f3007600d40078dcf04a600dc01c97b701e2060c0ac820e807300bc01a4037801e00ec01b84e1006a005c22a804100720204101858e807700d400684e9000e00f42d38bf5006a003c0068253008a005c023804110de3da401d983f2ea901060078041000d011e01a8017001e373c0068253018648ac09f803b041251da022c007001e373c006809b04a63fa425584a902ce4bcca418a43027e40fa01cc00f000e098c01c403d801a003c6e78253008a00f409f4045806a003c6e7809b04a6011c0788183008a17442ad81592a75011e007800d000e0fcc020403b801e1384003907904c641da01cd003200a403c01d900a806b00340078dcf012a001c12980392d8a04fc01a8041a03e098c2f3403584a600340078dcf012a00e4b628035006e11c42378041027e37dc2148007013652fc7f38877008e2892020c00f0d7900e60078038806f00340078dcf012a094c061803700da03a4081816d02f6475c05c842a806b003c01a80c300731af401e40358072010400780070136138401a8c0d07c202f45fa85a71476011c8019005201635144284039801a01241f98038809303340064039800e026c01c8bf50b4e2fda023c00f000e098c88381dd040601c40408e568083003c003911504c6405201cc00f09c2001c999826326b9003e01a8039001e094c006842902e6438c00b8217065e05246ba904528ee11342418e4907d2116201cc253001a003c2148173006a0ca2007c00d04a61fb401a800d0072094c0078edf0292179c0279044801f0034129814907c2003c0068039000e026c1298041200a3dac8078e2b20023f9c80a851f02521aec2f280bd00ee0b042388559009a37dca5f40418072011c7c68e1300823e22023c007001e00e402782030092160432580b528f2102c023404f801e00e4003809b03ba07d40288e588073003c00680070136)))) (q (q (ReplayFast.packedGroup 5 0x49a007c00f0022000c002808f0002289419f8335141250a450a40119442000c50c85cb0c0e28741d989e3022e520c24d95911436001404781b1000228943868381263a1ec43da87ad0b4e1fdc3f1879f111e2824240847d319e0ffc0c394290dd6101c3c383111429003e0008a2513e2003c50d87230216136c7cb400f8006001404789e3036200047fa8a21144a1c341c087b310561ed43f187b10fee27c400384b7001e2864509807f0ad24fe2003c2db0006001404789e30362000451280072b2212dc4f896150f621ed43a987cf002a280c17d81350021005616d8003000a023c0008a25000e56444f896150f6620ac3da87e30f621fdc17b8a13001f000c4f18a2100022894ace8a190326172caae8a09001e287471b802707624ec4508400f894a4eaa003c01f05b6000c002808f13c606c41b48a21000228943868a1b095606144f8800705ee284c3038033143a286431a85cb27561ff43fb87b7091a5bbc35986af0d6a48ba003c001144a000c002808f13c612ac0c289f103622884386858d22c2181c50e400393c6000c00780670002289400a86c1000d00560079559011e0e442ff800f2ab228a41c880891441003e001839100022894510800f002a27c426d8a1b0962287450c963101fd00568c78014801f0e44510856d093646f404740038006003a008c0111439003e040858d1cc5000e00c8017001e1c841c88a210002289438692f32e06284c00d8a110212003416d89e31412463c1a389f1142a1a4409c856d095e5fcc00184df0bbe20fa00dc391001e5c0c509863125e628840008a250e1a173400689e314120d1c50a849513cd0066be7800e802f003c00a918f13e206a44f14015801a2822008c001144a062c9418405143d003e51489e3011e0e445108089116d002eabe95c480132a54214810b0c961aac00484290216192c08e800b2abe1c8cbf38011001e136c46c91048023192cbf39156801f0b6c254978e801710a408592eb0c96047421487232fce003c522801105e624ac005401181020e54734400f8c965f9c26d915680171d445414009872215b4045400583721c849638001003e0bd417c9289021e55640408dc1096a19fc002800900be438c1f9858d00fa39a2004c10b11560022002c0012ab2370424d808103721c84005800480130034004400b80d216340bc83031de602bc67b828906110016040810b0b1a149c210841f002a143492f90e28003003c0028133001612e40009775002e13bc38c85c10dba1a645b7916b03be520400c80b304e611dc1fc80b72a3a02c40418283014201ac2488498801f1c642798195000a00042e086dd0d32) (q (ReplayFast.packedGroup 4 0x1ed49c3874316ca033c3dc80a5271a2e82009c019002e00541c88003001e001c1bc80010682134456f8021071e070c46180128033003c001800115121d7cbcb401780022fbc001800f002a0e440008a95002e01cc38a81b306f20304bcb838f26ce073c5fd83b12d3e10f200bc0030002181c5f7838f17f500563258003001e0de400092db15120084bcb97a505b64c3c197875f150a2a3461080a3024606dcaf984b1064e018ca2d401380062fa457183412f2d0046542942914d1003e00883911522000c0398379119a003a008c00117fe1c3c0038b3506f2000c548807300222b941a08013270e2db400a8017178a626408a93b9094a009c5fc401785ee17ea00ac379021630a45fa8339095608f40c289893131004e0008bff00222b941a08003152201cc38781b3174a02fc9c2401180062a44039800117fe1c3c0038b3506f206dcac8801105b662642fd863d174a55c43dc87410f6621e4bbd8b6d065e07a41a88609015a00b4009935480232a44ac88bf50956000c039800117fe1c3c0544007800606cc00382e915221c54548800312922a22003c003000e15c403a800e800f000c03a8007001f000c0008bff10d62faa003c00300ea06cc463871511424ebc09b8ba1134e258c9c140038006001404789e3000e003c50182e90b1a) (ReplayFast.packedGroup 3 0x1400084290c4a0e44004800b000e023c0028391000658c40bb400f8016001c04780050722000c00692eb231e0b6c0bb8a688017001c047800b001a463c5b6400b95ca00045ff84db000e023c00297e7085218948ab400786f2000c000800f002e004c0038a892f2e0cfc0084007802a0e440098607002e000c003833f066a002c1c78b6928522f42005cb6528522f32003c0150722004ca41849b0006003c00b827705b61c542de80730c0e564400381b306f25e5cbbd8147165a2fa45df87b10f6a045c31e87530e86024c06787b901e602940058ba08027003c38a8003000202141bc801900e6004cbcb977b15be))) (q (ReplayFast.packedGroup 2 0xc0048b2f00ea001c04780050b021442000c007011e00141208007011e4bac16d92f3001a5564258849b000a0e4400182f313c213341a3856d0cba211c41f87fb0fc60004544892b177d0006003808f000a0e44000870b0b96213c24a8bd08003001c04780050722000c000808c8013003c0058007011e) (q (ReplayFast.packedGroup 1 0x141c8800317d62a44aac84b117f258c4b2e40018012001c04780050722000c000800b15164b944958ba3107a2f02005c007011e00141c880010ada) (ReplayFast.packedGroup 0 0x1200045fa8007011e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36893 : (runProg 6 (evenMask 217) (s36893,get4 s36893 0) p36893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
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
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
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
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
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
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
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
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h82 h88 h90 h100 h102 h104 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36893 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u1 Z4 1)⟩,⟨Z969,(R Z4768 u72 72),(R Z7787 u110 110),Z969⟩,⟨(R Z2001 u40 40),(R (R Z5586 u26 26) u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2965,Z6710,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4006 u72 72),(R (R Z7289 u82 82) u110 110),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R Z1154 u24 24),(R Z4964 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2214,Z5959,Z2214,Z2214⟩,⟨Z3118,Z6828,Z3118,Z3118⟩⟩,⟨⟨(R Z485 u26 26),Z4250,(R (R Z7509 u24 24) u88 88),(R Z485 u26 26)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5146,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2517 49),Z6135,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3256 127),Z6937,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4504 u120 120),Z7649,(R u15 Z728 15)⟩,⟨(R Z1630 u24 24),(R Z5370 u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6411,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3506,Z7066,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3816,(R (R Z7223 u82 82) u110 110),(R u65 Z27 65)⟩,⟨Z1016,(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R Z7839 u110 110),Z1016⟩,⟨Z2131,Z5661,Z2131,Z2131⟩,⟨Z3012,(R Z6744 u110 110),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4068 u26 26) u76 76) u90 90),Z7343,(R u65 Z239 65)⟩,⟨Z1277,(R Z4991 u76 76),Z1277,Z1277⟩,⟨Z2246,Z6007,Z2246,Z2246⟩,⟨(R u127 Z3163 127),(R Z6852 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4316 u26 26) u90 90),(R (R Z7528 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1492,Z5203,Z1492,Z1492⟩,⟨(R u113 Z2537 113),(R Z6198 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z6967 u110 110),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4628 u103 103),(R Z7682 u110 110),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5423 u26 26) u90 90) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z6490,Z2753,Z2753⟩,⟨Z3591,Z7107,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R Z7245 u82 82),(R u1 Z44 1)⟩,⟨Z1053,(R Z4903 u72 72),Z1053,Z1053⟩,⟨Z2148,(R Z5740 u120 120),Z2148,Z2148⟩,⟨(R u127 Z3057 127),Z6767,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4126,(R (R Z7402 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1371,(R (R Z5044 u76 76) u120 120),Z1371,Z1371⟩,⟨Z2319,(R (R Z6047 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3197,Z6883,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4394 u26 26) u90 90),(R (R Z7552 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1516,Z5246,Z1516,Z1516⟩,⟨(R u113 Z2570 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3395,(R Z6997 u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4682 u120 120),Z7720,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1821 36),(R (R Z5514 u26 26) u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2799 102),Z6566,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3639,Z7136,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R Z7266 u82 82),(R u65 Z118 65)⟩,⟨Z1093,(R Z4930 u76 76),Z1093,Z1093⟩,⟨Z2177,(R (R Z5836 u103 103) u120 120),Z2177,Z2177⟩,⟨Z3099,(R (R Z6801 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z437 65),Z4186,Z7466,(R u65 Z437 65)⟩,⟨Z1401,(R (R Z5108 u26 26) u90 90),Z1401,Z1401⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6087 u110 110),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R Z3229 u110 110),(R Z6909 u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z692,Z4444,Z7586,Z692⟩,⟨Z1550,(R (R Z5328 u26 26) u90 90),Z1550,Z1550⟩,⟨(R u113 Z2634 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R Z7031 u110 110),Z3456,Z3456⟩⟩,⟨⟨Z937,(R (R Z4735 u72 72) u76 76),Z7754,Z937⟩,⟨Z1897,(R (R (R Z5539 u26 26) u90 90) u120 120),Z1897,Z1897⟩,⟨Z2912,Z6654,Z2912,Z2912⟩,⟨Z3684,(R Z7176 u82 82),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3747,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u1 Z9 1)⟩,⟨Z974,(R (R (R Z4785 u26 26) u72 72) u90 90),(R Z7792 u110 110),Z974⟩,⟨Z2102,Z5602,Z2102,Z2102⟩,⟨(R Z2987 u26 26),Z6721,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4024 u72 72),Z7297,(R u1 Z200 1)⟩,⟨Z1174,(R (R (R (R Z4971 u26 26) u76 76) u90 90) u103 103),Z1174,Z1174⟩,⟨Z2223,(R (R Z5974 u24 24) u88 88),Z2223,Z2223⟩,⟨Z3122,Z6836,Z3122,Z3122⟩⟩,⟨⟨(R Z507 u76 76),Z4262,(R (R Z7513 u24 24) u88 88),(R Z507 u76 76)⟩,⟨Z1452,(R Z5171 u103 103),Z1452,Z1452⟩,⟨(R u113 Z2525 113),Z6151,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z6948 u24 24) u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4512,(R Z7656 u110 110),(R u15 Z735 15)⟩,⟨(R Z1653 u88 88),(R Z5395 u103 103),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2706 49),(R Z6434 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,(R (R Z7083 u24 24) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R Z7229 u82 82),(R u65 Z31 65)⟩,⟨(R Z1020 u82 82),(R Z4836 u72 72),(R Z7845 u110 110),(R Z1020 u82 82)⟩,⟨Z2136,(R Z5706 u120 120),Z2136,Z2136⟩,⟨(R Z3016 u90 90),(R Z6748 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4076 u76 76),(R Z7358 u110 110),(R Z270 u38 38)⟩,⟨(R Z1286 u90 90),(R Z5006 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u36 Z2256 36),(R Z6015 u110 110),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3175,Z6860,Z3175,Z3175⟩⟩,⟨⟨Z579,Z4344,(R (R Z7533 u24 24) u88 88),Z579⟩,⟨Z1496,(R (R Z5223 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u49 Z2542 49),(R Z6214 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,Z6972,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z759 15),(R Z4644 u103 103),Z7691,(R u15 Z759 15)⟩,⟨(R u102 Z1755 102),Z5436,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2774 u38 38),Z6534,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3602,(R Z7114 u110 110),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R Z7251 u82 82),(R u65 Z65 65)⟩,⟨Z1070,(R Z4909 u76 76),Z1070,Z1070⟩,⟨Z2152,(R Z5751 u120 120),Z2152,Z2152⟩,⟨Z3068,Z6776,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),Z4140,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u79 Z343 79)⟩,⟨Z1381,(R Z5056 u76 76),Z1381,Z1381⟩,⟨Z2341,Z6058,Z2341,Z2341⟩,⟨Z3208,Z6891,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4402 u26 26) u90 90),(R (R Z7556 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1529,(R Z5285 u103 103),Z1529,Z1529⟩,⟨(R Z2593 u82 82),Z6319,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3417,Z7004,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4692,Z7726,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1828 36),(R (R Z5520 u26 26) u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2811 63),(R Z6587 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3645,Z7142,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3976 u72 72) u76 76),(R Z7270 u82 82),(R u65 Z129 65)⟩,⟨Z1110,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1110,Z1110⟩,⟨(R Z2184 u110 110),(R Z5844 u120 120),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3106,(R (R Z6805 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4198 u26 26) u90 90),(R (R Z7491 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1411,(R (R Z5114 u26 26) u90 90),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6098,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6914 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z703,(R Z4458 u120 120),Z7602,Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5334 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,(R (R Z6371 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3464,(R Z7038 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z949,(R (R Z4744 u72 72) u76 76),(R Z7759 u110 110),Z949⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R (R Z5560 u26 26) u90 90) u103 103),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2932 49),Z6666,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3699,(R Z7183 u82 82),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u65 Z19 65)⟩,⟨Z984,(R (R (R Z4799 u26 26) u72 72) u90 90),Z7796,Z984⟩,⟨Z2108,Z5637,Z2108,Z2108⟩,⟨(R Z2991 u26 26),(R Z6731 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4038 u72 72) u120 120),(R (R Z7311 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z1180 u88 88),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2236 u111 111),Z5983,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3128 63),Z6843,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4286,(R (R Z7519 u24 24) u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1471,Z5192,Z1471,Z1471⟩,⟨(R u113 Z2529 113),Z6163,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4532,(R Z7663 u110 110),(R u79 Z742 79)⟩,⟨(R Z1657 u88 88),Z5401,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2731 113),Z6454,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3542,(R (R Z7087 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,(R (R Z7234 u82 82) u110 110),(R u1 Z36 1)⟩,⟨Z1025,(R Z4858 u72 72),Z1025,Z1025⟩,⟨Z2140,(R Z5727 u103 103),Z2140,Z2140⟩,⟨(R u63 Z3025 63),(R Z6754 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4096 u76 76),(R Z7388 u110 110),(R u102 Z283 102)⟩,⟨Z1350,(R (R Z5029 u76 76) u103 103),Z1350,Z1350⟩,⟨(R u112 Z2269 112),Z6026,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3185,(R Z6874 u110 110),Z3185,Z3185⟩⟩,⟨⟨Z587,(R (R Z4374 u26 26) u90 90),(R (R Z7537 u24 24) u88 88),Z587⟩,⟨Z1502,(R (R Z5229 u26 26) u90 90),Z1502,Z1502⟩,⟨(R u49 Z2546 49),(R Z6227 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,Z6977,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z764 15),Z4652,Z7696,(R u15 Z764 15)⟩,⟨Z1765,(R Z5456 u103 103),Z1765,Z1765⟩,⟨(R Z2778 u38 38),Z6546,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3616,Z7118,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3874,(R Z7255 u82 82),(R Z87 u82 82)⟩,⟨Z1075,(R (R Z4918 u76 76) u120 120),Z1075,Z1075⟩,⟨Z2156,(R Z5821 u103 103),Z2156,Z2156⟩,⟨Z3087,Z6790,Z3087,Z3087⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4158 u103 103),Z7426,(R (R Z377 u24 24) u40 40)⟩,⟨Z1388,Z5082,Z1388,Z1388⟩,⟨(R (R Z2345 u110 110) u111 111),Z6067,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3216,(R Z6901 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z671,(R (R Z4418 u26 26) u90 90),(R (R Z7560 u24 24) u88 88),Z671⟩,⟨Z1536,Z5302,Z1536,Z1536⟩,⟨(R u49 Z2608 49),Z6342,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3433,Z7008,Z3433,Z3433⟩⟩,⟨⟨(R Z888 u26 26),Z4708,Z7733,(R Z888 u26 26)⟩,⟨(R u36 Z1838 36),(R (R Z5526 u26 26) u90 90),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2847 127),Z6607,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3661,Z7160,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z158,(R Z3986 u72 72),(R Z7280 u82 82),Z158⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4946 u76 76),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2188 u110 110),Z5855,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3110,Z6818,Z3110,Z3110⟩⟩,⟨⟨Z455,Z4208,(R (R Z7499 u24 24) u88 88),Z455⟩,⟨(R Z1418 u26 26),Z5131,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u112 (R u104 Z2500 104) 112),Z6110,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨(R u63 Z3244 63),Z6922,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z711,Z4470,Z7638,Z711⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5339 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2666 36),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3489,(R Z7045 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z960,(R (R (R Z4754 u26 26) u72 72) u90 90),(R Z7765 u110 110),Z960⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5566 u26 26) u90 90),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2946 113),Z6679,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3706,(R Z7191 u82 82),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R Z7217 u82 82),(R u65 Z23 65)⟩,⟨(R Z995 u24 24),(R (R (R (R Z4818 u26 26) u72 72) u90 90) u103 103),Z7816,(R Z995 u24 24)⟩,⟨Z2113,(R Z5655 u103 103),Z2113,Z2113⟩,⟨Z3002,Z6738,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z232 65),(R Z4048 u72 72),(R (R Z7318 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R Z1259 u26 26),(R Z4985 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2241 u111 111),Z5995,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3152 127),Z6847,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4306,(R (R Z7523 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1481,Z5197,Z1481,Z1481⟩,⟨(R u113 Z2533 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z6957 u24 24) u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4550,Z7676,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5417,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),Z6462,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,(R (R Z7092 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,(R Z7238 u82 82),(R u1 Z40 1)⟩,⟨Z1046,(R Z4887 u72 72),Z1046,Z1046⟩,⟨Z2144,Z5733,Z2144,Z2144⟩,⟨(R u127 Z3049 127),(R Z6759 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4110 u76 76) u120 120),Z7397,(R u102 Z293 102)⟩,⟨Z1364,(R (R Z5035 u76 76) u103 103),Z1364,Z1364⟩,⟨(R (R Z2292 u76 76) u100 100),Z6042,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3191,(R Z6879 u110 110),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4379 u26 26) u90 90),(R (R (R Z7542 u24 24) u88 88) u110 110),(R u15 Z621 15)⟩,⟨Z1509,(R (R Z5234 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u49 Z2550 49),Z6271,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,Z6981,Z3378,Z3378⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4668,Z7704,(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5508,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u102 Z2789 102),(R Z6555 u110 110),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3620,Z7131,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R Z7260 u82 82),(R u1 Z104 1)⟩,⟨Z1083,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1083,Z1083⟩,⟨Z2170,(R Z5826 u103 103),Z2170,Z2170⟩,⟨Z3094,(R (R Z6796 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z414 1),Z4166,Z7450,(R u1 Z414 1)⟩,⟨Z1393,(R (R Z5102 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2358,Z6081,Z2358,Z2358⟩,⟨Z3225,(R Z6905 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z688,Z4428,(R (R Z7564 u24 24) u88 88),Z688⟩,⟨Z1546,Z5316,Z1546,Z1546⟩,⟨(R u113 Z2623 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3439,Z7026,Z3439,Z3439⟩⟩,⟨⟨Z925,(R Z4728 u120 120),Z7738,Z925⟩,⟨(R Z1892 u38 38),(R (R (R Z5534 u26 26) u90 90) u103 103),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6619,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3668,(R Z7167 u110 110),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z3998 u72 72),(R Z7284 u82 82),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1127 u82 82),(R (R (R Z4952 u26 26) u76 76) u90 90),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2204,(R Z5872 u120 120),Z2204,Z2204⟩,⟨Z3114,Z6824,Z3114,Z3114⟩⟩,⟨⟨Z481,Z4230,(R (R Z7504 u24 24) u88 88),Z481⟩,⟨Z1438,(R Z5140 u103 103),Z1438,Z1438⟩,⟨(R u49 Z2511 49),Z6122,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),Z6931,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4488,Z7644,(R Z720 u110 110)⟩,⟨Z1606,Z5352,Z1606,Z1606⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6395 u24 24) u88 88),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3496,(R Z7050 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z964,(R Z4763 u72 72),(R Z7772 u110 110),Z964⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R (R Z5574 u26 26) u90 90) u120 120),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u113 Z2955 113),(R Z6691 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3721,(R Z7197 u82 82),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R (R (R Z7204 u24 24) u82 82) u88 88),(R u1 Z5 1)⟩,⟨Z970,(R (R (R Z4770 u26 26) u72 72) u90 90),Z7788,Z970⟩,⟨(R Z2002 u40 40),Z5587,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2971,Z6713,Z2971,Z2971⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z4008 u72 72),(R Z7290 u82 82),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1167,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1167,Z1167⟩,⟨Z2217,(R Z5962 u82 82),Z2217,Z2217⟩,⟨Z3119,Z6829,Z3119,Z3119⟩⟩,⟨⟨Z492,Z4252,(R (R Z7510 u24 24) u88 88),Z492⟩,⟨(R Z1445 u76 76),Z5147,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2518 49),Z6139,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),Z6941,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4506,Z7650,(R u15 Z730 15)⟩,⟨(R Z1631 u24 24),Z5371,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6414,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3510,(R (R Z7068 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3817,(R Z7224 u82 82),(R u65 Z28 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z4824 u26 26) u72 72) u90 90),Z7840,(R (R Z1017 u82 82) u88 88)⟩,⟨Z2133,Z5662,Z2133,Z2133⟩,⟨(R Z3013 u90 90),Z6745,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z244,(R Z4070 u76 76),Z7344,Z244⟩,⟨(R Z1282 u90 90),(R (R Z4999 u76 76) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u36 Z2250 36),Z6010,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3164 127),Z6853,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4320,(R (R Z7529 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1493,(R Z5205 u120 120),Z1493,Z1493⟩,⟨(R u113 Z2538 113),(R Z6199 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z6969,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z754 79),(R Z4630 u103 103),(R Z7683 u110 110),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5424 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,Z6495,Z2755,Z2755⟩,⟨Z3593,Z7108,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R Z7246 u82 82),(R u1 Z45 1)⟩,⟨Z1058,(R Z4905 u76 76),Z1058,Z1058⟩,⟨Z2149,Z5741,Z2149,Z2149⟩,⟨(R u127 Z3061 127),Z6768,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4134 u26 26) u90 90),(R (R Z7403 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1375,(R Z5045 u76 76),Z1375,Z1375⟩,⟨Z2338,Z6050,Z2338,Z2338⟩,⟨Z3199,(R Z6884 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4396 u26 26) u90 90),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u79 Z647 79)⟩,⟨Z1520,Z5261,Z1520,Z1520⟩,⟨(R u113 Z2572 113),Z6302,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,Z6998,Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4684 u120 120),Z7722,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1822 36),(R (R Z5515 u26 26) u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2801 u120 120),Z6571,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3641,Z7139,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R Z7267 u82 82),(R u65 Z126 65)⟩,⟨Z1094,(R (R Z4934 u76 76) u120 120),Z1094,Z1094⟩,⟨Z2178,(R Z5837 u103 103),Z2178,Z2178⟩,⟨Z3100,(R (R (R Z6802 u24 24) u88 88) u110 110),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z440 65),Z4188,Z7481,(R u65 Z440 65)⟩,⟨Z1402,(R (R Z5109 u26 26) u90 90),Z1402,Z1402⟩,⟨(R Z2373 u38 38),Z6091,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3232 63),(R Z6911 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z694,Z4448,Z7588,Z694⟩,⟨(R Z1551 u90 90),(R (R Z5329 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2635 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R Z7032 u110 110),Z3458,Z3458⟩⟩,⟨⟨Z940,(R (R (R (R Z4737 u26 26) u72 72) u76 76) u90 90),(R Z7755 u110 110),Z940⟩,⟨(R Z1923 u103 103),(R (R Z5540 u26 26) u90 90),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u49 Z2914 49),(R Z6658 u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3686,(R Z7178 u82 82),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3749,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u1 Z12 1)⟩,⟨Z978,(R Z4792 u72 72),(R Z7793 u110 110),Z978⟩,⟨Z2104,(R Z5605 u120 120),Z2104,Z2104⟩,⟨(R Z2988 u26 26),Z6722,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4026 u72 72),(R (R Z7308 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),(R (R (R Z4972 u26 26) u76 76) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2224,(R (R Z5975 u24 24) u88 88),Z2224,Z2224⟩,⟨Z3123,Z6838,Z3123,Z3123⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4266,(R (R Z7516 u24 24) u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1464,(R Z5175 u120 120),Z1464,Z1464⟩,⟨(R u113 Z2526 113),(R Z6155 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4522 u103 103),Z7657,(R u15 Z737 15)⟩,⟨(R Z1654 u88 88),(R Z5396 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2707 49),Z6438,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,(R (R Z7084 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R Z7230 u82 82),(R u65 Z32 65)⟩,⟨(R Z1021 u88 88),(R Z4838 u72 72),Z7846,(R Z1021 u88 88)⟩,⟨Z2137,Z5707,Z2137,Z2137⟩,⟨(R Z3017 u90 90),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4080 u76 76),Z7372,(R Z272 u38 38)⟩,⟨Z1287,(R (R Z5009 u76 76) u120 120),Z1287,Z1287⟩,⟨(R u36 Z2257 36),Z6019,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3177,(R Z6870 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z580,(R Z4360 u120 120),(R (R Z7534 u24 24) u88 88),Z580⟩,⟨Z1497,(R (R Z5224 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u49 Z2543 49),(R Z6215 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z6973,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z760 15),(R Z4646 u103 103),Z7692,(R u15 Z760 15)⟩,⟨(R u102 Z1756 102),(R Z5440 u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2775,Z6535,Z2775,Z2775⟩,⟨Z3613,Z7115,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z7252 u82 82),(R u65 Z66 65)⟩,⟨Z1071,(R Z4910 u76 76),Z1071,Z1071⟩,⟨Z2153,Z5752,Z2153,Z2153⟩,⟨Z3071,(R (R Z6779 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4142,(R (R Z7408 u24 24) u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨Z1382,(R (R Z5059 u26 26) u90 90),Z1382,Z1382⟩,⟨(R (R Z2342 u110 110) u111 111),Z6059,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3210,Z6895,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4404 u26 26) u90 90),(R (R (R Z7557 u24 24) u88 88) u110 110),(R u79 Z658 79)⟩,⟨Z1530,(R Z5291 u103 103),Z1530,Z1530⟩,⟨Z2594,Z6330,Z2594,Z2594⟩,⟨Z3418,(R Z7005 u110 110),Z3418,Z3418⟩⟩,⟨⟨(R Z885 u26 26),(R Z4698 u120 120),(R Z7727 u110 110),(R Z885 u26 26)⟩,⟨(R u36 Z1832 36),(R (R Z5521 u26 26) u90 90),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u63 Z2814 63),Z6591,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3649,Z7143,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3978 u72 72),(R Z7271 u82 82),(R u65 Z130 65)⟩,⟨Z1111,(R Z4939 u76 76),Z1111,Z1111⟩,⟨(R Z2185 u110 110),(R Z5850 u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3107,Z6808,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4200 u26 26) u90 90),(R (R Z7492 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1412,Z5121,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6915 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z705,(R Z4460 u120 120),(R Z7608 u110 110),Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5335 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2653 36),(R (R Z6378 u24 24) u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3465,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z950,(R (R (R Z4748 u72 72) u76 76) u120 120),Z7760,Z950⟩,⟨(R u102 Z1956 102),(R (R (R (R Z5563 u26 26) u90 90) u103 103) u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2935,Z6667,Z2935,Z2935⟩,⟨Z3701,(R (R Z7184 u82 82) u110 110),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3769,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u65 Z20 65)⟩,⟨Z985,(R (R (R Z4813 u26 26) u72 72) u90 90),(R Z7808 u110 110),Z985⟩,⟨Z2109,(R Z5640 u120 120),Z2109,Z2109⟩,⟨Z2992,(R (R Z6734 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4040 u72 72) u120 120),(R (R Z7312 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1181,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1181,Z1181⟩,⟨(R Z2237 u111 111),Z5990,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3137 63),(R Z6844 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z512,Z4290,(R (R Z7520 u24 24) u88 88),Z512⟩,⟨Z1478,(R (R Z5194 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u113 Z2530 113),Z6166,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R (R Z6954 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4534,Z7665,(R u79 Z743 79)⟩,⟨Z1659,Z5406,Z1659,Z1659⟩,⟨(R u113 Z2733 113),Z6455,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3553,(R (R Z7089 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R Z7235 u82 82),(R u1 Z37 1)⟩,⟨Z1031,(R (R Z4877 u72 72) u103 103),Z1031,Z1031⟩,⟨Z2141,(R (R Z5729 u103 103) u120 120),Z2141,Z2141⟩,⟨(R u63 Z3035 63),(R Z6755 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z290,(R Z4098 u76 76),Z7390,Z290⟩,⟨Z1355,(R (R Z5030 u76 76) u103 103),Z1355,Z1355⟩,⟨Z2271,Z6030,Z2271,Z2271⟩,⟨Z3186,Z6875,Z3186,Z3186⟩⟩,⟨⟨Z588,(R (R Z4376 u26 26) u90 90),(R (R Z7538 u24 24) u88 88),Z588⟩,⟨Z1503,(R (R Z5230 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,(R Z6978 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z766 15),Z4656,Z7700,(R u15 Z766 15)⟩,⟨(R u36 Z1770 36),(R Z5461 u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2779 u38 38),Z6547,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3617,(R Z7124 u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7256 u82 82),Z88⟩,⟨Z1076,(R Z4919 u76 76),Z1076,Z1076⟩,⟨Z2164,(R Z5822 u103 103),Z2164,Z2164⟩,⟨Z3091,(R (R Z6793 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4160 u103 103),Z7433,(R (R Z378 u24 24) u40 40)⟩,⟨Z1389,(R (R Z5088 u26 26) u90 90),Z1389,Z1389⟩,⟨(R Z2347 u111 111),Z6071,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3218,(R Z6902 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z676,(R (R Z4420 u26 26) u90 90),(R (R (R Z7561 u24 24) u88 88) u110 110),Z676⟩,⟨Z1540,(R Z5311 u120 120),Z1540,Z1540⟩,⟨(R u49 Z2610 49),Z6343,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,Z7011,Z3434,Z3434⟩⟩,⟨⟨(R Z889 u26 26),(R Z4722 u120 120),Z7735,(R Z889 u26 26)⟩,⟨(R (R u36 Z1843 36) u40 40),(R (R (R Z5529 u26 26) u90 90) u120 120),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u127 Z2850 127),Z6610,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3663,Z7162,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3988 u72 72),(R Z7281 u82 82),(R u36 Z159 36)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4949 u76 76) u120 120),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2189,(R Z5860 u120 120),Z2189,Z2189⟩,⟨Z3111,Z6819,Z3111,Z3111⟩⟩,⟨⟨Z459,(R Z4222 u103 103),(R (R Z7501 u24 24) u88 88),Z459⟩,⟨Z1425,(R Z5135 u120 120),Z1425,Z1425⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R (R Z6114 u24 24) u88 88),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨(R u63 Z3247 63),Z6926,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z714,(R Z4482 u103 103),(R Z7639 u110 110),Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5341,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2667 36),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3491,(R Z7047 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z961,(R Z4756 u72 72),Z7766,Z961⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5567 u26 26) u90 90),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2947 113),Z6682,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3716,(R Z7192 u82 82),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R Z7218 u82 82),(R u65 Z24 65)⟩,⟨Z1004,(R (R (R Z4819 u26 26) u72 72) u90 90),(R Z7833 u110 110),Z1004⟩,⟨Z2125,Z5656,Z2125,Z2125⟩,⟨Z3003,Z6739,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z233 65),(R Z4052 u76 76),(R (R Z7319 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1260 u26 26),(R (R Z4988 u76 76) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2242,Z5998,Z2242,Z2242⟩,⟨(R u127 Z3153 127),Z6848,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4308,(R (R Z7525 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1482,(R Z5200 u103 103),Z1482,Z1482⟩,⟨(R u113 Z2534 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4622 u103 103),Z7677,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5418 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),Z6474,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,(R (R Z7093 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3849,(R Z7239 u82 82),(R u1 Z41 1)⟩,⟨Z1048,(R Z4888 u72 72),Z1048,Z1048⟩,⟨Z2145,(R Z5735 u120 120),Z2145,Z2145⟩,⟨(R u127 Z3050 127),(R (R Z6760 u82 82) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4112 u76 76) u120 120),(R (R Z7399 u24 24) u88 88),(R Z294 u72 72)⟩,⟨Z1366,(R Z5036 u76 76),Z1366,Z1366⟩,⟨Z2295,Z6043,Z2295,Z2295⟩,⟨Z3194,(R Z6880 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4380 u26 26) u90 90),(R (R Z7543 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1510,Z5236,Z1510,Z1510⟩,⟨(R u49 Z2551 49),Z6275,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,Z6990,Z3380,Z3380⟩⟩,⟨⟨Z811,Z4672,Z7707,Z811⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5509 u26 26) u90 90),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u102 Z2796 102),Z6559,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3632,Z7132,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R (R Z7261 u82 82) u110 110),(R u65 Z115 65)⟩,⟨Z1084,(R Z4924 u76 76),Z1084,Z1084⟩,⟨Z2171,(R Z5827 u103 103),Z2171,Z2171⟩,⟨Z3095,(R (R Z6797 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u1 Z415 1),Z4168,Z7451,(R u1 Z415 1)⟩,⟨Z1394,(R (R Z5103 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2367,Z6082,Z2367,Z2367⟩,⟨(R Z3226 u110 110),(R Z6906 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z689,(R Z4438 u103 103),(R (R Z7565 u24 24) u88 88),Z689⟩,⟨(R Z1547 u90 90),Z5325,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2624 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3451,(R Z7027 u110 110),Z3451,Z3451⟩⟩,⟨⟨Z926,Z4732,Z7739,Z926⟩,⟨(R Z1893 u38 38),(R (R Z5535 u26 26) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6622,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3670,(R Z7169 u110 110),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4000 u72 72),(R Z7285 u82 82),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4953 u76 76),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2209,Z5954,Z2209,Z2209⟩,⟨Z3115,(R Z6825 u110 110),Z3115,Z3115⟩⟩,⟨⟨(R Z482 u26 26),Z4236,(R (R Z7506 u24 24) u88 88),(R Z482 u26 26)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5141,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2512 49),Z6130,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3252 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z721 u110 110),Z4490,Z7646,(R Z721 u110 110)⟩,⟨(R Z1627 u24 24),Z5356,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2695 u120 120),(R (R Z6398 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3498,(R Z7051 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z965,(R (R Z4765 u72 72) u120 120),Z7773,Z965⟩,⟨Z1989,(R (R Z5576 u26 26) u90 90),Z1989,Z1989⟩,⟨(R u113 Z2956 113),(R Z6695 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3722,(R Z7199 u82 82),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3745,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u1 Z6 1)⟩,⟨Z972,(R Z4777 u72 72),Z7789,Z972⟩,⟨Z2083,Z5591,Z2083,Z2083⟩,⟨Z2977,(R Z6714 u82 82),Z2977,Z2977⟩⟩,⟨⟨Z194,(R (R Z4018 u72 72) u103 103),(R Z7291 u82 82),Z194⟩,⟨Z1168,(R (R (R Z4967 u26 26) u76 76) u90 90),Z1168,Z1168⟩,⟨Z2218,(R Z5963 u82 82),Z2218,Z2218⟩,⟨Z3120,Z6830,Z3120,Z3120⟩⟩,⟨⟨Z503,(R (R Z4258 u26 26) u90 90),(R (R Z7511 u24 24) u88 88),Z503⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5165 u103 103),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2522 49),Z6147,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3259 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4508,Z7651,(R u15 Z731 15)⟩,⟨Z1644,Z5372,Z1644,Z1644⟩,⟨Z2700,Z6426,Z2700,Z2700⟩,⟨Z3517,Z7070,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7227 u82 82),(R u65 Z29 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z4825 u26 26) u72 72) u90 90),Z7841,(R (R Z1018 u82 82) u88 88)⟩,⟨Z2134,(R Z5681 u103 103),Z2134,Z2134⟩,⟨(R Z3014 u90 90),Z6746,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z247,(R Z4072 u76 76),Z7353,Z247⟩,⟨(R Z1283 u90 90),(R Z5001 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u36 Z2251 36),Z6011,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3165 127),Z6854,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4324,(R (R Z7530 u24 24) u88 88),(R Z562 u76 76)⟩,⟨Z1494,Z5206,Z1494,Z1494⟩,⟨(R u113 Z2540 113),(R Z6203 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,Z6970,Z3318,Z3318⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4632 u103 103),(R Z7684 u110 110),(R (R u79 Z757 79) u111 111)⟩,⟨Z1712,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1712,Z1712⟩,⟨Z2764,(R Z6519 u110 110),Z2764,Z2764⟩,⟨Z3595,Z7112,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R Z7248 u82 82),(R u65 Z62 65)⟩,⟨Z1063,(R (R (R Z4907 u26 26) u76 76) u90 90),Z1063,Z1063⟩,⟨Z2150,Z5742,Z2150,Z2150⟩,⟨(R u127 Z3062 127),Z6770,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4136 u26 26) u90 90),(R (R Z7405 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1376,(R (R Z5054 u76 76) u120 120),Z1376,Z1376⟩,⟨Z2339,Z6051,Z2339,Z2339⟩,⟨Z3200,(R (R Z6887 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4398 u26 26) u90 90),(R (R Z7554 u24 24) u88 88),(R u79 Z648 79)⟩,⟨(R Z1525 u26 26),Z5266,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2573 113),Z6310,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3399,Z6999,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4688,(R Z7723 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1826 36),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2806,Z6578,Z2806,Z2806⟩,⟨Z3642,Z7140,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3899 u76 76),(R (R Z7268 u82 82) u110 110),(R u65 Z127 65)⟩,⟨Z1095,(R Z4935 u76 76),Z1095,Z1095⟩,⟨Z2182,Z5841,Z2182,Z2182⟩,⟨Z3101,(R (R Z6803 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z441 65),Z4190,(R (R Z7489 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1403,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1403,Z1403⟩,⟨(R (R Z2374 u38 38) u48 48),Z6094,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3233 63),(R Z6912 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z695,Z4450,(R Z7593 u110 110),Z695⟩,⟨(R Z1552 u90 90),(R (R (R Z5332 u26 26) u90 90) u103 103),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2636 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,(R Z7033 u110 110),Z3460,Z3460⟩⟩,⟨⟨Z941,(R (R Z4738 u72 72) u76 76),Z7756,Z941⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5541 u26 26) u90 90),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2920 49),(R Z6659 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3688,(R Z7179 u82 82),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R (R (R Z7210 u24 24) u82 82) u88 88),(R u1 Z15 1)⟩,⟨Z979,(R Z4797 u72 72),Z7794,Z979⟩,⟨Z2105,Z5606,Z2105,Z2105⟩,⟨(R Z2989 u26 26),Z6728,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4028 u72 72),(R (R Z7309 u24 24) u88 88),(R u1 Z207 1)⟩,⟨(R Z1177 u88 88),(R (R (R Z4973 u26 26) u76 76) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2225,Z5978,Z2225,Z2225⟩,⟨Z3124,Z6839,Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4270,(R (R Z7517 u24 24) u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1465,(R Z5190 u120 120),Z1465,Z1465⟩,⟨(R u113 Z2527 113),Z6159,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4524 u103 103),Z7658,(R u15 Z739 15)⟩,⟨Z1655,Z5397,Z1655,Z1655⟩,⟨(R u49 Z2719 49),Z6439,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3538,(R (R Z7085 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R Z7232 u82 82),(R u65 Z34 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4851 u72 72) u103 103),(R Z7850 u110 110),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2138,(R Z5725 u103 103),Z2138,Z2138⟩,⟨Z3018,(R Z6751 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z281,(R (R Z4090 u76 76) u103 103),Z7383,Z281⟩,⟨Z1341,(R Z5010 u76 76),Z1341,Z1341⟩,⟨Z2258,Z6022,Z2258,Z2258⟩,⟨Z3182,Z6871,Z3182,Z3182⟩⟩,⟨⟨Z581,(R (R Z4370 u26 26) u90 90),(R (R (R Z7535 u24 24) u88 88) u110 110),Z581⟩,⟨Z1499,(R (R (R Z5227 u26 26) u90 90) u103 103),Z1499,Z1499⟩,⟨(R u49 Z2544 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z6974,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z761 15),(R Z4648 u103 103),(R Z7693 u110 110),(R u15 Z761 15)⟩,⟨(R u102 Z1757 102),Z5441,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2776 u38 38),Z6538,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3614,Z7116,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R (R Z7253 u82 82) u110 110),(R u65 Z68 65)⟩,⟨Z1072,(R Z4914 u76 76),Z1072,Z1072⟩,⟨Z2154,(R Z5818 u103 103),Z2154,Z2154⟩,⟨Z3085,Z6783,Z3085,Z3085⟩⟩,⟨⟨(R Z375 u40 40),Z4144,(R (R Z7409 u24 24) u88 88),(R Z375 u40 40)⟩,⟨Z1383,(R (R Z5074 u26 26) u90 90),Z1383,Z1383⟩,⟨(R (R Z2343 u110 110) u111 111),Z6062,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3212,(R Z6897 u110 110),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4410 u26 26) u90 90) u120 120),(R (R Z7558 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1534,(R Z5295 u120 120),Z1534,Z1534⟩,⟨(R u49 Z2597 49),(R Z6334 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,Z7006,Z3420,Z3420⟩⟩,⟨⟨(R Z886 u26 26),(R Z4700 u120 120),(R Z7729 u110 110),(R Z886 u26 26)⟩,⟨(R u36 Z1833 36),(R (R (R Z5524 u26 26) u90 90) u103 103),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2815 63),Z6595,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3652,Z7158,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z139,(R Z3980 u72 72),(R Z7278 u82 82),Z139⟩,⟨Z1112,(R Z4941 u76 76),Z1112,Z1112⟩,⟨Z2186,(R Z5851 u120 120),Z2186,Z2186⟩,⟨Z3108,Z6809,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z450 65),Z4202,(R (R (R Z7497 u24 24) u88 88) u110 110),(R u65 Z450 65)⟩,⟨Z1413,Z5125,Z1413,Z1413⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z6103 u82 82),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨(R u63 Z3238 63),(R Z6916 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z708,Z4464,Z7630,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5337 u26 26) u90 90) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2664 36),(R (R Z6382 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3467,(R Z7041 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z951,(R (R Z4749 u72 72) u76 76),Z7762,Z951⟩,⟨(R u102 Z1957 102),(R (R (R Z5564 u26 26) u90 90) u103 103),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2940 113),Z6670,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3703,(R Z7185 u82 82),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3771,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u65 Z21 65)⟩,⟨Z986,(R (R (R Z4814 u26 26) u72 72) u90 90),(R Z7812 u110 110),Z986⟩,⟨Z2110,(R Z5650 u120 120),Z2110,Z2110⟩,⟨Z2994,Z6736,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z226 65),(R Z4044 u72 72),(R (R Z7315 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1235,(R (R (R Z4978 u26 26) u76 76) u90 90),Z1235,Z1235⟩,⟨(R Z2238 u111 111),Z5991,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3140 63),Z6845,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4294,(R (R Z7521 u24 24) u88 88),(R u15 Z518 15)⟩,⟨Z1479,Z5195,Z1479,Z1479⟩,⟨(R u113 Z2531 113),(R Z6171 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4544 u120 120),Z7673,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5415 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),Z6458,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3560,(R (R Z7090 u24 24) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3842,(R Z7236 u82 82),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z4878 u72 72) u103 103),Z1032,Z1032⟩,⟨Z2142,(R Z5730 u103 103),Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R Z6756 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4100 u76 76),Z7391,(R u102 Z291 102)⟩,⟨Z1356,(R (R Z5031 u76 76) u103 103),Z1356,Z1356⟩,⟨(R u112 Z2274 112),Z6031,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3187,Z6876,Z3187,Z3187⟩⟩,⟨⟨Z590,(R (R Z4377 u26 26) u90 90),(R (R Z7540 u24 24) u88 88),Z590⟩,⟨Z1504,(R (R (R Z5232 u26 26) u90 90) u120 120),Z1504,Z1504⟩,⟨(R u49 Z2548 49),Z6255,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,Z6979,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z787 79),(R Z4662 u120 120),(R Z7701 u110 110),(R u79 Z787 79)⟩,⟨Z1791,Z5462,Z1791,Z1791⟩,⟨(R u102 Z2787 102),Z6550,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3618,Z7127,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R Z7257 u82 82),(R u1 Z91 1)⟩,⟨Z1081,(R Z4920 u76 76),Z1081,Z1081⟩,⟨Z2165,(R Z5823 u103 103),Z2165,Z2165⟩,⟨Z3092,(R (R Z6794 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4162,Z7442,(R (R Z379 u24 24) u40 40)⟩,⟨Z1390,(R Z5094 u103 103),Z1390,Z1390⟩,⟨Z2354,Z6077,Z2354,Z2354⟩,⟨Z3221,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3221,Z3221⟩⟩,⟨⟨Z678,Z4422,(R (R (R Z7562 u24 24) u88 88) u110 110),Z678⟩,⟨Z1541,Z5312,Z1541,Z1541⟩,⟨(R u113 Z2621 113),Z6346,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3436,(R Z7023 u110 110),Z3436,Z3436⟩⟩,⟨⟨Z917,(R Z4724 u120 120),Z7736,Z917⟩,⟨(R (R u36 Z1844 36) u40 40),(R (R Z5530 u26 26) u90 90),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6611,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3665,(R Z7163 u110 110),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z7282 u82 82),(R u36 Z160 36)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4950 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2191,(R Z5861 u120 120),Z2191,Z2191⟩,⟨Z3112,Z6820,Z3112,Z3112⟩⟩,⟨⟨Z472,(R Z4224 u103 103),(R (R Z7502 u24 24) u88 88),Z472⟩,⟨Z1427,Z5136,Z1427,Z1427⟩,⟨(R u49 Z2509 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R Z6928 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z718,(R Z4484 u103 103),Z7641,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5345,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2682,(R (R Z6390 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3493,(R Z7048 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z962,(R Z4757 u72 72),Z7767,Z962⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z5569 u26 26) u90 90) u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2952 113),Z6683,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3718,(R Z7193 u82 82),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R Z7219 u82 82),(R u65 Z25 65)⟩,⟨Z1005,(R (R (R Z4820 u26 26) u72 72) u90 90),Z7836,Z1005⟩,⟨Z2128,Z5657,Z2128,Z2128⟩,⟨Z3005,Z6742,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z237 65),(R Z4058 u76 76),(R Z7339 u110 110),(R u65 Z237 65)⟩,⟨Z1273,(R Z4989 u76 76),Z1273,Z1273⟩,⟨(R u36 Z2244 36),Z5999,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3154 127),Z6850,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4310,(R (R Z7526 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1483,Z5201,Z1483,Z1483⟩,⟨(R u113 Z2535 113),(R Z6194 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6961,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4624 u103 103),Z7679,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5419 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),Z6483,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3585,(R (R Z7094 u24 24) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R Z7243 u82 82),(R u1 Z42 1)⟩,⟨Z1051,(R Z4897 u72 72),Z1051,Z1051⟩,⟨Z2146,Z5736,Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R Z6761 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z300,(R Z4116 u76 76),(R (R Z7400 u24 24) u88 88),Z300⟩,⟨Z1369,(R Z5040 u76 76),Z1369,Z1369⟩,⟨Z2300,(R (R Z6045 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3195,Z6881,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4390 u26 26) u90 90) u103 103),(R (R Z7544 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1514,Z5241,Z1514,Z1514⟩,⟨(R u113 Z2568 113),Z6283,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3392,Z6992,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4674,Z7709,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1817 u103 103),(R (R Z5510 u26 26) u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2797,Z6562,Z2797,Z2797⟩,⟨Z3635,(R Z7133 u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R Z7262 u82 82),(R u65 Z116 65)⟩,⟨Z1085,(R Z4926 u76 76),Z1085,Z1085⟩,⟨Z2172,(R (R Z5829 u103 103) u120 120),Z2172,Z2172⟩,⟨Z3096,(R (R Z6798 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z426 1),Z4170,Z7458,(R u1 Z426 1)⟩,⟨Z1399,(R (R Z5104 u26 26) u90 90),Z1399,Z1399⟩,⟨(R (R Z2369 u38 38) u48 48),Z6083,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R Z3227 u110 110),(R Z6907 u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z690,(R Z4440 u103 103),(R (R Z7566 u24 24) u88 88),Z690⟩,⟨(R Z1548 u90 90),Z5326,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2632 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z7029,Z3452,Z3452⟩⟩,⟨⟨Z934,(R (R Z4733 u72 72) u76 76),Z7740,Z934⟩,⟨(R Z1894 u38 38),(R (R Z5536 u26 26) u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6623,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3680,Z7171,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4002 u72 72),(R (R Z7287 u82 82) u110 110),(R (R Z190 u72 72) u100 100)⟩,⟨Z1129,(R Z4955 u76 76),Z1129,Z1129⟩,⟨Z2211,Z5955,Z2211,Z2211⟩,⟨Z3116,Z6826,Z3116,Z3116⟩⟩,⟨⟨(R Z483 u26 26),(R Z4244 u120 120),(R (R Z7507 u24 24) u88 88),(R Z483 u26 26)⟩,⟨(R Z1442 u90 90),Z5142,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2514 49),Z6131,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z6935,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z722 u110 110),Z4494,Z7647,(R Z722 u110 110)⟩,⟨(R Z1628 u24 24),Z5362,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z6399 u24 24) u88 88),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3500,(R Z7052 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z966,(R Z4766 u72 72),(R Z7783 u110 110),Z966⟩,⟨Z1990,(R (R (R Z5584 u26 26) u90 90) u120 120),Z1990,Z1990⟩,⟨(R u113 Z2958 113),Z6703,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3724,(R Z7201 u82 82),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3746,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u1 Z8 1)⟩,⟨Z973,(R Z4783 u72 72),(R Z7791 u110 110),Z973⟩,⟨Z2084,Z5592,Z2084,Z2084⟩,⟨Z2986,(R (R Z6717 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4020 u72 72) u103 103),(R Z7292 u82 82),(R u1 Z195 1)⟩,⟨Z1171,(R (R (R Z4968 u26 26) u76 76) u90 90),Z1171,Z1171⟩,⟨Z2219,Z5967,Z2219,Z2219⟩,⟨Z3121,Z6834,Z3121,Z3121⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4260 u26 26) u90 90),(R (R Z7512 u24 24) u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1447,(R Z5166 u103 103),Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z6150,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4510,Z7655,(R u15 Z732 15)⟩,⟨Z1645,(R Z5390 u103 103),Z1645,Z1645⟩,⟨(R u49 Z2701 49),Z6430,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3524,(R (R Z7082 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R Z7228 u82 82),(R u65 Z30 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4827 u72 72),(R Z7843 u110 110),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2135,(R Z5705 u120 120),Z2135,Z2135⟩,⟨(R Z3015 u90 90),Z6747,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z261,(R Z4074 u76 76),Z7354,Z261⟩,⟨(R Z1285 u90 90),(R (R Z5004 u76 76) u103 103),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2252,(R Z6014 u110 110),Z2252,Z2252⟩,⟨(R u127 Z3166 127),Z6855,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z577,(R Z4340 u103 103),(R (R Z7531 u24 24) u88 88),Z577⟩,⟨Z1495,(R (R Z5222 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2541,(R Z6211 u82 82),Z2541,Z2541⟩,⟨Z3320,Z6971,Z3320,Z3320⟩⟩,⟨⟨Z758,(R (R Z4640 u103 103) u120 120),Z7688,Z758⟩,⟨(R Z1737 u38 38),Z5432,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2768,Z6527,Z2768,Z2768⟩,⟨Z3598,Z7113,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R Z7249 u82 82),(R u65 Z63 65)⟩,⟨Z1064,(R Z4908 u76 76),Z1064,Z1064⟩,⟨Z2151,(R Z5750 u120 120),Z2151,Z2151⟩,⟨(R u127 Z3063 127),Z6771,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4138,(R (R Z7406 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1377,(R (R Z5055 u76 76) u120 120),Z1377,Z1377⟩,⟨Z2340,Z6054,Z2340,Z2340⟩,⟨Z3201,Z6889,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4400 u26 26) u90 90),(R (R Z7555 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1528,Z5267,Z1528,Z1528⟩,⟨(R u113 Z2575 113),Z6311,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,Z7003,Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4690,Z7724,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1827 36),(R (R Z5519 u26 26) u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u63 Z2808 63),Z6582,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3644,(R Z7141 u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R Z7269 u82 82),(R u65 Z128 65)⟩,⟨Z1096,(R Z4936 u76 76),Z1096,Z1096⟩,⟨(R Z2183 u110 110),Z5842,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3105,(R (R Z6804 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z446 65),Z4192,(R (R Z7490 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1404,(R (R Z5113 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6095,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z6913 u82 82) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,Z4452,Z7594,Z702⟩,⟨Z1553,(R (R Z5333 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2645,(R (R Z6370 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3463,Z7034,Z3463,Z3463⟩⟩,⟨⟨Z948,(R (R Z4740 u72 72) u76 76),Z7758,Z948⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R (R Z5559 u26 26) u90 90) u103 103),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2921 49),Z6663,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3697,(R Z7180 u82 82),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u1 Z18 1)⟩,⟨Z980,(R Z4798 u72 72),Z7795,Z980⟩,⟨Z2107,Z5607,Z2107,Z2107⟩,⟨(R Z2990 u26 26),Z6729,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4032 u72 72),(R (R Z7310 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),(R (R (R Z4974 u26 26) u76 76) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2230,Z5982,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z6842,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4282 u103 103),(R (R (R Z7518 u24 24) u88 88) u110 110),(R Z510 u90 90)⟩,⟨Z1469,(R Z5191 u120 120),Z1469,Z1469⟩,⟨(R u113 Z2528 113),Z6162,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4530,Z7659,(R u15 Z741 15)⟩,⟨(R Z1656 u88 88),Z5398,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2727 113),Z6442,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3540,(R (R Z7086 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3831,(R Z7233 u82 82),Z35⟩,⟨Z1023,(R Z4857 u72 72),(R Z7851 u110 110),Z1023⟩,⟨Z2139,(R Z5726 u103 103),Z2139,Z2139⟩,⟨(R u63 Z3024 63),(R Z6752 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4092 u76 76) u103 103),Z7386,(R u102 Z282 102)⟩,⟨Z1343,(R Z5011 u76 76),Z1343,Z1343⟩,⟨(R u36 Z2262 36),Z6023,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3184,Z6873,Z3184,Z3184⟩⟩,⟨⟨Z585,(R (R Z4372 u26 26) u90 90),(R (R Z7536 u24 24) u88 88),Z585⟩,⟨Z1500,(R (R Z5228 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2545 49),(R Z6223 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,Z6976,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z763 15),Z4650,Z7694,(R u15 Z763 15)⟩,⟨(R Z1762 u100 100),Z5447,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2777 u38 38),Z6539,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3615,Z7117,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R Z7254 u82 82),(R u65 Z70 65)⟩,⟨Z1074,(R Z4915 u76 76),Z1074,Z1074⟩,⟨Z2155,(R (R Z5820 u103 103) u120 120),Z2155,Z2155⟩,⟨Z3086,Z6784,Z3086,Z3086⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4146,Z7424,(R (R Z376 u24 24) u40 40)⟩,⟨Z1387,Z5081,Z1387,Z1387⟩,⟨(R (R Z2344 u110 110) u111 111),Z6063,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3214,Z6898,Z3214,Z3214⟩⟩,⟨⟨Z669,(R (R (R Z4412 u26 26) u90 90) u120 120),(R (R Z7559 u24 24) u88 88),Z669⟩,⟨Z1535,Z5297,Z1535,Z1535⟩,⟨(R u49 Z2598 49),(R Z6335 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,Z7007,Z3432,Z3432⟩⟩,⟨⟨Z887,Z4704,Z7731,Z887⟩,⟨(R u36 Z1834 36),(R (R Z5525 u26 26) u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2826 63),Z6598,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3658,(R Z7159 u110 110),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z141,(R Z3984 u72 72),(R (R Z7279 u82 82) u110 110),Z141⟩,⟨Z1122,(R Z4945 u76 76),Z1122,Z1122⟩,⟨(R Z2187 u110 110),Z5852,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3109,Z6815,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z452 65),Z4206,(R (R Z7498 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1414,Z5127,Z1414,Z1414⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6107,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨(R u63 Z3241 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z709,Z4468,Z7634,Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5338 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,(R (R Z6383 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3488,(R Z7043 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z952,(R (R Z4750 u72 72) u76 76),(R Z7763 u110 110),Z952⟩,⟨(R u102 Z1960 102),(R (R (R Z5565 u26 26) u90 90) u103 103),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2943 113),(R Z6675 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3704,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R Z7216 u82 82),(R u65 Z22 65)⟩,⟨Z990,(R (R (R Z4815 u26 26) u72 72) u90 90),(R Z7814 u110 110),Z990⟩,⟨Z2112,Z5652,Z2112,Z2112⟩,⟨Z2997,Z6737,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z227 65),(R Z4046 u72 72),(R (R Z7317 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1248,(R Z4980 u76 76),Z1248,Z1248⟩,⟨(R Z2240 u111 111),Z5994,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3151 127),Z6846,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4302 u120 120),(R (R Z7522 u24 24) u88 88),(R u15 Z519 15)⟩,⟨Z1480,Z5196,Z1480,Z1480⟩,⟨(R u113 Z2532 113),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4548,(R Z7674 u110 110),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5416 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),Z6459,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3561,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R Z7237 u82 82),(R u1 Z39 1)⟩,⟨Z1038,(R Z4884 u72 72),Z1038,Z1038⟩,⟨Z2143,(R Z5731 u103 103),Z2143,Z2143⟩,⟨(R u127 Z3045 127),(R Z6758 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4104 u76 76),(R Z7393 u110 110),(R u102 Z292 102)⟩,⟨Z1361,(R (R (R Z5033 u76 76) u103 103) u120 120),Z1361,Z1361⟩,⟨(R u112 Z2280 112),(R Z6035 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3188,(R Z6878 u110 110),Z3188,Z3188⟩⟩,⟨⟨Z618,(R (R Z4378 u26 26) u90 90),(R (R Z7541 u24 24) u88 88),Z618⟩,⟨Z1508,(R (R Z5233 u26 26) u90 90),Z1508,Z1508⟩,⟨(R u49 Z2549 49),Z6263,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3376,Z6980,Z3376,Z3376⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4664 u120 120),Z7702,(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5463,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2788,Z6551,Z2788,Z2788⟩,⟨Z3619,Z7128,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7259 u82 82),(R u1 Z92 1)⟩,⟨Z1082,(R Z4921 u76 76),Z1082,Z1082⟩,⟨Z2166,(R (R Z5825 u103 103) u120 120),Z2166,Z2166⟩,⟨Z3093,(R (R Z6795 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z406,Z4164,Z7444,Z406⟩,⟨Z1392,Z5100,Z1392,Z1392⟩,⟨Z2355,Z6079,Z2355,Z2355⟩,⟨(R Z3224 u110 110),(R Z6904 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z686,Z4424,(R (R (R Z7563 u24 24) u88 88) u110 110),Z686⟩,⟨Z1542,(R (R Z5313 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u113 Z2622 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3437,Z7025,Z3437,Z3437⟩⟩,⟨⟨Z922,(R Z4726 u120 120),(R Z7737 u110 110),Z922⟩,⟨Z1871,(R (R Z5531 u26 26) u90 90),Z1871,Z1871⟩,⟨(R Z2880 u40 40),(R Z6615 u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3666,Z7166,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z3996 u26 26) u72 72) u90 90),(R (R Z7283 u82 82) u110 110),(R u36 Z161 36)⟩,⟨(R Z1126 u88 88),(R Z4951 u76 76),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2203,Z5862,Z2203,Z2203⟩,⟨Z3113,Z6823,Z3113,Z3113⟩⟩,⟨⟨(R Z480 u26 26),Z4228,(R (R Z7503 u24 24) u88 88),(R Z480 u26 26)⟩,⟨Z1429,Z5137,Z1429,Z1429⟩,⟨(R u49 Z2510 49),Z6118,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),Z6930,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4486,Z7643,(R Z719 u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5351,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2688,(R (R Z6394 u24 24) u88 88),Z2688,Z2688⟩,⟨Z3495,(R (R Z7049 u82 82) u110 110),Z3495,Z3495⟩⟩,⟨⟨Z963,(R Z4761 u72 72),Z7768,Z963⟩,⟨(R u102 Z1969 102),(R (R Z5571 u26 26) u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2953 113),Z6686,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3719,(R Z7194 u82 82),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3814,(R Z7222 u82 82),(R u65 Z26 65)⟩,⟨Z1006,(R (R (R Z4821 u26 26) u72 72) u90 90),(R Z7837 u110 110),Z1006⟩,⟨Z2130,(R Z5660 u120 120),Z2130,Z2130⟩,⟨Z3008,Z6743,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4066 u26 26) u76 76) u90 90),Z7340,(R u65 Z238 65)⟩,⟨Z1274,(R Z4990 u76 76),Z1274,Z1274⟩,⟨Z2245,Z6006,Z2245,Z2245⟩,⟨(R u127 Z3162 127),Z6851,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4314 u26 26) u90 90),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u79 Z555 79)⟩,⟨Z1490,Z5202,Z1490,Z1490⟩,⟨(R u113 Z2536 113),(R Z6195 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3297 127),Z6963,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4626 u103 103),Z7680,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5420 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,Z6486,Z2750,Z2750⟩,⟨Z3589,Z7097,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R (R Z7244 u82 82) u110 110),(R u1 Z43 1)⟩,⟨Z1052,(R (R Z4902 u72 72) u120 120),Z1052,Z1052⟩,⟨Z2147,Z5737,Z2147,Z2147⟩,⟨(R u127 Z3056 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4120 u76 76),(R (R Z7401 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1370,(R Z5041 u76 76),Z1370,Z1370⟩,⟨Z2318,(R (R Z6046 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3196,Z6882,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4392 u26 26) u90 90) u103 103),(R (R Z7545 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1515,Z5245,Z1515,Z1515⟩,⟨(R u113 Z2569 113),Z6287,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3394,Z6995,Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4676,Z7718,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1820 36),(R (R (R Z5513 u26 26) u90 90) u103 103),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u102 Z2798 102),Z6563,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3637,Z7134,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R Z7263 u82 82),(R u65 Z117 65)⟩,⟨Z1086,(R (R Z4929 u76 76) u103 103),Z1086,Z1086⟩,⟨Z2176,(R Z5830 u103 103),Z2176,Z2176⟩,⟨Z3097,(R (R Z6800 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z434 65),Z4184,Z7459,(R u65 Z434 65)⟩,⟨Z1400,(R (R (R Z5107 u26 26) u90 90) u103 103),Z1400,Z1400⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6086 u110 110),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R Z3228 u110 110),(R Z6908 u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z691,Z4442,Z7585,Z691⟩,⟨(R Z1549 u90 90),(R (R Z5327 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2633 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,Z7030,Z3455,Z3455⟩⟩,⟨⟨Z935,(R (R Z4734 u72 72) u76 76),(R Z7744 u110 110),Z935⟩,⟨(R Z1896 u38 38),(R (R Z5537 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6626,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3683,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4004 u72 72),(R (R Z7288 u82 82) u110 110),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1153 u24 24),(R (R Z4958 u76 76) u103 103),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2212,Z5958,Z2212,Z2212⟩,⟨Z3117,Z6827,Z3117,Z3117⟩⟩,⟨⟨(R Z484 u26 26),Z4248,(R (R (R Z7508 u24 24) u88 88) u110 110),(R Z484 u26 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5145 u120 120),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2515 49),Z6134,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z6936,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4502 u120 120),(R Z7648 u110 110),(R Z723 u110 110)⟩,⟨Z1629,Z5366,Z1629,Z1629⟩,⟨(R Z2697 u100 100),Z6410,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3505,(R (R Z7054 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z967,(R Z4767 u72 72),Z7784,Z967⟩,⟨(R Z1998 u40 40),(R (R (R Z5585 u26 26) u90 90) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2961,Z6705,Z2961,Z2961⟩,⟨Z3735,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36893 ok36893)
