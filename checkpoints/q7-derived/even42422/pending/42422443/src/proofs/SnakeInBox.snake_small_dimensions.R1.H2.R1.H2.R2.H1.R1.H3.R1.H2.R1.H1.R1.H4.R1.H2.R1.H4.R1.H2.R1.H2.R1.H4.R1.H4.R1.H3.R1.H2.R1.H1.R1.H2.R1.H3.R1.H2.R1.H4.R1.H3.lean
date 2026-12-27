import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s39217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852675792886373586534460) (lf 8707773004689676255240) (lf 57349)) (node (lf 8191210140627507527822) (lf 1134999476013858856) (lf 7231970447087142141994) (lf 8191210140627507527822)) (node (lf 35738222026781) (lf 7895990182247599030312) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057755) (lf 1004423672578670604) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 11342520455) (lf 3211529) (lf 7231970430594467725324) (lf 11342520455)) (node (lf 26940786663433) (lf 1080971125838446656) (lf 7231970451485188653106) (lf 26940786663433)) (node (lf 6912925767) (lf 102259682132012) (lf 6912925767) (lf 6912925767)) (node (lf 1876131) (lf 1004423674591936554) (lf 1876131) (lf 1876131))) (node (node (lf 12013707411) (lf 3408193) (lf 7305757411287486660628) (lf 12013707411)) (node (lf 91277957943850287122137102) (lf 837753097467297816) (lf 7453376426261984362564) (lf 91277957943850287122137102)) (node (lf 131405666967751) (lf 7822257256844736544822) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930637) (lf 1004417079401119814) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1946378259) (lf 3277173) (lf 7305757420083579682852) (lf 1946378259)) (node (lf 31339772796967) (lf 783712100156801052) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045589) (lf 1008922871206674508) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 8707601867903835865096) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597575) (lf 9445872513899808129212) (lf 7453151215494289850380) (lf 1597575)) (node (lf 1843361) (lf 131952334995500) (lf 882803388063301680) (lf 1843361)) (node (lf 16980123837) (lf 7896071247040891846696) (lf 16980123837) (lf 16980123837)) (node (lf 68725718556701) (lf 945860935041040404) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 13624270987) (lf 3391773) (lf 8707754992490189996044) (lf 13624270987)) (node (lf 12416524425) (lf 963883583041880142) (lf 7748542335944778924082) (lf 12416524425)) (node (lf 5436383241) (lf 123151745384492) (lf 5436383241) (lf 5436383241)) (node (lf 7852564517) (lf 122610311200816) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268876947) (lf 3375437) (lf 9002920916466635718676) (lf 10268876947)) (node (lf 35737416605737) (lf 6863008534118911098904) (lf 9003002007648207601732) (lf 35737416605737)) (node (lf 7583965261) (lf 8855392018564662329398) (lf 7583965261) (lf 7583965261)) (node (lf 138554573168868) (lf 990907379560972370) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 15944730714125) (lf 3473791) (lf 9003074047650059616292) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 9297978754052024352796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653250196) (lf 8265123246295321624660) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007253) (lf 7674611221371986198536) (lf 2007253) (lf 2007253)))) (node (node (node (lf 4630683653) (lf 2056383) (lf 9002749775282748817420) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 1008913530592428078) (lf 891816085010481200) (lf 88255274378863047984037892)) (node (lf 96716463925156082222497824) (lf 8265096200508301541416) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1135028616763703452) (lf 936853736860024868) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 10537246853) (lf 3375401) (lf 8707601874500905631764) (lf 10537246853)) (node (lf 1053944579064422562) (lf 1008926176385433690) (lf 7674728341350577111096) (lf 1053944579064422562)) (node (lf 8634058124478159274122) (lf 1008926169741606956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1892551) (lf 882810542673657912) (lf 1892551) (lf 1892551))) (node (node (lf 5838675991) (lf 3391835) (lf 765702099828031524) (lf 5838675991)) (node (lf 16308986035) (lf 9298023787849274884120) (lf 16308986035) (lf 16308986035)) (node (lf 102158438020456222074355730) (lf 8265096210403906191418) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722499121) (lf 6936606350433440595976) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 121506840682645) (lf 963859940656201752) (lf 6936804525309719674918) (lf 121506840682645)) (node (lf 12416639129) (lf 1008892084881031196) (lf 12416639129) (lf 12416639129)) (node (lf 5839167513) (lf 860280996443275272) (lf 5839167513) (lf 5839167513)) (node (lf 16577896633) (lf 7748434226463977652232) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4765048839) (lf 17249050817) (lf 891789696731316236) (lf 4765048839)) (node (lf 100617059377319) (lf 1008908582051905594) (lf 1098987168514752560) (lf 100617059377319)) (node (lf 680003) (lf 927837185984806956) (lf 680003) (lf 680003)) (node (lf 1013431976714698912) (lf 945860936248999974) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10805682313) (lf 3195187) (lf 1098959680723877908) (lf 10805682313)) (node (lf 59926672416805) (lf 8264843990133075312664) (lf 7453367414664683094076) (lf 59926672416805)) (node (lf 59928820162573) (lf 7822284274044454305838) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 891820491177246788) (lf 7315742763) (lf 7315742763))) (node (node (lf 31337759285257) (lf 3342691) (lf 1062939679261065252) (lf 31337759285257)) (node (lf 12685090965) (lf 8265105198911463276568) (lf 12685090965) (lf 12685090965)) (node (lf 7852433491) (lf 7896161332227578953792) (lf 7852433491) (lf 7852433491)) (node (lf 7852679251) (lf 7674512142180183867400) (lf 7852679251) (lf 7852679251))) (node (node (lf 221199) (lf 963877533110681628) (lf 828755793683021866) (lf 221199)) (node (lf 94905178124558541550665754) (lf 819747494782402600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 860268902083624972) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 7748479262460251439112) (lf 16846315739) (lf 16846315739))))) (node (node (node (node (lf 90119) (lf 139105067180221) (lf 8707809033486695284744) (lf 90119)) (node (lf 6509830173) (lf 102265520603180) (lf 7748479281151949111338) (lf 6509830173)) (node (lf 68723570860061) (lf 7084369471799921393704) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398294557) (lf 860277698713649172) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 756688309476966532) (lf 3260685) (lf 7748479264659274694668) (lf 756688309476966532)) (node (lf 31338833158153) (lf 116559171977292) (lf 7305793456577180106802) (lf 31338833158153)) (node (lf 1035945575865442498) (lf 1135009369000722476) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892515) (lf 105015708942384) (lf 1892515) (lf 1892515))) (node (node (lf 12013756563) (lf 3522881) (lf 8707709960891962720276) (lf 12013756563)) (node (lf 131403384938639) (lf 954846689523761176) (lf 7674755369545411149892) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 7822284278442500816950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824881924623630630956) (lf 936859785985917002) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 6107389979) (lf 3449251) (lf 7305793448880598712356) (lf 6107389979)) (node (lf 93694038668630720082395158) (lf 927827290380140572) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330785941) (lf 1008923970718318668) (lf 121510330785941) (lf 121510330785941)) (node (lf 1675403390463279188) (lf 6789149491433807593480) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 1335443) (lf 1056879) (lf 9002677717688710758412) (lf 1335443)) (node (lf 319523) (lf 819750800632234030) (lf 1062947375842476080) (lf 319523)) (node (lf 1564735) (lf 9298023796645367906344) (lf 1564735) (lf 1564735)) (node (lf 123709890977949) (lf 1098983322371915796) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 7453250302387237781643) (lf 3408159) (lf 8707773006888699510796) (lf 7453250302387237781643)) (node (lf 25841543503883) (lf 1135020368882270286) (lf 8117504239017405317170) (lf 25841543503883)) (node (lf 50033081294923) (lf 963883575726948396) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876165) (lf 860290894866645042) (lf 1876165) (lf 1876165))) (node (node (lf 86321931657349) (lf 3359055) (lf 9002956945263654748180) (lf 86321931657349)) (node (lf 11215908654132681343016) (lf 8264961083723387158552) (lf 9002920943954426413126) (lf 11215908654132681343016)) (node (lf 15101206735) (lf 9298167919530025418806) (lf 15101206735) (lf 15101206735)) (node (lf 7449731119) (lf 1099000918718709842) (lf 7449731119) (lf 7449731119))) (node (node (lf 51131384569877) (lf 107215269134371) (lf 828753594659766310) (lf 51131384569877)) (node (lf 31339772715033) (lf 8264979100320919928860) (lf 31339772715033) (lf 31339772715033)) (node (lf 5839052823) (lf 9298239993616737894484) (lf 5839052823) (lf 5839052823)) (node (lf 2023543) (lf 828737101985349640) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 1958111) (lf 765688905688498188) (lf 11074084997)) (node (lf 15369314469) (lf 954870335600754742) (lf 990895278289027120) (lf 15369314469)) (node (lf 96718788228421268019740704) (lf 8855401018067335692328) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 778327) (lf 1062954526426628132) (lf 778327) (lf 778327))) (node (node (lf 5301985295) (lf 3244331) (lf 7231871355800711905300) (lf 5301985295)) (node (lf 26941055131685) (lf 1080987066810892384) (lf 9002893914660080746552) (lf 26941055131685)) (node (lf 44535388921869) (lf 1135039055815114796) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781959) (lf 945860937456959544) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268893319) (lf 3318163) (lf 7231889378995314442276) (lf 10268893319)) (node (lf 8929061901273685835922) (lf 981868287690899480) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361377491) (lf 8265123232001670463546) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991998988336) (lf 8117197971152999383048) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 121506572181645) (lf 1008913529116033048) (lf 8707691956389057855526) (lf 121506572181645)) (node (lf 12416524441) (lf 8043735265026314502172) (lf 12416524441) (lf 12416524441)) (node (lf 794709) (lf 860290892048072712) (lf 794709) (lf 794709)) (node (lf 2007225) (lf 6936804508817045258248) (lf 2007225) (lf 2007225)))) (node (node (node (lf 11208302727) (lf 17248952545) (lf 1062926485121531916) (lf 11208302727)) (node (lf 100617059360903) (lf 105564055633984) (lf 945870276460675120) (lf 100617059360903)) (node (lf 1728707) (lf 1008901980485435436) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 1098983323579875366) (lf 843877) (lf 843877))) (node (node (lf 87970460827784) (lf 3326259) (lf 7453286327881157722132) (lf 87970460827784)) (node (lf 33538124849165) (lf 6420223625954293252120) (lf 8707746011679214305340) (lf 33538124849165)) (node (lf 59929625468941) (lf 9298023799943902789678) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726091) (lf 936856487451033668) (lf 15906726091) (lf 15906726091))) (node (node (lf 84626873552489231146975240) (lf 3309933) (lf 7453286336677250744356) (lf 84626873552489231146975240)) (node (lf 16443187349) (lf 9298167903037351002136) (lf 16443187349) (lf 16443187349)) (node (lf 51132995624981) (lf 9298113881832055013440) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255332435) (lf 9002677715489687502856) (lf 8255332435) (lf 8255332435))) (node (node (lf 1319055) (lf 1080971123422527516) (lf 936842186350526506) (lf 1319055)) (node (lf 103916399583387) (lf 927833887449907240) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139035) (lf 105012756086796) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 7305793433487435923464) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 1106053) (lf 141304224522429) (lf 9003074032256896827400) (lf 1106053)) (node (lf 10805813401) (lf 13086851116) (lf 8707746001783609655338) (lf 10805813401)) (node (lf 68723570745373) (lf 8264961092519480180776) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555767885) (lf 860285395295158292) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 2885804043) (lf 3195157) (lf 7453367388276404027404) (lf 2885804043)) (node (lf 92919941079177) (lf 119859854393420) (lf 8117450195821876772914) (lf 92919941079177)) (node (lf 8486466157489704943750) (lf 963875879145439276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990851) (lf 107764957872176) (lf 1990851) (lf 1990851))) (node (node (lf 1220629) (lf 3293509) (lf 7674728321559367811092) (lf 1220629)) (node (lf 1071961176664227982) (lf 1080947480969183256) (lf 9002920942854914785348) (lf 1071961176664227982)) (node (lf 1712209) (lf 954863182198439990) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623227781164) (lf 1062960575552520266) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14698127515) (lf 3391869) (lf 7453376408669798318116) (lf 14698127515)) (node (lf 101717107957911) (lf 1008892084880769052) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 1080987063388209228) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662549) (lf 8707610875103090622472) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 872488965) (lf 2105595) (lf 6789140486433576091660) (lf 872488965)) (node (lf 1368227) (lf 95668450983982) (lf 891813885987192880) (lf 1368227)) (node (lf 516143) (lf 1008898681950797864) (lf 516143) (lf 516143)) (node (lf 139103322218709) (lf 105014366699556) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 42333143932933) (lf 3195173) (lf 8707809035685718540300) (lf 42333143932933)) (node (lf 90068884532267570048622626) (lf 1008922875703066708) (lf 9003074055346641010738) (lf 90068884532267570048622626)) (node (lf 129207314800843) (lf 981901273039798316) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676901) (lf 909832140035276850) (lf 15906676901) (lf 15906676901))) (node (node (lf 10537312389) (lf 3539279) (lf 747687701318516772) (lf 10537312389)) (node (lf 63225878470707) (lf 7822257240352062128152) (lf 8707800062571324244042) (lf 63225878470707)) (node (lf 1728595) (lf 8265006138411358617658) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 1099000919389798492) (lf 16175194287) (lf 16175194287))) (node (node (lf 85837127663780156267462668) (lf 783715955561054232) (lf 936839987327270950) (lf 85837127663780156267462668)) (node (lf 1405158271937216536) (lf 7822284264148849655836) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 135804116066455) (lf 9298167939321234718810) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023639) (lf 909801896485978120) (lf 2023639) (lf 2023639)))) (node (node (node (lf 13221601413) (lf 8658067553) (lf 7305676342096147333132) (lf 13221601413)) (node (lf 30239321546759) (lf 864793393975787578) (lf 936856480001851440) (lf 30239321546759)) (node (lf 1153027620231151800) (lf 9298140890235679752232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827031) (lf 860285396503117862) (lf 1827031) (lf 1827031))) (node (node (lf 1695887) (lf 3391789) (lf 8707628896098669903892) (lf 1695887)) (node (lf 33538124898341) (lf 1135039058432458864) (lf 8117477220718175928376) (lf 33538124898341)) (node (lf 59929625469003) (lf 8264961095818015064110) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175128745) (lf 882810542942093372) (lf 16175128745) (lf 16175128745))) (node (node (lf 14429642899) (lf 3473761) (lf 801730896981262372) (lf 14429642899)) (node (lf 16443187379) (lf 7822347312344609701912) (lf 16443187379) (lf 16443187379)) (node (lf 8929206034056162730178) (lf 927847081589702720) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192107217) (lf 6272559592575707807752) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8117288054694580748428) (lf 89620667007004) (lf 7453331373773036159014) (lf 8117288054694580748428)) (node (lf 12953526441) (lf 8043744272225569259548) (lf 12953526441) (lf 12953526441)) (node (lf 1794139) (lf 1004411577682149384) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 7674674271766769500168) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11208417415) (lf 3260675) (lf 8707664920497642422284) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 954868685058244672) (lf 1062964968028782640) (lf 8486285992611741450374)) (node (lf 125358554259650) (lf 864791188308672556) (lf 125358554259650) (lf 125358554259650)) (node (lf 876647) (lf 860288695306485802) (lf 876647) (lf 876647))) (node (node (lf 114359947870344) (lf 3359035) (lf 7231952420594004721684) (lf 114359947870344)) (node (lf 90673421238059478307651596) (lf 7600815246673852039192) (lf 8707755018878469062716) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 7822347324439237607470) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 990899682979577924) (lf 16846250187) (lf 16846250187))) (node (node (lf 101715094446217) (lf 3408241) (lf 6936804524210208047140) (lf 101715094446217)) (node (lf 16443023509) (lf 7084306414808068325404) (lf 16443023509) (lf 16443023509)) (node (lf 6241820741) (lf 8855446067257749012544) (lf 6241820741) (lf 6241820741)) (node (lf 16846332147) (lf 6567779555349635563528) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269903) (lf 107213658357800) (lf 6936777505910978658346) (lf 1269903)) (node (lf 138001260044443) (lf 1008898681950535720) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029675210) (lf 882810539720867852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 8117450172732132589576) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 1597573) (lf 139104127525053) (lf 6567707499954620760076) (lf 1597573)) (node (lf 1319065) (lf 117660831105068) (lf 8707800044979138199594) (lf 1319065)) (node (lf 12685107357) (lf 8855274917277769089064) (lf 12685107357) (lf 12685107357)) (node (lf 53332555702301) (lf 1004410478975811604) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 10403029131) (lf 3326229) (lf 8707745985290935238668) (lf 10403029131)) (node (lf 11342766217) (lf 131954482479180) (lf 7748524321546269409330) (lf 11342766217)) (node (lf 663623) (lf 1135012667535654956) (lf 663623) (lf 663623)) (node (lf 7852630117) (lf 111063492804656) (lf 7852630117) (lf 7852630117))) (node (node (lf 10182981044251920580612) (lf 3342663) (lf 9002893894868871446548) (lf 10182981044251920580612)) (node (lf 62125695688749) (lf 783709903146827800) (lf 8117513256112264724548) (lf 62125695688749)) (node (lf 6510223439) (lf 7822347328837284118582) (lf 6510223439) (lf 6510223439)) (node (lf 1135039063399416036) (lf 990906280049344592) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14698111115) (lf 3539325) (lf 8707773020082839044132) (lf 14698111115)) (node (lf 7010591510958326464662) (lf 8264925057125391384604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990909030104334484) (lf 8855446074954330406990) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549845) (lf 6789167505832317108232) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1409392645) (lf 2105535) (lf 7453223273088327909388) (lf 1409392645)) (node (lf 24741763391493) (lf 954858784151855150) (lf 990893079265738800) (lf 24741763391493)) (node (lf 1564847) (lf 8265069178910537269288) (lf 1564847) (lf 1564847)) (node (lf 1135030266232520916) (lf 882810541331480612) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 9887797121271134789642) (lf 3326245) (lf 6272631656766815633428) (lf 9887797121271134789642)) (node (lf 129205167055019) (lf 981902379597906006) (lf 7674692312553558081592) (lf 129205167055019)) (node (lf 1053962173398212802) (lf 981902372551442476) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986798631) (lf 1004423675128807474) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822122132367603810436) (lf 3293523) (lf 7674593222366639472676) (lf 7822122132367603810436)) (node (lf 12550856883) (lf 7822284261949826400280) (lf 9003074068540780544074) (lf 12550856883)) (node (lf 102158438020456222141603906) (lf 954865381221695546) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911023) (lf 6272523563778688778248) (lf 16040911023) (lf 16040911023))) (node (node (lf 103914386186381) (lf 89620398833688) (lf 1098969576328527910) (lf 103914386186381)) (node (lf 1515703) (lf 927827290380402716) (lf 1515703) (lf 1515703)) (node (lf 1108007568553853078) (lf 860268901815189512) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 1062924286098276360) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7231862348606289805445) (lf 8657838145) (lf 801717702841729036) (lf 7231862348606289805445)) (node (lf 56628003266567) (lf 954865386523361338) (lf 1098986069003108400) (lf 56628003266567)) (node (lf 1597507) (lf 819750793317302316) (lf 1597507) (lf 1597507)) (node (lf 106390194929471084095471648) (lf 1004410480183771174) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 13892968591) (lf 3506479) (lf 891794094777827348) (lf 13892968591)) (node (lf 59927477723179) (lf 7084252369413516525592) (lf 8117513249515194957880) (lf 59927477723179)) (node (lf 59928820162629) (lf 8264979110216524578862) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974441) (lf 990896933999181884) (lf 1974441) (lf 1974441))) (node (node (lf 7896026202252887867526) (lf 3162467) (lf 891802890870849572) (lf 7896026202252887867526)) (node (lf 12013838485) (lf 8043735262827291246616) (lf 12013838485) (lf 12013838485)) (node (lf 8929206034056095482002) (lf 1080969471202000960) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303419347153) (lf 6936642379230459625480) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 8117414157133615890572) (lf 878307490923020316) (lf 9002893904764476096550) (lf 8117414157133615890572)) (node (lf 33539064487979) (lf 8855446047466539712540) (lf 33539064487979) (lf 33539064487979)) (node (lf 104575551798932480008470554) (lf 1098953083654234120) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599027) (lf 7231970428395444469768) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1122313) (lf 3326211) (lf 7305739392490930634764) (lf 1122313)) (node (lf 26940786663461) (lf 981891934036115520) (lf 6936804531906789441586) (lf 26940786663461)) (node (lf 1630279) (lf 1008906378532012076) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 909832139498405930) (lf 1892581) (lf 1892581))) (node (node (lf 5570207763) (lf 3178813) (lf 7748461254658811691028) (lf 5570207763)) (node (lf 26941189316623) (lf 8855193843688383250456) (lf 8707773033276978577468) (lf 26941189316623)) (node (lf 100949364644900102929432590) (lf 9298113871936450363438) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 1098986074036666436) (lf 1941613) (lf 1941613))) (node (node (lf 828746454143238280) (lf 3506545) (lf 7674674287159932289060) (lf 828746454143238280)) (node (lf 1098979476094877844) (lf 8043537106642709839900) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 5704818709) (lf 1008919572671742028) (lf 5704818709) (lf 5704818709)) (node (lf 16577880243) (lf 7305649318299359805448) (lf 16577880243) (lf 16577880243))) (node (node (lf 1564823) (lf 954855490918711336) (lf 7231952432688632627242) (lf 1564823)) (node (lf 9224227824150619963546) (lf 7084333443002902364200) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 1004413776973873164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 7674737322161552801800) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))))) (node (node (node (node (node (lf 90117) (lf 139105067245805) (lf 9002920909869565952008) (lf 90117)) (node (lf 1318945) (lf 95668450738220) (lf 7305757423382114566186) (lf 1318945)) (node (lf 68723839311931) (lf 8264925063722461151272) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555816989) (lf 1062954524816015372) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 10268778629) (lf 3293449) (lf 7305757406889440149516) (lf 10268778629)) (node (lf 31338833174537) (lf 1135012670153392192) (lf 7305757427780161077298) (lf 31338833174537)) (node (lf 56630687883271) (lf 954865381221548076) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925351) (lf 1062954526829281322) (lf 1925351) (lf 1925351))) (node (node (lf 14161191059) (lf 3440961) (lf 7453331363877431509012) (lf 14161191059)) (node (lf 96218744414351) (lf 864774695634173976) (lf 7674737355146901635140) (lf 96218744414351)) (node (lf 114912858267791) (lf 8264979114614571089974) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930605) (lf 1004418178912763974) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1946378251) (lf 3309941) (lf 7453331372673524531236) (lf 1946378251)) (node (lf 65424767508519) (lf 819740897712635932) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 1080980466318344268) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 9002749773083725561864) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1204363) (lf 9335178535360133824700) (lf 7748299120674179547148) (lf 1204363)) (node (lf 15101075617) (lf 131948912074796) (lf 891810587452260400) (lf 15101075617)) (node (lf 139101174472861) (lf 8043645199630836695080) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718491165) (lf 990896931314827284) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 11476885643) (lf 3490077) (lf 7674755338759085572108) (lf 11476885643)) (node (lf 828755251310133384) (lf 1008919579315667022) (lf 8117477217419641045042) (lf 828755251310133384)) (node (lf 565257) (lf 131948912148524) (lf 565257) (lf 565257)) (node (lf 6778560549) (lf 129755190755376) (lf 6778560549) (lf 6778560549))) (node (node (lf 10537312403) (lf 3391821) (lf 9002947938064399990804) (lf 10537312403)) (node (lf 62125695672361) (lf 819738700165857304) (lf 9003074065242245660740) (lf 62125695672361)) (node (lf 62128917192781) (lf 9298113876334496874550) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1004423677276291154) (lf 1957999) (lf 1957999))) (node (node (lf 18143888187405) (lf 3506559) (lf 765703199339659302) (lf 18143888187405)) (node (lf 1515577) (lf 7084387479601361141788) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 8855419056655101018196) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 8707628889501600137224) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630814725) (lf 2023663) (lf 747674507178983436) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 1080959579020197934) (lf 909830483788398640) (lf 10773348921001831055364)) (node (lf 96718788228421268288241712) (lf 8855392010868080934952) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1135030266232471708) (lf 945860936114782244) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 85771370446980) (lf 3424553) (lf 9002749779680795328532) (lf 85771370446980)) (node (lf 1053937981793255562) (lf 1080983770423492698) (lf 7748515317645549535288) (lf 1053937981793255562)) (node (lf 44535388921925) (lf 1080983764853276716) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892519) (lf 891817741928415288) (lf 1892519) (lf 1892519))) (node (node (lf 5838659591) (lf 3473755) (lf 6567806592340562624548) (lf 5838659591)) (node (lf 102816619585683) (lf 927825091357147160) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410953392339) (lf 8855392020763685584954) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323242064) (lf 7231754255613330292744) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 103914654638221) (lf 963877532842246168) (lf 7231952430489609371686) (lf 103914654638221)) (node (lf 12953526441) (lf 1080949679992700956) (lf 12953526441) (lf 12953526441)) (node (lf 794711) (lf 105012487651336) (lf 794711) (lf 794711)) (node (lf 2023609) (lf 8117369107938839773192) (lf 2023609) (lf 2023609)))) (node (node (node (lf 79187223900077411688054791) (lf 2105585) (lf 909804095509233676) (lf 79187223900077411688054791)) (node (lf 96218610196615) (lf 1008913531397734458) (lf 936859778536783920) (lf 96218610196615)) (node (lf 1614019) (lf 954858784151683116) (lf 1614019) (lf 1614019)) (node (lf 1153045214564941984) (lf 990896932522786854) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 14026907785) (lf 3227955) (lf 6936777493816350752788) (lf 14026907785)) (node (lf 33538393350157) (lf 8855139800492854706200) (lf 7674728343549600366652) (lf 33538393350157)) (node (lf 59929625468997) (lf 7896071250339426730030) (lf 59929625468997) (lf 59929625468997)) (node (lf 7181262891) (lf 1004411581708681284) (lf 7181262891) (lf 7181262891))) (node (node (lf 1677893641) (lf 3178861) (lf 1098968476816900132) (lf 1677893641)) (node (lf 16443220153) (lf 8855401009271242670104) (lf 16443220153) (lf 16443220153)) (node (lf 5704933397) (lf 8043735284817523802176) (lf 5704933397) (lf 5704933397)) (node (lf 7852679219) (lf 7748299118475156291592) (lf 7852679219) (lf 7852679219))) (node (node (lf 86441664369572614215221262) (lf 981891931620196380) (lf 846770192460939306) (lf 86441664369572614215221262)) (node (lf 94905178124558541550600218) (lf 837761893560320040) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439131) (lf 860277698176778252) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 8117414143935113560072) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 155655) (lf 139105067049149) (lf 9002956938666584981512) (lf 155655)) (node (lf 4362346521) (lf 105564055535660) (lf 8707709972986590625834) (lf 4362346521)) (node (lf 35738221912093) (lf 819747496258879528) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718605901) (lf 860278798225293332) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1138699) (lf 3293453) (lf 8707709956493916209164) (lf 1138699)) (node (lf 31339370061833) (lf 116561319460940) (lf 7453367409167124955186) (lf 31339370061833)) (node (lf 963883583311200390) (lf 105558217064492) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990891) (lf 101161445556272) (lf 1990891) (lf 1990891))) (node (node (lf 14161240211) (lf 3547567) (lf 9002857866071852417044) (lf 14161240211)) (node (lf 855780147877691534) (lf 963853888912719896) (lf 7748542345840383574084) (lf 855780147877691534)) (node (lf 8781650092566125297806) (lf 8265006136212335362102) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016382146554406048989228) (lf 1004417079669555274) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10537361555) (lf 3187075) (lf 7453367401470543560740) (lf 10537361555)) (node (lf 93696104730989123407855638) (lf 954848888547016732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 1080981565829988428) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936101522781798484) (lf 6936723444023752441864) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1597587) (lf 1007727) (lf 6125057699778824273932) (lf 1597587)) (node (lf 352291) (lf 837765199141748782) (lf 1098976173398310960) (lf 352291)) (node (lf 532543) (lf 927833887450169384) (lf 532543) (lf 532543)) (node (lf 139103053766869) (lf 1099000914557960212) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 1155085) (lf 3490079) (lf 9002920912068589207564) (lf 1155085)) (node (lf 32438613270539) (lf 963886881576763476) (lf 9002947954557074407474) (lf 32438613270539)) (node (lf 99740291179273090748661770) (lf 1008919572671741996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1876133) (lf 882810542271004722) (lf 1876133) (lf 1876133))) (node (node (lf 10537345173) (lf 3408207) (lf 9003001981259928535060) (lf 10537345173)) (node (lf 11216124835161333661736) (lf 9297978751853001097240) (lf 8707800060372300988486) (lf 11216124835161333661736)) (node (lf 16174948559) (lf 9298239977124063477814) (lf 16174948559) (lf 16174948559)) (node (lf 16175194347) (lf 1062970471157170268) (lf 16175194347) (lf 16175194347))) (node (node (lf 51131384569869) (lf 878287699444989976) (lf 846767993437683750) (lf 51131384569869)) (node (lf 35737953443865) (lf 8855274910680699322396) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038389123694614) (lf 8855446079352376918102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 846751500763267080) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221568645) (lf 1958079) (lf 6789167508031340363788) (lf 13221568645)) (node (lf 1026913085091496068) (lf 963877534855512118) (lf 1062952873400696880) (lf 1026913085091496068)) (node (lf 106115557171361) (lf 9298122875837170237480) (lf 106115557171361) (lf 106115557171361)) (node (lf 778319) (lf 1098983323445657636) (lf 778319) (lf 778319))) (node (node (lf 1171595) (lf 3260715) (lf 765693303735009300) (lf 1171595)) (node (lf 33538393350187) (lf 1080987068958376032) (lf 7674737348549831868472) (lf 33538393350187)) (node (lf 51132458688581) (lf 7084369475098456277038) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781927) (lf 990896933730746424) (lf 16577781927) (lf 16577781927))) (node (node (lf 12282175639) (lf 3375457) (lf 7305676355290286866468) (lf 12282175639)) (node (lf 12685090995) (lf 1008889885857775640) (lf 12685090995) (lf 12685090995)) (node (lf 120410953375891) (lf 8855419042361449857082) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323012656) (lf 8707493781512778776584) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 121508719730837) (lf 1080953530968047640) (lf 9002839861568947552294) (lf 121508719730837)) (node (lf 1515689) (lf 8265096193911231774748) (lf 1515689) (lf 1515689)) (node (lf 6510256153) (lf 882810539452432392) (lf 6510256153) (lf 6510256153)) (node (lf 2105529) (lf 7231952413996934955016) (lf 2105529) (lf 2105529)))) (node (node (node (lf 13355786375) (lf 17248952513) (lf 1098955282677366796) (lf 13355786375)) (node (lf 127005875364007) (lf 107215269232704) (lf 990906273405468720) (lf 127005875364007)) (node (lf 1613893) (lf 1080959575597105196) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 105014769352746) (lf 876645) (lf 876645))) (node (node (lf 936836692953890952) (lf 3359031) (lf 7674647256766074994708) (lf 936836692953890952)) (node (lf 59927477723173) (lf 6862945483724127797272) (lf 9002893916859104002108) (lf 59927477723173)) (node (lf 100344237589254090412032012) (lf 927837185985052718) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 1004417079266902084) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122774184073) (lf 3342701) (lf 7674647265562168016932) (lf 84122774184073)) (node (lf 12684927125) (lf 9298239960631389061144) (lf 12684927125) (lf 12684927125)) (node (lf 64327135158341) (lf 8265105220901695832128) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255332403) (lf 6125057697579801018376) (lf 8255332403) (lf 8255332403))) (node (node (lf 1564833) (lf 1134996726765027356) (lf 990885382684278826) (lf 1564833)) (node (lf 138001394393259) (lf 954855485616783400) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407855819) (lf 860285394758287372) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 7453367386077380771848) (lf 9298289549712696230074) (lf 9298289549712696230074))))) (node (node (node (node (lf 1138821) (lf 139104664527069) (lf 6051198665889813790732) (lf 1138821)) (node (lf 1319069) (lf 113260637044780) (lf 7674737340853250474026) (lf 1319069)) (node (lf 11658900734477227884572) (lf 8855256902879259574312) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 68725987057749) (lf 860288693830090772) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 2885902347) (lf 3227925) (lf 7674728317161321299980) (lf 2885902347)) (node (lf 11342766245) (lf 123156241842252) (lf 8707746006181656166450) (lf 11342766245)) (node (lf 5436399685) (lf 981890277923356716) (lf 5436399685) (lf 5436399685)) (node (lf 1990819) (lf 122608700391472) (lf 1990819) (lf 1990819))) (node (node (lf 46731190542357) (lf 3342661) (lf 7748515297854340235284) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 1134990677302935576) (lf 8117504248913009967172) (lf 8781505959233624260750)) (node (lf 5436465229) (lf 1008906378532192310) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091627) (lf 1062972121162809418) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12550627475) (lf 3416479) (lf 7674737337554715590692) (lf 12550627475)) (node (lf 101717107859607) (lf 1080949679992438812) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206549) (lf 1135030259721961548) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007283) (lf 9002758780282980319240) (lf 2007283) (lf 2007283)))) (node (node (node (lf 1409359877) (lf 2105591) (lf 6936714439023520940044) (lf 1409359877)) (node (lf 1400995) (lf 107214061273134) (lf 909828284765110320) (lf 1400995)) (node (lf 1581247) (lf 1080956277062467624) (lf 1581247) (lf 1581247)) (node (lf 123709890928797) (lf 860285396368900132) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 42334217805837) (lf 3227941) (lf 9002956940865608237068) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 1008922877850550356) (lf 7231970454783723536440) (lf 90068884478223274941366282)) (node (lf 120410416439435) (lf 1008922871206674476) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443547845) (lf 936853737799548978) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525670533) (lf 3162451) (lf 6789149506826970382372) (lf 117108525670533)) (node (lf 11289668611578869858322) (lf 8264979098121896673304) (lf 8707809069770579001418) (lf 11289668611578869858322)) (node (lf 50033618231379) (lf 8855301948771138011194) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 1099008064269221996) (lf 16040943823) (lf 16040943823))) (node (node (lf 85837127663781805736230924) (lf 878297595049787416) (lf 945847186716229670) (lf 85837127663781805736230924)) (node (lf 12953526455) (lf 8265006121918684200988) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951430) (lf 9298240000213807661152) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023607) (lf 936823494652854280) (lf 2023607) (lf 2023607)))) (node (node (node (lf 11074183301) (lf 8658067521) (lf 7674611223571009454092) (lf 11074183301)) (node (lf 56628540153895) (lf 878307492936286266) (lf 945863679390810160) (lf 56628540153895)) (node (lf 9445602264933595545760) (lf 8855446054063609479208) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1827023) (lf 860288695038050342) (lf 1827023) (lf 1827023))) (node (node (lf 11745222795) (lf 3457325) (lf 828743699055116308) (lf 11745222795)) (node (lf 24741897609229) (lf 6198808653873847435288) (lf 8707773031077955321912) (lf 24741897609229)) (node (lf 51132458688525) (lf 9297978763947629002798) (lf 51132458688525) (lf 51132458688525)) (node (lf 1892521) (lf 1004410481660166204) (lf 1892521) (lf 1892521))) (node (node (lf 12282159239) (lf 3490145) (lf 828752495148138532) (lf 12282159239)) (node (lf 12685041829) (lf 8265069170114444247064) (lf 12685041829) (lf 12685041829)) (node (lf 8043744303020015894674) (lf 954868679756578880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194321) (lf 666607514862911496) (lf 16175194321) (lf 16175194321))) (node (node (lf 8117414157133615939732) (lf 783715955829489692) (lf 8707709970787567370278) (lf 8117414157133615939732)) (node (lf 12953526425) (lf 8265105201110486532124) (lf 12953526425) (lf 12953526425)) (node (lf 51133398278219) (lf 909832137216704520) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 8117396129536604045320) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 9002812825677532119052) (lf 13355901063)) (node (lf 8486322021408760414342) (lf 954870336271843392) (lf 1062970465587003440) (lf 8486322021408760414342)) (node (lf 116561454579844) (lf 100060658843692) (lf 116561454579844) (lf 116561454579844)) (node (lf 942183) (lf 860290894329774122) (lf 942183) (lf 942183))) (node (node (lf 114359947853960) (lf 3391803) (lf 7305739396888977145876) (lf 114359947853960)) (node (lf 90673421238059478307602444) (lf 7822176175558769311768) (lf 9002902924058358759484) (lf 90673421238059478307602444)) (node (lf 44535523139655) (lf 8265069182209072152622) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 1004423676336767044) (lf 16846250155) (lf 16846250155))) (node (node (lf 6789122479188201341064) (lf 3441009) (lf 7231952429390097743908) (lf 6789122479188201341064)) (node (lf 846777896962130068) (lf 756690504405811228) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 7852499029) (lf 9298167925027583557696) (lf 7852499029) (lf 7852499029)) (node (lf 16443662547) (lf 6789140484234552836104) (lf 16443662547) (lf 16443662547))) (node (node (lf 1564827) (lf 783718705078321192) (lf 7231925411090868355114) (lf 1564827)) (node (lf 7010609527555859234970) (lf 1080956277062205480) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8191345281055680184474) (lf 1004410478438940684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 8707745983091911983112) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1138823) (lf 9445872513900345131228) (lf 6789068428839538032652) (lf 1138823)) (node (lf 12953329817) (lf 119857706909740) (lf 8707854088174666743850) (lf 12953329817)) (node (lf 16980091067) (lf 864783492532666408) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057693) (lf 891817739512496148) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 11476770955) (lf 3408153) (lf 9002893890470824935436) (lf 11476770955)) (node (lf 101716168319113) (lf 138549404860492) (lf 8117459203021131530290) (lf 101716168319113)) (node (lf 5436399625) (lf 113254932774956) (lf 5436399625) (lf 5436399625)) (node (lf 7315693637) (lf 114362027737136) (lf 7315693637) (lf 7315693637))) (node (node (lf 10182981046450943836164) (lf 3162443) (lf 7674737328758622568468) (lf 10182981046450943836164)) (node (lf 35737416622121) (lf 7822203197156533583896) (lf 8707809066472044118084) (lf 35737416622121)) (node (lf 7583965263) (lf 8265069186607118663734) (lf 7583965263) (lf 7583965263)) (node (lf 131957302051044) (lf 1004423677142073424) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14698373275) (lf 3359103) (lf 8117504231320823922724) (lf 14698373275)) (node (lf 9076653869361651925158) (lf 8855220867485170778140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364884) (lf 8265105231896812109908) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072821) (lf 6936741458422261956616) (lf 2072821) (lf 2072821)))) (node (node (node (lf 2483134469) (lf 2056439) (lf 7674584201973245181964) (lf 2483134469)) (node (lf 55528357437477) (lf 963877534318641198) (lf 1062950674377408560) (lf 55528357437477)) (node (lf 1581121) (lf 8855364989270316662824) (lf 1581121) (lf 1581121)) (node (lf 1008927827197329564) (lf 1004410480049553444) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 81000834017453136196747268) (lf 3162407) (lf 738671705970737172) (lf 81000834017453136196747268)) (node (lf 129204361715851) (lf 1008923977362178134) (lf 8707709980683172020280) (lf 129204361715851)) (node (lf 981897982089117834) (lf 1008923970718318636) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 6912794663) (lf 1062954527366152242) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 3342675) (lf 8117315080136474017828) (lf 1237015)) (node (lf 12282388627) (lf 7896071238244798824472) (lf 8707854109065387671632) (lf 12282388627)) (node (lf 102157552558725185994768402) (lf 1008908577555447866) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040714415) (lf 630578717843881992) (lf 16040714415) (lf 16040714415))) (node (node (lf 121506572230797) (lf 107212584878104) (lf 6936777503711955402790) (lf 121506572230797)) (node (lf 12953526455) (lf 954848888547278876) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 860277697908342792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 1098953083654111240) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1105927) (lf 2105597) (lf 828739301008605196) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 954870335869190202) (lf 936857579513495600) (lf 88859811120685952419553314)) (node (lf 565315) (lf 837765192095219756) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 891817740720455718) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9597722761) (lf 3244337) (lf 936830091722620948) (lf 9597722761)) (node (lf 59926403964941) (lf 702645109854011416) (lf 9002956965054864048184) (lf 59926403964941)) (node (lf 44535388872717) (lf 9297996778346138517550) (lf 44535388872717) (lf 44535388872717)) (node (lf 131956832239784) (lf 1004423675799896124) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1253401) (lf 3228003) (lf 936838887815643172) (lf 1253401)) (node (lf 16443138213) (lf 8265096191712208519192) (lf 16443138213) (lf 16443138213)) (node (lf 1744981) (lf 1135012667535753280) (lf 1744981) (lf 1744981)) (node (lf 17248952529) (lf 7231790284410349322248) (lf 17248952529) (lf 17248952529))) (node (node (lf 270363) (lf 107212853313564) (lf 8707773021182350671910) (lf 270363)) (node (lf 67624059232307) (lf 9298167905236374257692) (lf 67624059232307) (lf 67624059232307)) (node (lf 104576584825608357357961242) (lf 1098983321566609416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 7305757404690416893960) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2751668233) (lf 3350935) (lf 7453313345080875483148) (lf 2751668233)) (node (lf 31338833174565) (lf 1008911880586788928) (lf 7231952437086679138354) (lf 31338833174565)) (node (lf 5839118407) (lf 1080963973643681836) (lf 5839118407) (lf 5839118407)) (node (lf 1925349) (lf 936853737262678058) (lf 1925349) (lf 1925349))) (node (node (lf 5570453523) (lf 3277117) (lf 8117396136133673811988) (lf 5570453523)) (node (lf 25841409253391) (lf 9297915701458217795608) (lf 8707800054874742849596) (lf 25841409253391)) (node (lf 114912858300615) (lf 8265105211006091182126) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930667) (lf 1099000917779185732) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 828750302635278472) (lf 3539313) (lf 8707691955289546227748) (lf 828750302635278472)) (node (lf 1098981675118133396) (lf 8264898035527627112476) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 7852433429) (lf 1080977167783411788) (lf 7852433429) (lf 7852433429)) (node (lf 16846315731) (lf 7453223270889304653832) (lf 16846315731) (lf 16846315731))) (node (node (lf 1826967) (lf 1008898686447255592) (lf 7305739408983605051434) (lf 1826967)) (node (lf 9224227823600260169882) (lf 783718699239850024) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 1004417075508805644) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 8707754990291166740488) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))))) (node (node (node (node (node (lf 155653) (lf 139105067245789) (lf 8707800026287440527368) (lf 155653)) (node (lf 2214830105) (lf 107214061027372) (lf 7453331375972059414570) (lf 2214830105)) (node (lf 33539064438813) (lf 8855220874082240544808) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398294605) (lf 1062972117002059788) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 11342520453) (lf 3178765) (lf 7453331359479384997900) (lf 11342520453)) (node (lf 31339370061861) (lf 1135014321366990912) (lf 7748479285549995622450) (lf 31339370061861)) (node (lf 98531217821735768159698950) (lf 1008908577555300396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 1098983323848310826) (lf 1990887) (lf 1990887))) (node (node (lf 12013723795) (lf 3473729) (lf 7674692292762348781588) (lf 12013723795)) (node (lf 131403384971431) (lf 83567984345112) (lf 8707755023276515573828) (lf 131403384971431)) (node (lf 131405532717255) (lf 9297996782744185028662) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722466349) (lf 1004423676470984774) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3959660571) (lf 3342709) (lf 7674692301558441803812) (lf 3959660571)) (node (lf 30239992635415) (lf 864776894657429532) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 1135023662652096588) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936101522781798484) (lf 6272640657369000624136) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1335435) (lf 9445872510601273245884) (lf 8117234002149041668108) (lf 1335435)) (node (lf 1335331) (lf 131954482479148) (lf 936846584397054000) (lf 1335331)) (node (lf 16980091037) (lf 8265006128515753967656) (lf 16980091037) (lf 16980091037)) (node (lf 123709890978005) (lf 1004423673115541524) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 13624369291) (lf 3522845) (lf 7748542315054057996300) (lf 13624369291)) (node (lf 1400875) (lf 1080977173353726030) (lf 9002920932959310135346) (lf 1400875)) (node (lf 663561) (lf 138546787221548) (lf 663561) (lf 663561)) (node (lf 1941733) (lf 134153237332016) (lf 1941733) (lf 1941733))) (node (node (lf 117108525670547) (lf 3457357) (lf 8117513229723985657876) (lf 117108525670547)) (node (lf 62126769446957) (lf 7822239225953552613400) (lf 8117477228414757322822) (lf 62126769446957)) (node (lf 7584096337) (lf 8265105215404137693238) (lf 7584096337) (lf 7584096337)) (node (lf 7584211023) (lf 1062964973599031378) (lf 7584211023) (lf 7584211023))) (node (node (lf 33537050976269) (lf 10939293740) (lf 6936741474914936373286) (lf 33537050976269)) (node (lf 35737953558569) (lf 837755297698627612) (lf 35737953558569) (lf 35737953558569)) (node (lf 5839151175) (lf 8855446078252865290324) (lf 5839151175) (lf 5839151175)) (node (lf 16980549861) (lf 9002776794681489833992) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 9463472261) (lf 2023647) (lf 6789149493632830849036) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 1135002774548742190) (lf 936852081955274800) (lf 10773348923200854310916)) (node (lf 96718788228421268288241696) (lf 9298113868637915480104) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 794719) (lf 990896932388569124) (lf 794719) (lf 794719))) (node (node (lf 1171471) (lf 3162411) (lf 747678905225494548) (lf 1171471)) (node (lf 1053944578863022218) (lf 1135026963804553306) (lf 8117450199120411656248) (lf 1053944578863022218)) (node (lf 51132727140427) (lf 1080987063388209196) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911047) (lf 909832140437930040) (lf 16040911047) (lf 16040911047))) (node (node (lf 5838921751) (lf 3490139) (lf 6789167521225479897124) (lf 5838921751)) (node (lf 133603213631667) (lf 954846689524023320) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605092925651) (lf 9298113878533520130106) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323242032) (lf 7453115184498247565320) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 121506840682637) (lf 981891931351760920) (lf 7674674288259443916838) (lf 121506840682637)) (node (lf 12953526425) (lf 1134992876326453276) (lf 12953526425) (lf 12953526425)) (node (lf 6510272537) (lf 860285394489851912) (lf 6510272537) (lf 6510272537)) (node (lf 2105589) (lf 8707664918298619166728) (lf 2105589) (lf 2105589)))) (node (node (node (lf 9597689991) (lf 2105569) (lf 936825693676109836) (lf 9597689991)) (node (lf 127005338443943) (lf 1080966176089964602) (lf 990902974870536240) (lf 127005338443943)) (node (lf 1630403) (lf 963865983540641836) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005126304) (lf 1004423674323501094) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 14027071629) (lf 3277107) (lf 7231925398996240449556) (lf 14027071629)) (node (lf 59927477755949) (lf 9297861658262689251352) (lf 7748515319844572790844) (lf 59927477755949)) (node (lf 51132458639373) (lf 8265006131814288850990) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960235) (lf 909834889686761540) (lf 16040960235) (lf 16040960235))) (node (node (lf 3825410069) (lf 3244397) (lf 7231925407792333471780) (lf 3825410069)) (node (lf 12416491669) (lf 9298122867041077215256) (lf 12416491669) (lf 12416491669)) (node (lf 51132995625029) (lf 8265096213702441074752) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896979) (lf 8117233999950018412552) (lf 7986896979) (lf 7986896979))) (node (node (lf 1319067) (lf 1008913529384468508) (lf 882798990016774186) (lf 1319067)) (node (lf 103916399648939) (lf 864783491727196200) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139083) (lf 860278797688422412) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 8707709954294892953608) (lf 16846250203) (lf 16846250203))))) (node (node (node (node (lf 155659) (lf 141304224653533) (lf 8707854069482969071624) (lf 155659)) (node (lf 6509830169) (lf 107215269134380) (lf 7453367404769078444074) (lf 6509830169)) (node (lf 68723839311917) (lf 7600878305864728363048) (lf 68723839311917) (lf 68723839311917)) (node (lf 51133398229021) (lf 860280997248581652) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 2885787659) (lf 3326221) (lf 9002857861673805905932) (lf 2885787659)) (node (lf 10920724719606218145800) (lf 117653516156963) (lf 7674728338052042227762) (lf 10920724719606218145800)) (node (lf 1035941177349128326) (lf 927847081589604396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925315) (lf 105015977410608) (lf 1925315) (lf 1925315))) (node (node (lf 14161436819) (lf 3227973) (lf 7305793440084505690132) (lf 14161436819)) (node (lf 1071961176664260774) (lf 981868287690637336) (lf 8117477227315245695044) (lf 1071961176664260774)) (node (lf 8781650092566125265038) (lf 8855301946572114755638) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630434348) (lf 990902981514461258) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10537361547) (lf 3219847) (lf 7674728330355460833316) (lf 10537361547)) (node (lf 93696104730989123407757334) (lf 963856087935975452) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319253) (lf 1008926169741606988) (lf 134704470319253) (lf 134704470319253)) (node (lf 1675407238955302996) (lf 7231871349203642138632) (lf 1675407238955302996) (lf 1675407238955302996)))) (node (node (node (lf 7158066364012550996100) (lf 1007679) (lf 6272631652368769122316) (lf 7158066364012550996100)) (node (lf 417827) (lf 864786796906020910) (lf 846777889042399280) (lf 417827)) (node (lf 516155) (lf 954855485617045544) (lf 516155) (lf 516155)) (node (lf 121510733455517) (lf 860278799299035172) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 24740957888523) (lf 3522847) (lf 8117504218126684389388) (lf 24740957888523)) (node (lf 58827831877675) (lf 981901277938794580) (lf 9002956961756329164850) (lf 58827831877675)) (node (lf 99740291233316286277107722) (lf 1080977167783411756) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443613413) (lf 1004410480989077554) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268876933) (lf 3457359) (lf 9003074038853966594068) (lf 10268876933)) (node (lf 1466419) (lf 7084387477402337886232) (lf 8707854103567829532742) (lf 1466419)) (node (lf 16175079633) (lf 864793388137316410) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 1062972122370768988) (lf 16175194343) (lf 16175194343))) (node (node (lf 85837127663781805736280084) (lf 89620398571544) (lf 882796790993518630) (lf 85837127663781805736280084)) (node (lf 11511056563710617518104) (lf 9297996768450533867548) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 135804116164807) (lf 9298167937122211463254) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023667) (lf 882780298319101960) (lf 2023667) (lf 2023667)))) (node (node (node (lf 10000375941) (lf 9445859000902036996286) (lf 6936741460621285212172) (lf 10000375941)) (node (lf 1368103) (lf 1080963977066709046) (lf 891820483057057840) (lf 1368103)) (node (lf 141300197728441) (lf 8265123222106065813544) (lf 141300197728441) (lf 141300197728441)) (node (lf 1843423) (lf 860280998456541222) (lf 1843423) (lf 1843423))) (node (node (lf 1171591) (lf 3309867) (lf 6936741465019331723284) (lf 1171591)) (node (lf 26941055131661) (lf 1135030262339436640) (lf 8707755016679445807160) (lf 26941055131661)) (node (lf 59928551710789) (lf 819750794793762862) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 1062954527768805432) (lf 15503777959) (lf 15503777959))) (node (node (lf 14429659287) (lf 3408225) (lf 7674611236765148987428) (lf 14429659287)) (node (lf 12416606373) (lf 1080947480969445400) (lf 12416606373) (lf 12416606373)) (node (lf 133605092909203) (lf 8855446063959214129210) (lf 133605092909203) (lf 133605092909203)) (node (lf 13577380161132188794928) (lf 9002641686692668473352) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 121508719730829) (lf 1080971123154092056) (lf 7231970444888118886438) (lf 121508719730829)) (node (lf 1515673) (lf 8855392004271011168284) (lf 1515673) (lf 1515673)) (node (lf 696345) (lf 1004410478170505224) (lf 696345) (lf 696345)) (node (lf 140753999134904) (lf 7305739390291907379208) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 11208351879) (lf 17248821441) (lf 7231925394598193938444) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 927847087293972544) (lf 1062963868517138480) (lf 6715398561535624495238)) (node (lf 5704884293) (lf 1135002771930857516) (lf 5704884293) (lf 5704884293)) (node (lf 942181) (lf 93464864096298) (lf 942181) (lf 942181))) (node (node (lf 114358739894408) (lf 3424567) (lf 7748434233061047418900) (lf 114358739894408)) (node (lf 59926403915789) (lf 7084306412609045069848) (lf 7453376421863937851452) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 954858784151928878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 945863686705791044) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094462601) (lf 3285391) (lf 8707664933691781955620) (lf 101715094462601)) (node (lf 16443220133) (lf 756690502258327580) (lf 16443220133) (lf 16443220133)) (node (lf 46734814781461) (lf 8855401031261475225664) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 6272631650169745866760) (lf 7718199347) (lf 7718199347))) (node (node (lf 1826977) (lf 1135014318951071772) (lf 1062942977795948586) (lf 1826977)) (node (lf 102816351084699) (lf 963862685005742120) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 860288693293219852) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 7674728314962298044424) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204357) (lf 139104664527037) (lf 6272559594774731063308) (lf 1204357)) (node (lf 12953329821) (lf 116559171977260) (lf 8707755008982864412714) (lf 12953329821)) (node (lf 12953559227) (lf 9297978760649094119464) (lf 12953559227) (lf 12953559227)) (node (lf 53332555767837) (lf 860290892853379092) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 5033517067) (lf 3277077) (lf 7748515293456293724172) (lf 5033517067)) (node (lf 101716168335497) (lf 123158389325900) (lf 9002893911361545863218) (lf 101716168335497)) (node (lf 581701) (lf 1008911876090232876) (lf 581701) (lf 581701)) (node (lf 8929278100447367282850) (lf 108864469516336) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10182728842672787832836) (lf 3260743) (lf 8117450179329202356244) (lf 10182728842672787832836)) (node (lf 26941189365801) (lf 6715398552731947221016) (lf 8707800059272789360708) (lf 26941189365801)) (node (lf 53331750412365) (lf 1080963973643862070) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 1098989372571549770) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14698111123) (lf 3473789) (lf 8707755005684329529380) (lf 14698111123)) (node (lf 135802102669479) (lf 1134992876326191132) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 8265096221399022469198) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 765686706665242632) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483101701) (lf 2105583) (lf 7231862344203410636812) (lf 2483101701)) (node (lf 1466531) (lf 927837191689322542) (lf 936849882931986480) (lf 1466531)) (node (lf 1564859) (lf 1134999473396219944) (lf 1564859) (lf 1564859)) (node (lf 139103322218653) (lf 860288694903832612) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 9887652997285959254020) (lf 3260709) (lf 8707854071681992327180) (lf 9887652997285959254020)) (node (lf 90068884532266470469812234) (lf 1080980471888609364) (lf 7305757431078695960632) (lf 90068884532266470469812234)) (node (lf 129206509461643) (lf 1080980466318344236) (lf 129206509461643) (lf 129206509461643)) (node (lf 15369543845) (lf 945860937054306354) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295474325) (lf 3227987) (lf 6936723459416915230756) (lf 14295474325)) (node (lf 11289920813158002606098) (lf 9297996766251510611992) (lf 9002956974950468698186) (lf 11289920813158002606098)) (node (lf 63228026200147) (lf 9298023806540972556346) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040943791) (lf 5460866824533992112136) (lf 16040943791) (lf 16040943791))) (node (node (lf 86322065875085) (lf 864780748853870616) (lf 990883183661023270) (lf 86322065875085)) (node (lf 12416639145) (lf 8855301932278463594524) (lf 12416639145) (lf 12416639145)) (node (lf 999917328870719638) (lf 105014501302310) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880279) (lf 945830694041813000) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221666949) (lf 8657969249) (lf 8117333081340843999244) (lf 13221666949)) (node (lf 56627600613383) (lf 102265520750650) (lf 990899676335603760) (lf 56627600613383)) (node (lf 1153027620231151776) (lf 9298167911833444024360) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843297) (lf 860290894061338662) (lf 1843297) (lf 1843297))) (node (node (lf 13892706443) (lf 3359023) (lf 846758097833033748) (lf 13892706443)) (node (lf 59926403964965) (lf 702645107706527768) (lf 8117504242315940200504) (lf 59926403964965)) (node (lf 59928551710733) (lf 7084387489496965791790) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974501) (lf 936853738470637628) (lf 1974501) (lf 1974501))) (node (node (lf 14429642887) (lf 3514795) (lf 846766893926055972) (lf 14429642887)) (node (lf 12685041813) (lf 8855364980474223640600) (lf 12685041813) (lf 12685041813)) (node (lf 8929188018558074372242) (lf 963875879145537600) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248952557) (lf 6567707497755597504520) (lf 17248952557) (lf 17248952557))) (node (node (lf 8117414157133615939724) (lf 837759151358033948) (lf 7674728331454972461094) (lf 8117414157133615939724)) (node (lf 12416524441) (lf 8265123215508996046876) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 945860934235734024) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615675) (lf 8707691939896383438856) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13356032135) (lf 3293443) (lf 6936804511016068513804) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 963877535526600768) (lf 1098999263142838320) (lf 8486322024707295297670)) (node (lf 125357547602052) (lf 927841584031383596) (lf 125357547602052) (lf 125357547602052)) (node (lf 942187) (lf 882810541734133802) (lf 942187) (lf 942187))) (node (node (lf 1204243) (lf 3506491) (lf 7453313349478921994260) (lf 1204243)) (node (lf 1433647) (lf 7895963151853741735960) (lf 7748542341442337062972) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 8265096203806836424750) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 1062957277017636932) (lf 15772246187) (lf 15772246187))) (node (node (lf 720660063086346376) (lf 3457393) (lf 7305739405685070168100) (lf 720660063086346376)) (node (lf 1098981675520901284) (lf 7822176177757792567324) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 6241820693) (lf 9298239982621621616704) (lf 6241820693) (lf 6241820693)) (node (lf 16443662515) (lf 6936714436824497684488) (lf 16443662515) (lf 16443662515))) (node (node (lf 1826971) (lf 864783498371137576) (lf 9002812842170206535722) (lf 1826971)) (node (lf 9224227824150620029098) (lf 1134999473395957800) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 1004411577950584844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 9002893888271801679880) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 1204359) (lf 9445872513900345131196) (lf 6936642381429482881036) (lf 1204359)) (node (lf 15100813465) (lf 123156241842220) (lf 828760191729549360) (lf 15100813465)) (node (lf 139100906021021) (lf 7600923341861002149928) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718556749) (lf 909832138022010900) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 13624254603) (lf 3424537) (lf 7453376395475658784780) (lf 13624254603)) (node (lf 12416524453) (lf 138551552344140) (lf 9002902918560800620594) (lf 12416524453)) (node (lf 581641) (lf 116553870311468) (lf 581641) (lf 581641)) (node (lf 7315693605) (lf 115461539381296) (lf 7315693605) (lf 7315693605))) (node (node (lf 10182981046451145187332) (lf 3244363) (lf 9002902902068126203924) (lf 10182981046451145187332)) (node (lf 62125695688745) (lf 8264925054926368129048) (lf 9002956971651933814852) (lf 62125695688745)) (node (lf 62128917192783) (lf 8855364996966898057270) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554573168874) (lf 1062972121565462608) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 8043618171440365453450) (lf 3383707) (lf 8707800041680603316260) (lf 8043618171440365453450)) (node (lf 9076653869361651925142) (lf 9297942725255005323292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 8855401042256591503444) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547861) (lf 7231889363602151653384) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630618117) (lf 2056431) (lf 8117306059743079727116) (lf 4630618117)) (node (lf 10773096719422698307588) (lf 981880387217866798) (lf 1098979471933243440) (lf 10773096719422698307588)) (node (lf 35738222010417) (lf 7896161319033439420456) (lf 35738222010417) (lf 35738222010417)) (node (lf 9298167940976811344028) (lf 891817740586237988) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 9887797121271134789636) (lf 3211559) (lf 6567779561946705330196) (lf 9887797121271134789636)) (node (lf 129205167022219) (lf 1080981571400237142) (lf 7305793459875714990136) (lf 129205167022219)) (node (lf 1053955576127045770) (lf 1080981565829988396) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1958119) (lf 1098983324385181746) (lf 1958119) (lf 1958119))) (node (node (lf 1677910023) (lf 3424599) (lf 8707610890496253411364) (lf 1677910023)) (node (lf 16308953267) (lf 8265006119719660945432) (lf 9003002015344788996178) (lf 16308953267)) (node (lf 102158438002440724053245970) (lf 1135009369000869946) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8855513644349823500462) (lf 6567671468958578475016) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 121508719730843) (lf 927848735823216664) (lf 7231925408891845099558) (lf 121508719730843)) (node (lf 101717107875993) (lf 963856087936237596) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510272597) (lf 1004392885984198664) (lf 6510272597) (lf 6510272597)) (node (lf 16577650871) (lf 6936777487219280986120) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617319431) (lf 17249050865) (lf 846753699786522636) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 963877535123947578) (lf 945864778902454320) (lf 88859811084653856798556166)) (node (lf 581699) (lf 864786790262095916) (lf 581699) (lf 581699)) (node (lf 123709890896033) (lf 909832139229970470) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 14026924173) (lf 3326257) (lf 990873288056373268) (lf 14026924173)) (node (lf 33538393350181) (lf 7822122132363240767512) (lf 8707854095871248138296) (lf 33538393350181)) (node (lf 59929625501773) (lf 864786791067549742) (lf 59929625501773) (lf 59929625501773)) (node (lf 1925227) (lf 1062954528037240892) (lf 1925227) (lf 1925227))) (node (node (lf 13745439023113) (lf 3260771) (lf 945846087204601892) (lf 13745439023113)) (node (lf 16443138197) (lf 8855392002071987912728) (lf 16443138197) (lf 16443138197)) (node (lf 6241820755) (lf 8265069192104676802624) (lf 6241820755) (lf 6241820755)) (node (lf 1153054011731837136) (lf 7305577260705321746440) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 270351) (lf 927848736091652124) (lf 8707800042780114944038) (lf 270351)) (node (lf 32439015923739) (lf 9298239962830412316700) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357895706) (lf 1098953083654496264) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 7453331357280361742344) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 9740061028098481635332) (lf 3358983) (lf 8117396131735627300876) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 1008913531800387648) (lf 7305739413381651562546) (lf 22542605918217)) (node (lf 6912860231) (lf 1135007169977434156) (lf 6912860231) (lf 6912860231)) (node (lf 1990885) (lf 945860936517435434) (lf 1990885) (lf 1990885))) (node (node (lf 10134659219) (lf 3350935) (lf 8707691946493453205524) (lf 10134659219)) (node (lf 61026049810471) (lf 783709901133545496) (lf 9002956967253887303740) (lf 61026049810471)) (node (lf 131405666967755) (lf 8855401021365870575662) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722712141) (lf 1004413780866187334) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 828750302635262088) (lf 3178869) (lf 9002839860469435924516) (lf 828750302635262088)) (node (lf 1098981675520786580) (lf 8855193845887406506012) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 64327672045637) (lf 963886874261880908) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 7674584199774221926408) (lf 16846315699) (lf 16846315699))) (node (node (lf 1564815) (lf 1080956280485314600) (lf 7674674290458467172394) (lf 1564815)) (node (lf 1548349) (lf 7600842277067709333544) (lf 1548349) (lf 1548349)) (node (lf 53332555817045) (lf 945860934504169484) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672121417788) (lf 9002902895471056437256) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))))) (node (node (node (node (node (lf 286725) (lf 139105067180253) (lf 9002947931467330224136) (lf 286725)) (node (lf 4362346525) (lf 100066497314860) (lf 7674692304856976687146) (lf 4362346525)) (node (lf 68723570860077) (lf 9297942731852075089960) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605909) (lf 1098983321835044876) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 11342651529) (lf 3244301) (lf 7674692288364302270476) (lf 11342651529)) (node (lf 26940786647049) (lf 113262784528460) (lf 9002857882564526833714) (lf 26940786647049)) (node (lf 127008023109831) (lf 1080966172666970156) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892547) (lf 105015306240048) (lf 1892547) (lf 1892547))) (node (node (lf 14161207443) (lf 3506497) (lf 7748479269057321205780) (lf 14161207443)) (node (lf 131403384971407) (lf 927825091356885016) (lf 9002902928456405270596) (lf 131403384971407)) (node (lf 8781650092566125297862) (lf 864791189114060854) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68726792233005) (lf 1062972120894373958) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6107144219) (lf 3252619) (lf 8707709969688055742500) (lf 6107144219)) (node (lf 65424633258023) (lf 85767007600668) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 981902372551442508) (lf 134705007206611) (lf 134705007206611)) (node (lf 1675407238955417684) (lf 747672308155727880) (lf 1675407238955417684) (lf 1675407238955417684)))) (node (node (node (lf 1597579) (lf 1056891) (lf 8707529812508821061644) (lf 1597579)) (node (lf 303139) (lf 138549404860460) (lf 945853783786012720) (lf 303139)) (node (lf 1135012671898730652) (lf 8855301938875533361192) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103322218715) (lf 1062954525352886292) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 13624500363) (lf 3359007) (lf 8117477196528920117260) (lf 13624500363)) (node (lf 32438747504683) (lf 1135020366734786638) (lf 7748569357542543196210) (lf 32438747504683)) (node (lf 1663051) (lf 954876376337989676) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 860288695843356722) (lf 2007269) (lf 2007269))) (node (node (lf 14295408787) (lf 3490125) (lf 8707809040083765051412) (lf 14295408787)) (node (lf 62126769446953) (lf 7896026202248525037592) (lf 8707773038774536716358) (lf 62126769446953)) (node (lf 132506252353743) (lf 8855446061760190873654) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584210991) (lf 1098993770618060882) (lf 7584210991) (lf 7584210991))) (node (node (lf 51129237020685) (lf 95668450910254) (lf 801731996492890150) (lf 51129237020685)) (node (lf 35737953558553) (lf 7822257242551085383708) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839151127) (lf 9298167936022699835476) (lf 5839151127) (lf 5839151127)) (node (lf 16980549845) (lf 801715503818473480) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 10000343173) (lf 2023615) (lf 8707610877302113878028) (lf 10000343173)) (node (lf 11342749829) (lf 107214598144054) (lf 945859281344233520) (lf 11342749829)) (node (lf 96718788228421268288176160) (lf 8265105207707556298792) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 778331) (lf 1004423674189283364) (lf 778331) (lf 778331))) (node (node (lf 3154239495) (lf 3195179) (lf 6789149498030877360148) (lf 3154239495)) (node (lf 8633913991695749628042) (lf 1135026965952036954) (lf 8707746009480191049784) (lf 8633913991695749628042)) (node (lf 59928820162635) (lf 1135030259721961516) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911015) (lf 936853738202202168) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268893331) (lf 3539291) (lf 6936741473815424745508) (lf 10268893331)) (node (lf 133603213598867) (lf 963853888912982040) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211795902611) (lf 8265105217603160948794) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577312605488510795824) (lf 7748263089678137262088) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 103914386137229) (lf 1008895936929988632) (lf 8117396146029278461990) (lf 103914386137229)) (node (lf 1581241) (lf 7896161312436369653788) (lf 1581241) (lf 1581241)) (node (lf 712729) (lf 860288693024784392) (lf 712729) (lf 712729)) (node (lf 17248985273) (lf 9002812823478508863496) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 10134560903) (lf 2105537) (lf 990868890009862156) (lf 10134560903)) (node (lf 100616656707719) (lf 1135009371618508858) (lf 1062960569982206000) (lf 100616656707719)) (node (lf 1663171) (lf 981880382318559276) (lf 1663171) (lf 1663171)) (node (lf 1153045214564843680) (lf 1062954526560845862) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 14027071625) (lf 3309875) (lf 7305712375291212873748) (lf 14027071625)) (node (lf 59926672416781) (lf 756688303235072024) (lf 8117450201319434911804) (lf 59926672416781)) (node (lf 59928551661581) (lf 8855301942174068244526) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 1004413780731969604) (lf 16846266603) (lf 16846266603))) (node (node (lf 3825410057) (lf 3260781) (lf 7305712384087305895972) (lf 3825410057)) (node (lf 16443187365) (lf 8855446045267516456984) (lf 16443187365) (lf 16443187365)) (node (lf 64327672045651) (lf 8855392024062220468288) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896947) (lf 8707529810309797806088) (lf 7986896947) (lf 7986896947))) (node (node (lf 1319063) (lf 1080953531236483100) (lf 891806189405732906) (lf 1319063)) (node (lf 103916399648923) (lf 92364077367336) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 860280996711710732) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 9002857859474782650376) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224653501) (lf 9003001974662858768392) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 10939367468) (lf 7674728333653995716650) (lf 6510092321)) (node (lf 68723839311901) (lf 7822239234749645635624) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605853) (lf 105013292957716) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 5033271307) (lf 3178773) (lf 7305793435686459179020) (lf 5033271307)) (node (lf 101716168335525) (lf 117660831105100) (lf 7748515314347014651954) (lf 101716168335525)) (node (lf 1035945575395639430) (lf 954868679756480556) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 103360468844592) (lf 1925283) (lf 1925283))) (node (node (lf 7748434236364146507923) (lf 3260741) (lf 7453367392674450538516) (lf 7748434236364146507923)) (node (lf 1071961176664260750) (lf 1008889885857513496) (lf 8707773037675025088580) (lf 1071961176664260750)) (node (lf 8781650092016033906830) (lf 9298023804341949300790) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824868412175078228012) (lf 1004423676739420234) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12550643867) (lf 3375485) (lf 8707745998485074772004) (lf 12550643867)) (node (lf 101717107957927) (lf 981870486713892892) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 1135026961187029068) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549875) (lf 8117315064743311228936) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1089541) (lf 115457138689183988937637950) (lf 738667307924226060) (lf 1089541)) (node (lf 1351843) (lf 878307492130979886) (lf 882806686598234160) (lf 1351843)) (node (lf 516151) (lf 963862685006004264) (lf 516151) (lf 516151)) (node (lf 139103053766813) (lf 860280998322323492) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 42333143932939) (lf 3178789) (lf 8707800028486463782924) (lf 42333143932939)) (node (lf 32438747488267) (lf 981901280086278228) (lf 9003001997752602951730) (lf 32438747488267)) (node (lf 99740291233317385788735498) (lf 963886874261880876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676933) (lf 891817741525762098) (lf 15906676933) (lf 15906676933))) (node (node (lf 14295441557) (lf 3490127) (lf 6272640672762163413028) (lf 14295441557)) (node (lf 32439284424723) (lf 837753098675372056) (lf 8117504252211544850506) (lf 32439284424723)) (node (lf 131956429430990) (lf 7822284280641524072506) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194319) (lf 1098999268176199772) (lf 16175194319) (lf 16175194319))) (node (node (lf 85837127663781805736280076) (lf 107212584615960) (lf 909818389160394790) (lf 85837127663781805736280076)) (node (lf 1405154423445192728) (lf 864776895462899740) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 118211661586583) (lf 8855446081551400173658) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023655) (lf 891787497708060680) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11074117765) (lf 8658067569) (lf 7231889365801174908940) (lf 11074117765)) (node (lf 30239724216359) (lf 1135007172595253302) (lf 909834881834975280) (lf 30239724216359)) (node (lf 869299194305118368) (lf 8855419032465845207080) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1827035) (lf 105014500917286) (lf 1827035) (lf 1827035))) (node (node (lf 1433743) (lf 3326251) (lf 7231889370199221420052) (lf 1433743)) (node (lf 59926672416811) (lf 1135030264486920288) (lf 7674755362948341383224) (lf 59926672416811)) (node (lf 42336231399437) (lf 7822239238048180518958) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974503) (lf 1098983324787834936) (lf 1974503) (lf 1974503))) (node (node (lf 12282159251) (lf 3440993) (lf 8707628904894762926116) (lf 12282159251)) (node (lf 12416606357) (lf 1134990677303197720) (lf 12416606357) (lf 12416606357)) (node (lf 133605361344659) (lf 9298167921729048674362) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175194349) (lf 6051198663690790535176) (lf 16175194349) (lf 16175194349))) (node (node (lf 6936696433977169445004) (lf 1135014318682636312) (lf 7305757421183091310630) (lf 6936696433977169445004)) (node (lf 106115288604825) (lf 9298113862040845713436) (lf 106115288604825) (lf 106115288604825)) (node (lf 794649) (lf 891817738707189768) (lf 794649) (lf 794649)) (node (lf 2056315) (lf 7453313342881852227592) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355835527) (lf 3162371) (lf 7305712370893166362636) (lf 13355835527)) (node (lf 8486322024707362447522) (lf 927848738507571264) (lf 1098992666072973360) (lf 8486322024707362447522)) (node (lf 97926681115943859833552900) (lf 837769590141796396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827459) (lf 860285396771553322) (lf 827459) (lf 827459))) (node (node (lf 114359947870348) (lf 3277113) (lf 9002812830075578630164) (lf 114359947870348)) (node (lf 59927477723149) (lf 756688305382555672) (lf 7748524327043827548220) (lf 59927477723149)) (node (lf 100344827939109294114897932) (lf 1080959575597350958) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 1004418178778546244) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520954912905) (lf 3375473) (lf 9002812838871671652388) (lf 88520954912905)) (node (lf 16443220117) (lf 6420223628153316507676) (lf 16443220117) (lf 16443220117)) (node (lf 64327135158293) (lf 8265123235300205346880) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 738665108900970504) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269911) (lf 92369915838504) (lf 1098971775351783466) (lf 1269911)) (node (lf 138001260109995) (lf 981877083783659560) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855771) (lf 860290892316508172) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732019261) (lf 7748515291257270468616) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 1335429) (lf 139104664395965) (lf 666609713886167052) (lf 1335429)) (node (lf 15100813469) (lf 116561319460908) (lf 8117504234619358806058) (lf 15100813469)) (node (lf 106115557187741) (lf 8264979106917989695528) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057741) (lf 882810540257738772) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 9597722763) (lf 3293461) (lf 8117450174931155845132) (lf 9597722763)) (node (lf 12416524455) (lf 131952334995532) (lf 7453376416366379712562) (lf 12416524455)) (node (lf 4765294601) (lf 1080969471201902636) (lf 4765294601) (lf 4765294601)) (node (lf 1876069) (lf 122608834625584) (lf 1876069) (lf 1876069))) (node (node (lf 10182981046451145187346) (lf 3293511) (lf 8707745989688981749780) (lf 10182981046451145187346)) (node (lf 35737416622125) (lf 7084333434206809341976) (lf 9002947964452679057476) (lf 35737416622125)) (node (lf 62127843434573) (lf 1135007169977614390) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135039063399416036) (lf 945870283775557712) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12550627467) (lf 3506557) (lf 7748542328248197529636) (lf 12550627467)) (node (lf 100617327796375) (lf 7084333436405832597532) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 8855392031758801862734) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549861) (lf 6567806576947399835656) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630585349) (lf 2105567) (lf 7305649320498383061004) (lf 4630585349)) (node (lf 1351717) (lf 954858789453594670) (lf 945857082320945200) (lf 1351717)) (node (lf 1564855) (lf 7822347321140702724136) (lf 1564855) (lf 1564855)) (node (lf 139103053717661) (lf 860290893927120932) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 9887797121270128132100) (lf 3309861) (lf 9003074034455920082956) (lf 9887797121270128132100)) (node (lf 102816082649227) (lf 1135023667417153620) (lf 7453331383668640809016) (lf 102816082649227)) (node (lf 129207314768011) (lf 1135023662652096556) (lf 129207314768011) (lf 129207314768011)) (node (lf 1892455) (lf 990896933328093234) (lf 1892455) (lf 1892455))) (node (node (lf 14295408773) (lf 3277139) (lf 7231871364596804927524) (lf 14295408773)) (node (lf 11289920815357025861650) (lf 864774696439644184) (lf 8707854105766852788298) (lf 11289920815357025861650)) (node (lf 50033483997203) (lf 927843783054819386) (lf 50033483997203) (lf 50033483997203)) (node (lf 16040911055) (lf 6051162634893771505672) (lf 16040911055) (lf 16040911055))) (node (node (lf 121506572230805) (lf 878307490654584856) (lf 1062940778772693030) (lf 121506572230805)) (node (lf 12416639129) (lf 9298023790048298139676) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951382) (lf 134153237332063) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880247) (lf 990866690986606600) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221798021) (lf 8657969217) (lf 8707628891700623392780) (lf 13221798021)) (node (lf 30239724199943) (lf 927843788759089210) (lf 1062957271447273520) (lf 30239724199943)) (node (lf 1153027620231119008) (lf 9298239969427482083368) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6510321745) (lf 882810541465698342) (lf 6510321745) (lf 6510321745))) (node (node (lf 11745222791) (lf 3457327) (lf 882786895388868628) (lf 11745222791)) (node (lf 33538124898317) (lf 6862891440528599253016) (lf 8707800052675719594040) (lf 33538124898317)) (node (lf 51132727140421) (lf 7822257252446690033710) (lf 51132727140421) (lf 51132727140421)) (node (lf 1876137) (lf 945860937725395004) (lf 1876137) (lf 1876137))) (node (node (lf 14429905047) (lf 3539297) (lf 882795691481890852) (lf 14429905047)) (node (lf 16443220147) (lf 7896161310237346398232) (lf 16443220147) (lf 16443220147)) (node (lf 8929206032956583854226) (lf 1008911876090331200) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175177937) (lf 6789068426640514777096) (lf 16175177937) (lf 16175177937))) (node (node (lf 8117414155484147122316) (lf 864780749122306076) (lf 8707745999584586399782) (lf 8117414155484147122316)) (node (lf 1531963) (lf 9298140883638609985564) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 1004423672310235144) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255135803) (lf 9002839845076273135624) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7231952416195958210572) (lf 7305658333200028598407)) (node (lf 1384489) (lf 981890282822516800) (lf 1099008059235991600) (lf 1384489)) (node (lf 1026937276495052932) (lf 954863182198259756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 106994141370981130044981282) (lf 1004411579963850794) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3422724115) (lf 3522875) (lf 7674674278363839266836) (lf 3422724115)) (node (lf 26941189349415) (lf 8264898033328603856920) (lf 8117477222917199183932) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 8855392014166615818286) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 1062972120760156228) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 828750302635278484) (lf 3482023) (lf 7453313358275015016484) (lf 828750302635278484)) (node (lf 1098981675520901268) (lf 7895963154052764991516) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 7852433477) (lf 954876376337989708) (lf 7852433477) (lf 7852433477)) (node (lf 16577880275) (lf 7231862342004387381256) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237135) (lf 92369916100648) (lf 6936804527508742930474) (lf 1237135)) (node (lf 9224227824150620029082) (lf 6715398561528040243240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 909832137485139980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 7453376393276635529224) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1335431) (lf 9445872513900345000124) (lf 7231790286609372577804) (lf 1335431)) (node (lf 1581217) (lf 123158389325868) (lf 846774590507466800) (lf 1581217)) (node (lf 12953559197) (lf 7822284270745919422504) (lf 12953559197) (lf 12953559197)) (node (lf 51132995575837) (lf 936853735786283028) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 11476787339) (lf 3375389) (lf 7748524300655548481548) (lf 11476787339)) (node (lf 11342749833) (lf 954876383787122766) (lf 7674755359649806499890) (lf 11342749833)) (node (lf 663621) (lf 117653516156972) (lf 663621) (lf 663621)) (node (lf 7852564549) (lf 120959097602096) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321931657363) (lf 3293515) (lf 8707773011286746021908) (lf 86321931657363)) (node (lf 62126769446959) (lf 8855220865286147522584) (lf 8707854102468317904964) (lf 62126769446959)) (node (lf 6510223437) (lf 8265096208204882935862) (lf 6510223437) (lf 6510223437)) (node (lf 138554371817700) (lf 1098992671106433104) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1286173) (lf 3441023) (lf 8707854084876131860516) (lf 1286173)) (node (lf 9076653869361651826838) (lf 7822239228152575868956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 9298122900026426048596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007269) (lf 7453250292487068925960) (lf 2007269) (lf 2007269)))) (node (node (node (lf 2483200005) (lf 2056415) (lf 8707601870102859120652) (lf 2483200005)) (node (lf 10773348923201055662114) (lf 1008901984982138926) (lf 882808885621522480) (lf 10773348923201055662114)) (node (lf 35738222010401) (lf 8043735271623384268840) (lf 35738222010401) (lf 35738222010401)) (node (lf 1135030266232520860) (lf 909832139095752740) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 10537246859) (lf 3326247) (lf 6789140490831622602772) (lf 10537246859)) (node (lf 837765199679471754) (lf 1135024766928781398) (lf 7453367412465659838520) (lf 837765199679471754)) (node (lf 1053962173196812426) (lf 1135024762163740716) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023655) (lf 860290895269298232) (lf 2023655) (lf 2023655))) (node (node (lf 3691192343) (lf 3359067) (lf 9002758795676143108132) (lf 3691192343)) (node (lf 12550824083) (lf 8855301930079440338968) (lf 9003074072938827055186) (lf 12550824083)) (node (lf 102158438020455122562727954) (lf 8265069188806141919290) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 6789032397843495747592) (lf 1974385) (lf 1974385))) (node (node (lf 88521223348365) (lf 954870333587488792) (lf 9002812839971183280166) (lf 88521223348365)) (node (lf 12416639145) (lf 981870486714155036) (lf 12416639145) (lf 12416639145)) (node (lf 712789) (lf 860278797419986952) (lf 712789) (lf 712789)) (node (lf 2023669) (lf 7231925392399170682888) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4764803079) (lf 17249050849) (lf 882782497342357516) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 981886984287633466) (lf 1062958370958917680) (lf 88859811120682653817520134)) (node (lf 614467) (lf 95662612267052) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 936853736994242598) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 14026924169) (lf 3162419) (lf 1062930883168043028) (lf 14026924169)) (node (lf 26941055082509) (lf 7895909108658213191704) (lf 7305793462074738245692) (lf 26941055082509)) (node (lf 51132727140365) (lf 7600923345159537033262) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742795) (lf 1098983325056270396) (lf 7315742795) (lf 7315742795))) (node (node (lf 1677910037) (lf 3309923) (lf 990882084149395492) (lf 1677910037)) (node (lf 12685090981) (lf 9298113859841822457880) (lf 12685090981) (lf 12685090981)) (node (lf 5704933445) (lf 8855365002464456196160) (lf 5704933445) (lf 5704933445)) (node (lf 1990771) (lf 7453151213295266594824) (lf 1990771) (lf 1990771))) (node (node (lf 221207) (lf 954870333855924252) (lf 9002947947960004640806) (lf 221207)) (node (lf 67623924949035) (lf 783718697226567720) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439179) (lf 1099000913752653832) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 7674692286165279014920) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10268778631) (lf 3408135) (lf 8707691942095406694412) (lf 10268778631)) (node (lf 31339370061863) (lf 1080969474624847936) (lf 9002839868166017318962) (lf 31339370061863)) (node (lf 5302181895) (lf 864793387331960876) (lf 5302181895) (lf 5302181895)) (node (lf 1876163) (lf 990896932791222314) (lf 1876163) (lf 1876163))) (node (node (lf 10403094675) (lf 3375425) (lf 7231970434992514236436) (lf 10403094675)) (node (lf 91277957943850287122169870) (lf 819738698689380376) (lf 8707854098070271393852) (lf 91277957943850287122169870)) (node (lf 114912858300559) (lf 8855446057362144362542) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722662989) (lf 936857586962661446) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1269787) (lf 3228021) (lf 7231970443788607258660) (lf 1269787)) (node (lf 1499191) (lf 9297915703657241051164) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 981901273039798348) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 8117306057544056471560) (lf 16309182643) (lf 16309182643))) (node (node (lf 1826959) (lf 1080956277062393896) (lf 8707691958588081111082) (lf 1826959)) (node (lf 35738222026797) (lf 7822203205952626606120) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555817037) (lf 990896930777956364) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852565098911132447113276) (lf 8117477194329896861704) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))))
set_option maxRecDepth 524288 in
private def p39217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206a2aac77f0aa9526623484630b39525e10e81768aab04342aa549588ce1bd434a43f7886a0fdaa49c1e503de05caa48c21d0cc52586370808d0cee0acc4b088cf91fa233aa47c1030aad5236a439488a9170d2401682b7032e0fe2a44c06904e5154632786510aa1521e36586c710990cd61168334a90b0b94177902ea90711a40818554a9031f7c1fb53e190ba4f82a3fc4690aa9220e4a4888290f708c4361826e8d731ae43b383870cee097c43d896087f310d41fc547d886a1f7c1fc547b8dea029c162431188720c42a3cc433042a113aa3ad47528ee4134167908aa8ef4d141659056a8eb412482e82d920d14d76171935ca8e70c34a38c7390e6a1a52a37c22b011a0ad222bc86d08ad51b6a36946f212e133485a546fa8da51bc2659098a8df1344a36d0a9214e138c848546b89be136c264930ca8d3434c0b18fa8a8cf213c3fd5465829a16daa31c4350ee21dd41fd546189a6133c98f545f807a516aa2ec22b012a0ad2a2dc69b08dd24464a48910a8b307940f7817aa8af03e401f856f276651569d68118912f252444b54539226226647e8898a8a3015c125544f8d061a143f5536f8d9a4dbaa26c6a50d86502a285c64d0a520344285544b886621b41118452a89321b41118454a88f26444c98970a88b033c0775443884651064308454888f2144215820f081a111aa1fc7270e061d22a1ec853088950ee10f8454a8731a643f9870ea86f1a74370822b011a4efc1599435918a22baa19c6ab0d4a463aa18c8df111d50bea05885b109950b611094088ccf21b4333542b8f861f2c426542982c615ec08c5427812a0aca46fc98b11bd03ce07987030e0a364a079cca10e02331a076c0f303d203b2333c64d0446199a075c0d101d544de1438281226d50968ab827d235905f634a878f0e2d05e60bc81e702f9508e0868558871710bc1c554218b7a17145a2541f8d56092a9f4c42b27d15076232806f01b21242a0dc5bd0b8a2d7aa0cc6ab282f013c1255415813a12eaa09c6510e4200b40c5820091ab267446a5411a17609f4862540f929a22864c988a0a81b05340bd5389a71224a2a05c7db0fb21a52a04c0cf01e1501e376873c849708bc1254271846209c2a02c09d09794dbe118936ea80710cc43383bb08ad4feea01931527f64c22a01d403099e13348575403a662139c85154018de212f425c80250fc21a529ffc43308ad4ff60c385dca7f713542669092a7f31c9c1278300a727194c06c9392a7ef027425f53f590b621343ec86f10d294fce9f9931509ca42ba9f9c4e309d2424a9f8d0ad2676139c98953ef8d4a1ba438d53ed8c8a083c9f4865927d7241c4a9c95512a54fa61078448a7cf013407f802ca7cb1f5c0c483e0a7c710d43f393e18e5621329efc64d0c66198a9eec64f086a1fa4426447580aa11d20ecc0cf043e03a20ebc1d703ca07629e6c677279a1c3a9edc58301ee046a683c3ab0752341a4c6c21902f522c64588881931a22029ecc7310eb9090e11388af04854f5e3ef884ca7ab089c12153d392ca22ca9e8c8190e394f3e33f867909194f364b1898b12b14efe113803b277d4f2e36f870aa793089c1688244a78f1b8416d870aa78b08440bb53c387d20802486c90d12cb261c4b253c18fe61e2a439c87313021e2a9dfc2ed04894ef63de81570739246e48d898b115d4eee013801308e905be0b7816b04014ee634f80410b0611ba9dbc7550e9e21329dac56f01f2046a9d9c6a104894ec63de81570b6d4ebe08d93ad916a22564b68894a757246c4c58884a7531efc3e2884ca74f014423a53a58e5e1d729d1c1e903ce0c44421839ea7431cc4188539f8fba17d29ced39d05c20b7c7a5539d9e6e0b9c7c0539b8c9a199a9ccc46727311c463618297072601c4139470d8e2219ac38653998dea029c25e539786da0d4c87740ff81fe03f4100539588c61abc23a53938e76142a9c8c4390e760c429c7c46309f611d433d84bca71b10e418748258ca61cec2874823904620c441248bf8ca6142a43dc87b117d245e4a48916a71720bc3a5899b271326744b748e59316246a003c007000a2392492c977124916562318594918b262c462538789a249529c2c14d040124de439893691cb0f643b1833691c321cc47248bd917a26344705383931a22f22cac6b30b2a11da9c0c4630d5211d2185c4390615247e231847490ef21dc48f537f917a2634463537d8d561aa481a48bb931622ea9bdc8e31193261c4645379842603040e8472182a20554016471d8e4219ec38e537782a6053c01653758292051c0164455886611529b9c7dd032217d29b8c6a50eb94dbe03a8272a6db23c44ce898ea6d710ac2235369810202140165367a6ca412417691eca6cb0b8416f82c920ad4d8e817916105b645029b0c23106060afa820d1a122c60b9c820535f85da0b84835535d85ce0b34905535b8aba15c4961535983ce07bc0ea5357831a064425f5355a6aa4b4c27392bea6ab135426792c6a6a3119c231935125f24d4e27392e0a6a3135426792e8a69f07a40f881d48483089c120434584621a141a282749af31484292851b1af14d36036807104014d2e0288476a693157c2b89124a68f4d1c9a48031006a404a9a4d3471e9e00ec79a5347806600e401f8f36a68b0bbc17282d920914d0e16c82e505d645029a0c20f0889) (ReplayFast.packedGroup 6 0x20a43a35505840e540e42b936aaa0319442a19372a9ff033c9c654fd8c6a5382a7dc85926d553e63d1881aa94b033ca5254f790b24dac9f5d3eb0cb153d60a58176a9e725d43a554f1830a06baa77c04529db027406154eb89b2417aa74c72508f613e2a73c90912f5539611086629137228444d54e384424e6aa70c2170cc5537e0f083e2a9831964a5bc95312f15296398938ca93b1cec9c6548d8e520c02a45c6c3291152163548470a8ef1f4c2ed5447a88e1ff2a39c7fd12da253222bc43308ad019603280670401518643a88a692bb078c4ae545f8e5e1432a2dc7d31311515e8ab869f22c5513679d8fb905b63e52a1fc731061923de47b8956a87b23c41f054379f721a6c7d654298ff61a643fe5427846a522a9fac46727e90c2621c830892c308ac4b0417d8d5a05f2187c231061d1ae611486b8a84b10e4a395401846252329fec23129814fe6a59949ca7e70b8ca3b5137a26e50929f8c03328514fb6427943ea7c30c749fc53db88564fb29e4d3f327e14ece32694b6a747193ca52539789aa51829a0c4e728bd268e3ed93e093430baca42499f846251324cec42b2879266e11394569327116ca2d499185da50da4c5c6e3284d262632393fc930f07ac9d14981807e4eca4bbc6a1279125562339400929301049ed494586d64e5a199c22d066508f6113823c889310ac22442ff88620bfa158c22b05610ad611582b4856708ac15944af88be12ba32cc6450cb10e36217838c84bf08a412f425b8452096a12ec22904b90c0621883008957117c2554389885e0e2211fc227047d09161138244866f08b419b490b88564d02222c42b0889110e2158442888310ac220446f88b611ba29ec4610a79121622e84848a73118429c454188c2150229dc4610a75176632385d88bbb191c2ee44f78c9613da2ebc6470bad21fe485887e9213242c48448f7921623da0f1c95503c5228e4aa88a2924f2554493492f92aa24ba47ec9551289003e47e800e91bb23f446e48b991fa22e2446c8fd111923a647e88e890eb252443a488b9292222a49cc949127125d64bb8974925b25dc49648d792ee235a469c97711a524f64c4893c92db264c4c8494193262502491c993124523ce4c988f291a3264c4684959933a256243ec99d10f921e64ce8878927f267449f4929933a24a2478c99d11e123ae4ce88ea92bf25b44c048fb92da23ea477c96d11dd24764c3891c91b7261c46d4887930e221a455c98b115521be4c5886e9267262c499482f934220ba4aec9a3105d256e4cf882e92b3266c417467792ba19da456c95b0ced22ae4ac8676914f257c33b41e39156078a43fc8ad03c521f645381e280c721fc031487990fa018a007c879001d21d643a800e90e321c4007486f90de003aa6ec0550b2211da1f0c42d07c10f8e21683e28bb7191c2ed45ab8c9216aa27ac64b09e913e632584f8895b117c256453f88c214fa9a4c579269152b614994ac9ecb10d47b2539f8c9e4e7a22bc22308ad52463269490a91308c4a44534b88c64d2aa32c65128c952561199494a90310d4a40548f88d2523aa19c6a928654fa642c93e8a8bb1b8ca2e5445843e5112a0ac4672829508e3bf9422a7ef119c9fb53b988b64ee29dfc69d277d4f7e10b93dea9b701ac9e753e5885a4f92a02c467280911d62318474a74f118c9d353a188724e829b9c62f26e50c3621c830c862710e4189450f8ca6143a15fc233057d0b0e11982c2858308cc16045f18c9e17c2239c46308e511de231847688e3118c23844c188ce130225dc467097512e623384b88a13194c28445078ca6141a286c6530a190e6e21b839a873f10dc1cf43a1886e0e821fdc43507f50fd621a83f487e710d41f94273846209ca137c23104dd09d61188274858b08cc1625361813e4d822acc4690ab1154e234855284db08c4136448f88ca123a2ddc6510b7516e632885b88b6f19442db4399886e0e621cec43707390d2611a8348858f08cc163449188ca1242246c4650919122623284888917119424544bd88ce12f225fc467097d155e23485568b6719442d945b58ca216d2228c43308a1114e2198452889f10cc22746638c9a198a2fcc64f0bf117d632785f48be7193c2f945f78c9e17da9abc46726ad198632686608cbf193432f46658c9a1992a5fc465297d53661e094b8a9af1ac4a0b455188d21542a3dc23328f5510e10a9442a76319449d853bd886e4ef2a6ac05127011c4611887108b2b01542ca54d381ee0cd4a18811aa9a303c40368270a99f25f43c4489d93122272187c26d04e61b1c18748a99152078a461c989118523b64c488eca99b01b410054cba98e1e22a64c21901e1531e48889829183235446054c5842a1152a61c8971305530603694bb04e10c264268309040152fe03a86cd092152f611a87df0fb20d22a5dc0d701a600b2a5cc4370f66052c1ce54b78c62198aa5ad0dd2492069483354b38ac215ec2bb9112a9631f74317881e8aab11a42aa54af8872033c9d054ad845e1b0ca0f801104e552ae1038401295306140d654a78ade4c62a52c19901960802a51c20912ae06b4452c90b1149528610c81729ecb1f7c1fa4f49a9423d240d481ab1e693d267b281a51e9152867ac8f41034e3f8aa4fc4cd09ce42aaa28c6b528a1527688c856326394cf689593210ada4cf2a4dc8331076)) (q (ReplayFast.packedGroup 6 0x5a4629580f0ad1f10d42198c7f2d32597ab46c43508665a3c02796991c9a507c727829f2d1a5a74705835906d6394472a83d9059631fab46d68f009e507c14f8dbf1c9e5a34729843d1caa0d4c1b5836d2d2239447058e6900665a5cb415693ad263952b4dc435087210ccb4d569d82225a3cb4c8e4d2d1a394c0fc843503d610e42198dbf02e60584b4dcb2d162e0a9c5815699886a10e4b39569186da39a41b5857b1c151ad602b86b508ed5a3eb48968ead2f0db4734869f1cae5a5602b9380ad230db4b469668ad1f379472a968f2d1a394c0f581f308665a4470581cf034a2e14b49c43d1c9d5a4602981fd03d6507c14f80e8ad1f0bbc16b968aad1b07f40f5835f06ce0d341b28e551cd2394470596891bca5a3472b9451053603a2b46c1a50ec603dc22d85831292223c44a88df121e0cdc9a083d92d17399cb438e4cad130a74a0c5687886a10e4aaa56838ec603dcb419685874e59f2b3fc76301ee59fcb41c3352d03237ca67567f875259f608c94c30f11537627394dd1cad59ee04383d5131959e621a84390dba1b7c16380a71cb959de1ec86e128dd59d644388b2ace7026c15f5671807e0464b37d3ad27a9595e35481f903d6595ab36c6c1091d59ae3b680fb0a7959a641c88470f99599e12296658f12598e4af88b4acc3399c1768de4acbf0f64726565d8096247ab2dc7630f1159661438e4eacaf11dcacd805502e559561e69653825e05dab28c4370872593e034826cab17149cac5545f8a56517a216c42d0faa2562b26c8eb11fd592eaa18240ac9308cc118830caad31df4ab456478faa1ff2b22c03f0479590e43482210a5a1992b20c835273558fe110852d2b1558f63758716aadb0324ab6563b8436113ab1cc8b127a958de0cd87e90be958d642d87990f9958ce43287ccac63032c066802cac5f18ccb16c86529c158ae0c6818b2c53020c03f802cac4f02bc0c181aeac4b06143ea83e0ac4717fc2548515265d58863d581450719584e10f83d187a2584aaadc411054e556ab0fc4110812321ab0ec61b035d586e8c38fe5050e492ab0cc6231331585e10f9615878e584e43393fe933310244cc56118d8609caae0c4092b81583e9bb802d06760e72b06c33f07ed582e39085b8a7cf026c11993e6ac13026c06156079faa058c87e5601ac0203cc6625605ac0a416c1709030ac0b0bb41739152ac0741fc16f917aac0303cc6d987071b2157fe3818800abfb055c2dd55fb8fa651caafcd46d272e4c342739336820f042c0838200abef1c045fa4bd78c2e18642ff8bd6abeb2c4c3808b10abd757ac3828b6aabe7150c2d955f1abe2185c30d8adaabe32d3c30c8ae4abdf143c29755ed826a073aaf5c7070e062d32af4c6170c3218445e755e78026006c0444d4b8faa1f4c6a555e588425102af1c0110036030aaf0c18f0832073aaefc2170c661982aeec435031e0802aedc18f07f1576641887e30fce4dc434a559985861cccacc55d78e76036428655d585a638c2adad15520ba0b4c8f1551f828a56d2a7dc3ff054e547a1f1c2a707fe1f5c0c494fb07c623cc48055d38136574637582c2ab9f083ca7d55cd87c656ac0d755cb8a8616daae4c05d04bd56e639d95b890db21b433155c78de60b12ae2c7d30ff9570ead581acab831c044cc55bf925a2542adec1570b7151ce4289472ab7711a423385f2ab73036418855b7831e074aadac7ab071556ce9c9947b293956c643f8930ab5f065410055ad914a06baad5c8a311e926660c287d5133206baad4c261062207dc1cf55a7895a13daad2c5432761527606c949cab4722344895557842e555aab5c4352ad55686023959f80ca00b2acec1f101e1566e0258472ab331bd445f55978d92123aa7bc20f29ed5656110885f2735564e8a682eb243156464a0894cab1f4dac0d7958d9146241aa89c85f2a25562e434939aab131f5c4c4558790d650eaa7ec85f29f956160c5818d26d1560e0609412aab30614aac558183160634016557f83260802abec14d0b7155662049558a883087ca20557b928224aaabcc70f2aef22344b55067a0ce417c2659062aaeb0a9c8f15573899e495aab8c7b5109955be254956d8e5213daab5c7e307ee55a63bc884caacf559c27284d3249d559e92a84cf24c955963ee86271041558e0c28401035d5586207885326d5557e30d88510cb1557641e83f8aab70614aacc7d507c5555e4348664aaab1bac160555385be414a9c2c65127095546429954fa6d61ff4aa6c96d1201552e094811f005955260288472aa4b215ca925547810e05e2aa2c30b06221cd416255439172244aaa0c1f702e554fe3138662aa7b1f5c25485dcaa774ddc1cf5539819213e2a9bc5110cbd54d63f485f8aa6717e42fb85430c8554c6043952f843203a2a96d03b20a60b2483255298fc654a2a95c0cd01e154a60c9834707f5549e393831f2a4b5414a91d4e70e91537e380884f0c46061c3e984a90ffa537c2ee48a9914222a24ccc7fd114b22944cc552185da414aa8fc1890fae0f8aa8ec14b073d546e0348270aa33214430b870728e751cc32c55178d8609c2a8ac6af08e1544e10b86350cc9544610b939aaa1f06442fb550d8e4a13daa85c6cd091d54260c3860f2a0f1f4c2ee54df91fa265a9f6c7d527da1c9c153896f11aa23c4a6f82fe8e9b044c0d647478e9a) (q (ReplayFast.packedGroup 6 0x3c9e2bb855f1e4d5b466ed80e31e3d5b3e73a96cd85ee3a42b65c43508721bac16356c985da09029e9c023069108fe11f93d30e15394e17082d51cd50f8e18b83e29c9b25a44458e669b9f0e9c62c4115822a394c6e78e4c806f010c01b8dba9dc3071c0614e4d886e10e443d82991c9a3b8424e8dcaad8703e421a84372d520d243ba8f269c6703dc07c8e332d52390ab5fc16700f95aee35296b58eae1c6a6e7c437087221ec14c8e4d094612546e756af886e10e443d8297053239347608dc7092e3b0ab56c0110495382e21a843708720b0470582bead431a0c38b5693839604e2b46c37d2cbe0dd2b45c6790d061c6ab2fc435086e59660808348a9bb1ba4a024e69921e1d8cb4742c781360b1a733c08d016d398e21a84391cbf1bd405382c69ca71aa4729424390de090a72ec6830979394e08a8e53123d396e49b89149caf1a849ea4e558c9603240f14e53886e10e400886c304e9393621b84391c5b1b3403a82749c171a0c00d82748e131ba49fb4115822a395c3848e0b1bcb1aa423a4dbf8d5e11d208ace4d1cc604542658e5d09ca37942718e670dd2135c72f940509f6396c07184971b7d04567268e630e12382c08a8e2d0afa394a716d68d1c5a010c35187091c1611bc489890f1172257c122968b1caa0dbcb508e689c9b393472f94dd093e395aa6ec7090b22382a730d58d035939363848e0b0b22395c72684951cb539363848e0b0b22395c726806b094636fa726c7091c16164472b81151c9a15dc729ce6906d20dbcb498e529c9b1b0424684fb1cba1c247058e4d2d1a38b42c88e5700861a8c12288b7122211bc26784a32d863792728c4fb2731164602a859108e51dae02a84728e131c243b596ba9c9f177c9fb4db580d6123a3b5c7090ab615e472b87678d6611c2384d6af2d1a38b401f8e4f1cc6537445b88b5112e257c08c96592d4239a4b5a96bf2d5e393c73194dd115e237c45a895f2d1a38b401f88b7112e046c08c96592d4239a4b568e672cbe22cc4b28e4d022a36d421a842908721004207870910ae5b2472983511ca20ccc3b6876b0ece04fc730838d0b0e23b466b872712b55b26b578e4f1cc65374b468e2d007e5b1e45b96c5912e5b02b5fd6af1c9e398ca6e88af11be22d44af968d1c5a00fc45b889702360464b2c96a11cd25ab4733965f1166259472681152d7e395420081a5081e0cdc6f2870f1ca25ac41a88e571ca613640b08e5f2d87038c6df56bf822a0d8c1ab8e531ca20e9c19a56a1ad421e22b56d68d1c5a00fcb578e4f1cc6537445b88970232046c45788df022a10d440981651ca60d8c1a88e551ca2100420783371a8a1db42c38e60acb35a34716803f2d5e393c73194dd116e225c08c86970d46395cb2e96aca9bb3934b468e2d007e091434b86a31cae5974b2c4e4dad1a38b421a84332d16537472a8e4d05aa0b4c7338de52d6f2064b4fc1cd084d393eb468e2d007e0454113969f1cd21a84b5b8e4f13015adeb4f8e692d425a3471686a12d5e00fc45b88b5112e257cb5f569fad5e5a34716803f2d6e36fcb2c88b7112e046c08c81a902c25b0ab2ccdbf2d1a38b4b4f96592c895b0e72a83631ca55adeb468e2d007e0454b618e570d465adc45b82451c9f4f541908e4ead6f5a3471686a32d5e00fc44b8911023611bc0d484e31caa399c40a96b6ad871accb2e56c182ca0462b5fc11b0f161fb4b5b56bd839a10d42198817084d5aee2bd8e68ad73067cb59c7ed084d5ac635996b0ad57102463f569fad1a5a7c7164115ad1a38b408a969fa9ba5a7ab30c1612d355376b468e2d2d325a1cb304115a9ba5abcb468e2d007e044421981150cda1a8c350869d1cae39a473396ab2d66046c44789332d725af45d887a72d755af60f581f303a24e560289394ad77398c41c81eb08662ec45db858b0cc639845d986010a7d5ae6219858f191d5aceb468e2d022a1a8473486a31cae1a5ca6e96b32d6e398c2c78470ad6f067c21a84330352109c72a56b3ad1a38b434e8e670d425acc73456abad560452b59c813102a398c0d48e54ad57156cb468e2d0d46395c34b8470822b5accb558e690d4e5a3471694dd007e091445a88ef116e225cb57855b0af2395cb5c811526965adab5cc55b02c615e46df959b1cad5ade6f2855b29ba5a347168113034a39541b18e530af2395c1d882892b3636fab59d6ab2d6639a2b5ace5506c6059472956b38f4210cc64756b18b1e4d2ab50c7632d423942b57c0f901ee3984b548e50ad575a3471694dd007e091445a895f2d5639443b1857b0f115ab60b18dbead575a3471694dd007e091445a895f2d425aa4730856f0f115aa621a84372d4f04343bf8348ad4b1ba438b56a38d525972b50c435086e1d7c3b08349021a3982a6ed4dd1c155a7e72682c91c9d5376a6e836f06c259a2b47c95f0f115376a6e8e512cf30d741a79668acbf1b84b3c8e4ca9bb597c7338e552d16210441c843329ba0da4734881d0fe63262a6ece4f2d1a38b4b2f8e670d3a3954b458e53050a08fc45788c52d1e597c7338e552d165a3471684350866379401d967718fe5374726565facbe3952b4ec23d2d2f59d405b565fad1610d42198c7f2d0e597ab45d68d1c5a0bac168968aa9bb5a34716869d277e59e445b88b311162594a6e80bd08121c3aa6ec4e909ce398c72b86a929b9) (ReplayFast.packedGroup 6 0x17442ef939b0b6e390475786c10655390607b81191c6605947644e3f822a10dc21c8eb71d960e0466782f71d3d38ce3b6853e9c5f133436f870e9bfb0aa46fe4e15ad3239d2704c381075d37f61b987c906f537be00683369bcf1ab46f1c6e90e3d322608a93d5048a09e416896991cd523e612284cd11bb22dc488846e8f0b38e46f1849f094639040718dba8cdf237c47c459f881e3222195c4fb09110ca612d82c78ce60cd2154c32b0552378c1638e4b06a20d5c71a8e372d3238bc7908e30858f0cacb5482a90cde378c71c82c72cbe382421a84370692005407a80231c8615ac3b08789008215ac4c188970236067c06142c7ad52390c2b587610d1619f41638e2f0f0a39241948de70f1625f4499853f0ba24fdc71f80950dc6174c2cf8e450e3e206446e8e369bcf1a2c33e87ed0e3d0ca6b548e331c120d3c1aa8e351c6e1a2c1638e2f1c8615ac3b088dd06521e2246ec2cb1c610ca64c288dd058e38bc08a8e3104fe0ca22cfc8c5058e38bc2cf81148f0b1a2c1638e2f2d52390c2b58761022a1b843c2800d1c6638241aa8e370fe60b643c5897d118a167e2cf82b28f0b1a2c1638e2f0dc25aa4721856b0ec237bc70483551c6e1fcc16c878b0f0a25fc49c89650a7e379ca1c4def8d165aa4721856b0ec237bc4c1878b0fda37f26f7c7611bdd37f621a84330fe61fc471b969f1c891e164c187849bdf15b449c89110a7e4ee46f3c5d1099a4fdc71f459f85ee38c2154c2a906b219bcb54811504520d4c1a6859f1bce3b047098ec91bda3afc22d85830ec203e4b4c93c11ce225f44c186e1126622ac488853d0d6e1aec9dc85a31d86136426684891d8e13ec7624de78b3e0d4c154835b06b219bcb548de71be23b44b4c96791ce9379e6f38de11c2a5a647068f211c1d379e41c86f9108220746f38e7901f2160c0208dfd1bdd39e621996991cf239cc73587f3087a0b9464c4e7981f21d842c18041022a10e42198e791d1a0b3c17b8e7b2d0a317273dc4370872316273cc0f90b0601046fed3c12d8a260a6f3cdfd1dae5a6474e8f211cf9167e1a6835306b6381c76f8ecf2d32167c74242a986b60cac1548f248b3f3c8475242a9ad1a0aa4701834d1d9a0d4c76e96991d063c8475142a98cde0aa42cf834d1bd9370645d825c8b3f0d4c6f796871bce3c846f442a9ad0e5aa4a6b835906a60d341548e0d1cfa39c4020858301f2167c08c8161053e37022cfc0f90ec2160c4478895112e24cc48789830a7e4ee43c585d10fda1c2438e8e790eae130c73d42a98f06045421a843908660aa47098ebf0b063a2416582f718c6317462d859f08061004636863717010aa6a6b82a91c2a3b5c02085830ec203e47468e15022a07e40f5843708720bdc14f81731b920584b4d968516290aa6a6b845b1e42383c74e80410b061d8407c829f1c1e045411481f903d610dc21c81731b8601740b081192d36223cb42886f15fe0aa458a568d9dea5a1c73a8353069a3b4476096799d223c8608a8439086638f2337c32b022a10e4219866f0d3e1a6471c8ef506a60d34b438e911da23b0471e8e748cdf0cacb548435086e3c8434d8f250eea0d241ad835d01ea390c3378e089e4b045421c84331c963ccc1a9834d2d0e3b7c7678ea51d0a38f616596d48cdf15b4020869b0cda19bc08a8229086a10dc3ba8351069200741ad8de31c9238d4b658e2f2d82223c499853d0a7e168c2e887091c7e025443780612cda38f2790ce3906b63be2195d6a9022a0cac35186a10d3a37c47768ef91dea0d441ab835d2d963b047688e171cea09ec01f8f2105a2591445b88971e2f158cb604db984f237a2633c5c70a79236e237890d0e150cae19580432cf208dcb548115086a10cc6dc827b1e2e38846f088db1c5215ac3b093d5116e22d4707891112be11bc3c587ed1e4a109c08a884103e610e40e696990bea388c706860b05ee0b246334f2587460df246dd6a91c42045413d804306ae4f5470a88b71166244446d855f08de383c16e83291c1a398cb658e1d099a389a78bc1151b7209ec1958043046e4f5445b88b5112e220c488895f2dae5b6478b85791e420454021827b2d8e4f52790c0f52d853c5eb54858327723c5c6ea87610f113c5e2c180e31e2e1d7c3c44f178f060e8cb468f170b065aca78bc5832d5210d421b93b502363c5c07a84d909ae0d247928f210d1619f4b6dc8190e3d5ace21a8433033e5acc3c656d9822a010c13d93d5116e225cb548dfd01f215b4b604db98656010cb3c96a92db236e46fe8de11bda5b741a88e069b73010cb548db92db65b7cb7096dd09463752b70c3510946376ab6fc4a31b8d5b6e6dc80e32db6127c76356dbad520d440fc883903d6211c15085b70b3a4e6cb6d56dd8e824f52b6dc579187a170c6204db9894636e4071849f1c3d5b6608a82791c1e045413c8de9022a09e4b6c8ea506a23a22b6cc11504f2010cb5496d9048a1d0474e56d9822a09e4b4c8e6b1d120b441a58e8c865759e4b5481151be23bb470b803f06561d049ea8ee984f23a423a0c7610ade5992195c03f022a3be41a883571d823b4413d93d5116e22cc44188db2dae372c0718e911dd210f419582dd1dea0ca4b658e7486570bac3a0832aadaf01740b0807ca78315bc3b093c086530bdc21e8328adab0bdcb69c43d18b90b1e21a8439058d)))) (q (q (ReplayFast.packedGroup 6 0x3f9c7eb88191c86335c7d290070992399a09ec08f044e03e4230893310de1d9409e866d12d504f6230808f01f2089c43788c50ed2403c70e8e0d1bb637646ef8ddd1d5e09147f388b71032390c44b8fa502360464a37898b0346068409e8165018e078c7eb88f519ae0f8480384c9114d387633586e31d5e3e947218fe68ed3023c07c81a709a6174c08d888f11ca24cc25686750a7d0f863b4876d07c1335e3ab87170dce1b94a15496b8a7a168c2d28cd6914f1184472893310de12ac29e876509e216942468ffc8bab012c02a8f6901f2015c7c194850ab61aa401782ed0d3a38742ea8dfc8ecb1b0c3608f9300c23ff22eac4d50dbe1a74176808f044e37646ee8461110a223444588e512d622dc64484ad0e161c3c12085d30baa1cfc427872528ce09dc36d898f0d6e25643b288a69d631b042464eaf85d23872444c89511113a0e9d793be9cfb122c7bc4e7b89e213cc2468f789cf3123c7ae4e5b9cb614e2729c2e90489392e3758e432c6e0b12722c3e50589390e40c8e209c8306949da4e3f8fba17c2713c5d31afd388eb3289809c431bac38f4e1f8dd61c6a706c2d31c1a1bac7d24e1d834a4ebc1224e1b8dd212f2706c2e90e3e20647f34e07acca4efa701c6f5097d37f604784d5016d37ae31c81910c85379e31c86431bc306442fc4c89811e1b7c6444db9a78206944c18897276936de37082db28dd34061c7827299af123c7fe4c8989aa12aa633d455277d266e1768163133528e641d883311f31e9440e48e38f7a57f2454c67b0cf213ec2468429803612f2194c0fb066e0ca4122432b807e0f6407b82b51196231447088af066e19b412242af8046030a12dc2790481090e2ef948e81230aa412180910f420dea0aec5c70231024e0ba82a102ed024612182a901221e841bc40918f0a090c2ad82a9012237ac6f08d010ec603dc08a8db9055d02463c2825b04860aa404883630b4210d421996b681235a64351804308b6156c08a822903f2211c1b180911c2238347138e2905aa1b843b18245115e22dc45589110d6e1aec2378e1b09b2133470f8e1d013a13ec25d95cb091102461b1969907fa1a8c021845b0ab60454114842911c603dc1958e851b6e3ccc16a8245115e22dc44b891102360464237820509c61364b68805d02ba21bc04880931152589a195c6a3008623e451c832b048928e6b4c8e411d0523e6b4c86a300860cac729824491c71a8c021855b022a08a47378ebb1d7a0b544c08741116e3ad4488846f09c613642668eb71d663ac42ef941509f61254757425b8486156c3c282a9022a3aac6f88e1704b60e0476088e301ee04541b18ef90ec63ba415748e39d56045470b825b01ee00fc76888f9191219ac336869d1dea5b2c73a82d107b2591419b824f11c6232415848f99da23aac70b80f7007e156c45788b71266225c08d811903523bc41bd80f70ab6161c776876d18cd096e08a8ee9007e03dc08a8a3904b5090e3c28dfd048623e245ec6a10ec64f5419a832991be22ba12dc329115e4f543368669066a22f412d43299176237c1944a39ad325b3a47ccdf12d3239d41548eab1c2e03dc7018de711f2381c71083631df21a8421c8a39086a335c01f811518c60abc15682ab04a13886b4c8e752d9a0452157c03f0d420abc9ea4e07ad3239d408a843708725b346674de7ad3239d470b811503f207ac21b84390af6379a701d6991cea385c08a81f903d610dc21c87631bcf3be41b18ec102ee3a441c0816505ee2c5247cce17022a07e40f584371d8205dc1c08de6848737f43c282a9022a07e40f58437048637ac6f088f91bda0e040bb85791bcf059459248f98af223e4680c3631c0d23e61548deb01ee1a8c02181150ec60abc6dc93d484a308a4128825328c123762668e028487090c2b882430af2388cb5e85771c51095e103958e84875a641218e0d2d3239bc07b86a30086045412b8e7106c63a143b182af27aa09e473542af886a10cc45b88b5112e257c08d96b90f15095e08a8437087210cc1c08ccf1a1231dc18b8e6a8487090c12b82af09463712157ce87022a10e413c82f717fe0a841bc4243855e237412b824305923a9246ec0f70d46010c22d8115045210d421c8763065626049ea8d0104a2094c1278cd705560ab4a30432b8ec65992157c2430592383a121cd01022a10d421c8c8318c60cbc157824284af0cac12b8e11022a34041c083631c25095e3518043022a10d421988f911ba03dc680838106c63b3440a8427033e073408d8ecb112a132c487846e84871a8c021845b0452093c12b82429a0310d421b84391a02333c1538c7691bb1a8c0218115086a10cc75d8815084e0d8c0e68ea71d6e09ec26588dd27a923e6351804305aa23e26e9c46f122622e4122432b86561a8c0218eb11c3a03dc6f38f1105aa091445b889712220d8c08c846f1d8a058426c8dd301c63c226f3c6a30086045421a8433102a109c1b1819f1c423b12195c32b1bce38fc75d4e4185923a8a71fc115086e10e475182f7199e0d8c1c08ecc9c43046c13d966e9bcf20546f3432b8d46010c16a832b1c2238fc45788b71266244423784e31c46073440b86410ba2177c7108e3381f638ca71fc6a300860912195c2d50d46010c0fc883903d6211c1b18245115e22dc4998897122211bc2718e3f039a205c3208643092a) (q (ReplayFast.packedGroup 6 0x558a6c3c90927d12f46328864f0c32180c6c3487d8c9a19443278bbd17a217fc5e9482d8bb620b443e4ef185360222776c517187139de7338e769dd34f5445b88971daf03e478b4ecd8ada2d5212cc8df045a22ac19b86dd04b13b26629851918753aee9c682749d6b598c9ea4e83807e046273ec295291139ee04d82c29c4f15942658e269cf3161c2a8405780ae247a725c52f1dd5390e2978f0a9c831bac16245538b12154a711d5b109ed38760238171052a383603480889c0f0b7c7504ddf8aa2157c7914ddd8c9a193c30486151b19376640a8e209b7b19ec1624cd78ca2194c3b4487390e6243a5aac4cf08dd2a363458558930b35a46d4831f19f126063278653014e1bd4260496b884a207249cc5150a3a2d3249acb430a462d52414c8290cb12476328864f10ed23d6021964b08dd23ce08c88e9a9861e2a410c82106c6206a46dd3a701d1232622488ada9e62412453d54d0ff5154e328864f0aa515463b985508aa7040c2a9487788d2508a3c4c64f0ca61ba425c476980d6122a3b2c7e903360fe233bc40f08122cb2255c8530fa6553a241c6df0d36236a1f0d56720cd057e10d83d327fd050e03a950a827b106ca4040ad90ba4f5a031c0f70ec6046402ad431066d012e056813d290a018c02b804b00aa3d3c07c87610ab6004c00881431f02057c49c88770a7e14f42e885a3097e3dec64485a509e239f20afc0570096050c7c086990ec2156c4c187888287015c02580551e9e03e43b0855b0d520144017801302863dec25f85d10a7e24ec44c93b5034e3dfc315871702bb1d5c076414380ae012c02a8f4f01f21d842ad802f0ed23dfc0ae8f751c82223c499814282bb1aa4b6d41438a7a057c2d286c11ef102b601780ad027a1a84a42855b02861d843c4897d130624cc44b815d0a7909661eb82c484ab018412e4143815a04f43508761290a156c0258055005e00440a18245115e24cc29e85a30b4a59b47ae414385be3d4a063c6db0e5e50aa056c063027a52142ad87610d4200bc0098055009603e407d8f552cce0ba41698f591c8a3d42031c13d0ec252142ad804b00ae0154017806301f23d3c35096650d4202b2031d485027a050c3b0855b0096015c02a802f0022018c7a78f5f044e1a8404780c7115e02b2063c6830dba118449988ab10de14f42d184831cf102b69df82451ece0b4c3758f5080c7521409e81430d061b743b0855b0d52012c02b802f0022018c6de8dbb1ef6023c0af8769127624d44998f7f113224744be8e4102323dd40b28f730f121a647c0881919ae3df42648e7b0955018e09e94850ec2156c3508e07027a1a84a428063045a1d842ad8e2300960b4c16f8fb900961bac7ca40638ab6012c02b802f00c6031c12c86a11d5e095445c80ad13023f9416986eb1f35095612c86a10ec2156c4c28788815b00bc12c86a10ab6015c0258063018e1b743b08461113222e49da811913024f540d382d305be02b400782552d1e19da12ac2770d061aa4025801104aa05941f088a70dd61d9480648a79f2e34047c247659c863ee21f0cfd31f32390c7ea425980ae012c34187610ab600bc7b8815f12762264720825882bf156c02580570022057c29e40c7844e08ac7c086eb1ed9018e0a1868b0d06012c02b802f002a004429886991b72018c06382271ef63db47b88f7509aa0f941a493b102be2a32063c6990dba1d8423083e1018e22aa1f0c02f0d3236e42ad804b00ae223c45781a31ee209667ba834b023205947b941a385da2602063c02f02861a0c3b0855b0096015c0088461126614f42d1848f018e21bc2418f790b8e319a063c08f09023fda031c02f0d3236e436e87610ab6118411582db018e018c45540c785b608ac01786991b72012c02b88af13023dc47ba834b018e3dca031c08d04562314a3780630565050e36e87610ab6012c02b8055005e004423086e90dea0f8419687651e9e3e047b680f90d320b6c115808d1b72068c7ba946f05660d2c7b980c700c622aa063c057009601547a7855b005e223cb60406388c224cc437853f0a7a050c063825909064f94479806287c30f843b2c55b0d4200bc02587610dd21bd4b3293bf048a17561698fa287c30044017805500ae012c2ad86f50dd21a0c36e876108c23d3c7c08f6d1ee203e434c82db045602340d182b305ea057c29e893b126e23a40078677066a09641bf82751ed5057e2d185a502bd068e34186dd08c22334464893910ea22b429e85a30906057a0d0c33726f636da0afc48f1ef104f602580571f061754808813d115e4efa09ec933118a012c01780551ed203e402b8f83290a156c2ea90110d3a3abc7f3813d2006089c6ec8ddd002611847418c67034606840d3815f02ca3f5c3b284bf0dea3e940468db7132221bc06381e310fe23d44a383e12b1214fa3b2c55b0ba238cc1a58fc68bab012c09e900300ae3e0c11380551ed203e4a42855b0d5200bc00b801308c6118429886e9097e17442ea89330a7e19b43af8eaf0d2a3f9c7258fa5011a1d9443745d5a90a004c025813d20061ba425f8e1b00aa3da407c86a9005e223c3748ddb1bbe156c08d8119034a069c7f3900f1032179438b872f02ca50ac7eb413d809601547b480f91bb6377c02b8f83290a156c354802f002217548088769201e383409e8885111e046c08c81a502ca) (ReplayFast.packedGroup 6 0x3e04b5ec49f092a5af48ce571b87d2028caa2571987d20b12a49c47b17d94bde425883d109220d40b9949325ee5c4ab8bcae7064e2c0ab8acc71064e2f82b89c1f726ea5c4604d830aae1f1c0464c570dae1a0c7c1938bdeae1b2f9418e8c5ca27f44fcb85c1f701d15c26078970781a21cf2b82c21f27fd5c0e1af80bcae03041c2ac4d01991a324c645860b09524cda05ecd01017a5bfe35396fd906a210c3e656f9887a322a05ec6a701795bde27e9398adc3222c6fe513f8cf619e442596d901d2419c067873c8c7b156c31e40bd907a20d440e86ab2dc21b5c89f40b989463df2001c0bd000602e289fc2e5106a5bdc664961f0fe644fc1e38c96a27f2fcc33f867d109620f4424840f06362e4c63595db031e084c067968f04020fdc89f8391020a0d3c14081cf1f0603040329426adef20d4a1d883505ca5bccb7656e18d5620f441a881d0d5245fcb7096f7106a50ec41a96f92dfa315c1908d74adfb20d4b7c87071ab20c84b6856fb80d63ac2b7cc3250e060c8ca1d8c28adc31aa48bf96e12def0a84b7ac4a31ee95b8641a96e119925bb65fa832728763262b70c6a92dda19ecb708ca2addb1c04b7656f38e025b22b76c3c72d93322c1938be6ad8b173c57351a1831e0fda8b6cbf50e022f9a680c6d72dda1a9c68086ab22f610f48d0883508a220f440e867f0cf65b1416596b7229e026c7bd968f058644f439d830704fe45b461356c5a2f6468421e883508a220f440e88491086325c64c8be50fea0df41ba828b063a09fc8cf8f8118ba44f4a008339072e31fc2048b85038206dc1844d019a020924150959f9f021aa4251918ea9b7033c1854d01907a20d440e96ed0cfe19ec68082cb0d565adc8d0914f01363decb4782c3227a1cec183916d2d8a0fb419f96172d860c844258849184e0a047c0804501c2567a8b6c2cb229e5adc04d884b107a212441a8325064645b4a62818f18364e646148c1d07ee466406082130fea12a4100919f18461c842fc862d0aa9340641e8835103a5bb433f884b10921aac8d08d0119922fccb0f83c7192e0c6c2078c6b1726033caed8213031e5a3c15b820107ee44f4082834f0502073c7c080c12b3d3406354918f2dda20f441a8d0108760c9c18f96c92dd25a6c5fa8bdf07f20fdc3fa873b233e2fa41a790c10b062fac9cc8be70c5a46642548bee9a031aa48c796ed106a340489e943b29b55bc64a896ef92ea1d0aa6dcbe5063a0a0462e8f810e761254a6d91949a0320d4a1d8be509463402b76c6ab230d5bae182873cadd32f945fa840317c5421684284cd21015b9e06796e5842603c2b71d6e32316135481a56e389ce133481c56e1a2fe139c26684d92066460cb669184adbf133c84556dd994a32042018c8aadb307940f880e8a6734c8c99c84cf216d5a361fc95db032e030a1c7c38f2d195b5e10981ceadab328c190943b1ab15b465f996cf98661c1c62b56cd89fa5012b64cbf52d922f8c0f2818f08aa5a6ab64c40308122f94a628b6cad8f01ac24656c5907a20d41fb81e5031e1154b6183211aea10445da56c398ae103461356c18ec603dc19b56bdad664652b5bd6b705ca0b8c81f56b7a0660b9c8c356b38a02536ab47c67b0cf25a3a8b6c325287630a42088b709a0319ec33c88351f0201a4a8d8d01060a5a348b6914f2c3e50ec1ec832718fd5a7e10980e8ad372fd45b6840f17c9587e6648c872c3e100ca628c96ad1f0c14138801b05855a3641e83f507ee0c1405182c2871f0e3ca00561f9726587c6645679acf20b941659218acf34bec1679206847f1a7411f43298eda0ca2633c03b18cd576641e95d892c30b6c4b04ecd80823b32b3bc2832dad3abe01d8eae9b731a646dc4483899a120aafdc6012bf557fe42795feac3b0824b0e552790ae549a9f6c40727d95006b289400a99b1af4a664dd38d46374a78bc6031e2d59be01d96c8acc700fc9ea4b55807a2d52056c4350159068e11381a29c5f1a6c7174e5588623952ad8c2d92ced55be064956eaa7b0624a9e54e98a3653a29f0c43127c1099e16d95b082a7054c1334f9788163e5a2a8c55b0aa1377630f8ddcac4b1024b125561840e5582aafc2092abd592e10e940cac8b217c9d9534188b64d024c5c22b1315242e42c890aa76b01249da545f81a2517a9b9c64f26e558de0f281f101dd57f616e82c9240d27d64fa8317063627ba4fac9f5062a282aadec05129d956c604686e1056556be2ef84beab1f551415f55898f7a56f2ab3c6bd0d7e2132704c27b1c11558e35582a2aa9f026c04b938caa9b1964adf84f8aa1706442fa54f380e6122aa66c6e50d4a1a52a37c6c50919519e42588430ca205542dc945580de0802133c267073d508e9f28da70b9a2da29f2c5c90b9e2d7a9edc213019a08029ebc3b9079609ba9e0c34f0696074a9dac29f283d4ebe08a827d04f2370a97bd48704e60524a6650678ca6034410049c383de419a4e0c9c113861a52973d2e709c6133497b52e7a5ce134497053798e661a52833c21303a24de405f93749ffb21649ed4fd78e06213c3a44f97864a5412436c22310d93e1605285e7097d374e0218dd29ef7026c1624f5f906a20f440d4f5d84324e8cb14864f2b5d057e433815e9ea3088429680ee9e4b0f340bb45518ac615ec2bc8efb0aa23bba78bc1871e1308240d74ef9840e))) (q (ReplayFast.packedGroup 6 0x147442a8999aabe25444ba9772871f1a9c8ef4259907a212441a838e83b75c3439d8c8d0a3a215406787231086084c05f80c12ee25b24b8a87010c2e1d0c4b9897911da254c49796210cb232440ee87212ecd06ce055883517e65db4b82970d0e762fa40ed89992d9253f447c8b6d03662f943d2841b1ebe2f8c313825917de227c49f953c93332fcc41a976d2e0a076c110970d0e762fa4067867f0cfa19ec33c884b107a21245fa92f716da5a6c4cc84272d92501438094df17de066c2fc85f70402041c3128beb28fe4e140aa81572e2e09ccb8a811329b65c7c9f390fc93332fccbbe8be5040e0884b86873b17d2033c42b80ab0cfa19ec425883d10925b24a02870129be266497f8bef17c618940cd85f917d60804083947f0b9a0534b8b52f797ea088441a97052e1a1cec5f480cf0cfe19e44258849017e0304bb896c92e2a1c0428b96e925ee06e410096bd2e261c84b8b941d29265c7c96656e984425c340678be50cfe19e421e96e92bba1c84244949325994bde41a97052e1a033c06080bf2ee25c5495d92fb2e3e038cb8b812b25ed076eb86873b17d22f9442b80ab17e2083c0ed976b16da5decbba894d11423be45f1841b11f15daeb8680cf0cfe19e44258849042602fc060977111f206e420e820129f35af4aa241db97e22fd4b86873b17d214745f2820f10ae1c8cbb596c8836720f441a85fb0c3e53e20d8c1b103b606cabbec62317cd5db61e3976caef720f441a85fb0c2a53e2bbac51d0cb25dd430a87a317d55db65f9970d0e762fa45f28857074602ac33c87232eda0ff41b1976f16da081c2228907120a228c4ba96c90a2e09645f1841b17ea1c043a14259907a20d41eb8ef904b2109abbac51d0cb2557c2fd8f5f17e95dbe0678213017e06e420c83092a895db6bb68bf1106a2fcc47c96ed17ca215c1d1976f16da5a6c1038445120a25d4bba9779844220d4bbbc51127355dd65f288570e465dceb798742aedf2fcc1e6976f2e2d5dc6425884926ee57741009545031609a4016576fac5e17345f548f9907a20d447c576d97e65b24b86873b17d214745f2820f10ae20f441a87230f3e2074b76976b8e02185cb78d6f10cb15d9ebb384f8a98b107ca625769a7be2faabb3c4790b710e4e16e82e105be422a184c83d109220d442183930611503e30d955f281e06cabb2c48d01ae0c2abb1d74f00ea1ceca37576187ca0de2bafc2cf22895d6e0c99368ae8f0c94191851b18395d1641e8849106a210ca0080692c1d5c1e60e851d18495af60388272817b02f4b7f537d8432533a609caf9184e0e9c6094f6b851609fc7b54ce79ef6026c129c419018502f612980bd19ce0d7cb5e844b2e8a5c1cb59937cae875d0cba35745817a5af4673804508960a8442588492e895af667380bd06be094cbaf82a117f21cecb7d937daeb65af424a82e726f95d7e1298ce705422fe405e959f8542567ab83c67b0cf25114b8380eeaebb356418b8ceea3335d748c7503fa31e40fc2679198aebb0b9c81a56cf95f2315cb678c53189e57ee10695faaeb740dc8cac2e723295d2657c8c430b96314aba2c3d301125cceb978064ae070114b97559f819e20f4424883501c20114b99940100d20f040445433a33a0b9c81d4ce784a619ec33c97030d5250cc39e97490d5219ec0768e7b2e8a5d0467384a1059e4522a19c0bd04a65c0cacf9432aeb3360c3818d84ae971c0c6ad54338d5202e605c84a5093e3dda05cc0b92319339ea198f81094246725fccce7064a0c641918bf8ab3f1aa433c959f1ef20b9cb98937f01ca5d2ababc5cf167d5d5662997538b9e2be2ba8c19b07f5339e6738c27062e3012ba7c07504e1357e6af85191ae10e4e0388392ae9b1c0c3828c34ae974e74251937cae9314047bc5747a29e0b3481f571181a65c42ba2cf81059e3db2ba1c2e7059e40b2ba0d19d059e4532b8dc1f12e360c2ab9fc47b26595cd66b8831719fd339e190831519cd507639d884b10921244a0e801b2e695cf639d852ea6ff1cec9bf573b819e1cecb8ec213299f14bc0784f83844214ba129d6ff0796094cb8e86ab078e2fcc64b831b18d61aa433d96bd1f0633142e783cd16213e0e067873b1096212441a82212736198c0718ca32dc64e647c2830b1ee31c441004253878e0f2c12942598bf6206a129d71d192e5c745f9831b18d61cec35580bd06c60d841a586a917e6288c34b83b9079a31ec5888f7900f64dbc7588f771f063d3c7b88f6b29b6006c2bc876301ee094c12c94ceae732bf418e8ae6ae6f173c5f8573580e655149e1830aae5b0044b97537fa8de122400d80d72e5a519a12ed37f04b95cce425884929b65ccc044816d2e360802b99c84b1092006cb96806492c30bdc4b0572dae5a536a1c9c39304e5464e24a9192ad7b5af4a194f79ae663ddc24a8f78ae6712742519188a9f353e45f557318a0201d4246572f813206e4061572d87d25512b95c0872e532c0c18f8afcae4f1404b92c0751d615c8e24a9174ae430c7c62f564dac9a1112b8ed71d2dfd524ea498327191a11ec6485493a9262fa2b8fc3a707522f92b8ec3c7017a0d841b186ab2e395c26110867b0cf250b4b84571d8d520f2c1e697172e3a5c7c19385cd0b9e2fac5f885a10c6257dcb64571f8b9a173c6478c950b4218c4b87d70f2d915c768c790c102c6) (q (ReplayFast.packedGroup 6 0x60e24a8ffa830302f40c182c905c20b7433d8679106a2fe40c0822103b60a1413c8287044e0114071866504b2339c0e681df23fd0966905968f23a5076e0c0822103062fe439d80bd05920b8416e867b0cf209641c794051866076c68080e30721076e067867f109620f442480bf01825dc497f81db037207340e38c57040217dc4e18c4f1826182c96e47a3830e56b4ae2438f830602f416e82e10592060412c8bf90e7619ec1928c1d280a306c28b838f0f46011407180c3013648623d1c221019e19e407883918722536c9bf809b0186014437dc5551ff612547f945558946127498243918d520e421c7c73b183a0884067867f0cf2212c41e8849017e0304bb881db0372073461482010bee5af43908c23283a3084305973e84b308845fc80cf0e7619ec425883d1092482c7bd809b04b230eca028c3325f212a4627819b0bee17e41fb82010c5218942aa80c3029a01140268af91fca058c884425997f21cec33d883d064a307412c80e31fca501460d92f90952308c0cd85f70c52030c028830989464ba212ccbf90e765d1c97d418183062fe439d80bd05920b8412c838f06120604142827906420a1c11380e30df6026c6af92188df7011437d959f23911bee33f883d109220d4a0083b92e89089e7d1968f1f21060605e818317f20964184873b05ba02ac11386970e46309c61d89ff18a62df410788591866186428a8659129a2284b1381b1035e00fcb3181e1030222bcaa6847f10dd0c2639d82e10e460c941918309184a2dc442a820918361864b7843918cf25a3cb988fa32422125c90a438f97f2033c39d82c905c20b74905968f0136474c13c838f01860114a67438f81ca4bec7648309864a5c1a12cc18317f2033c39d80bd05920b8416e867f0cf619e4425883d1092084c05f80c12ee2501412c92ff03b606e40e681c7040217dc4e196bd06120e3c142827923910e3e61d8c3318a61454b674309864a0c8c6128c1d15da30a4611851d2bf509660608213019e19fc33e867b107a21249058f7b2bba063c1fb8105284e019cb9d41df81865cbc04d830929b506ce1e397048307585c05e81b3050e0a1433d883503be060c110838f192e0c6c635873b19465014bbb8221106a09641c880e327350e467e786a9099a3f2a1c7c18303be02f40d98287050a19ec193970d0e763234bbc838f2d9250144b98627192612a496780e31f9d0e3e05e81b3050a0a1c0ef8183064e5de4b878259a5ae038c7ea418383be02f40d982850306325c662831b041e2164635873b195a096447c83fd03b61e8a12ccc97063631ac39d8cad04f20a14664894f07fa242c483895323be033c33f86791096212410980bf018206e40e682012ee2328cb5e8617238d060e13c828501560c9cb868c950e762154646851d04b20ff40c18f0903b7033c33f86791096212410980bf018206e420e82012ee253e20c1c3fd2e1a1cec646851d10aa02ac33f86970e4632640ed8b850412557ca07894b129a254401f8929114225d41228f172c3a1d0c45781e103061c0437d88e52b4d0966193970d0e76323428e885504f20a1433f872311f232640ed89991709077e05e81b3050e09e41428be304b2325c18d8c6b071e4bfc3d28c971726081c1fe873b195a288c05582270d2e33244ce890711fe228c65186232c4e06c40d7803f03c2077c0c08245115e21bc23f8878871f23e412c81b3192e0c6c63580cf17c6088405e8279050a02ac425883d109220d4664838f1726081c207899d1206241c47688a32daa188c77c81af190e077c0bf83f704020cb41c8838918f50e3e12c81b3192e0c6c635873b019e2f8c11080bd050e08dc33f867b1096212441a80bf01825b54a02838f0c6606ec65a820126ea1c8458885c119790e3e110883d106a1994071838f2c3e063c9e083f6871f586c7ee84d11fc509665f180bd03660a1c13c83272e1a5de412c92ff0f4a0e3a4b9c83d106a1a9c40d47a5844219ec33c87a508363d7c7bd862729b60c2404c972f002a06721c7cb8507fa5c3439d8c8d044219e464c84272d921c04a6f8c9303360c248ee80e31f21096641a825911f25bb212cc0bd03662f8c193977904420a1c13c8285046e25cc5c283272e1a1cec646867b25ee102463f825901c65b34b6487011f224004b4784a90eca324a12cc67b2e1209648ee87f3071d4bde68080e32de6586a680c2212c8125ce427970d0e763234067867f0cf6212c4248723017e0304bb896c9280a5c5438085170e8625cc476962119221c8410081bb032234025f1c0bd03660a145f196e9192e331418d820f10b231ac39d8cad11f20ff497f87a3888a2e4c483895325ee20f441a85fb0c2a206c3d18cb4add302ac193970d192a1cec42a8c8d0a3a23e41fe92ff1e132e1410496c90c3219644a688a11e12061420d8c7e97c702f40d98279050a2f8c64b8cc519920c6c107885918d61cec656894f07fa1114483895325fe477e5c991df2abd4bfe33c976e929f0c6c635873b195a21641078cc90cfe253c5c9840f0c361114483895325ef19648efc5151945253e18d8c6b0e7632b40678859041e33244248835042602fc06097712daa31ec28a86170cb2253c4ab88ed121258844858cbd2c3e1c84aee4be384f20a1433f8327192a32640ed8be3170912b648d84ac97c71c8cb86873b191a) (ReplayFast.packedGroup 6 0x4de63d087cc993f1cdc9bc4a25aa9a210c39d87390e625c3c64f8a21144a51c4b89973f2ea632f458885c52ede3312ba9c83510865d4abb4c5c719795cfe4219738a99f0d041fb4cbf9726103c6644c9fae1e1cd439c873b2a9a20d442194cf2ed65c4cb1780cf2d36088433186310c4a327cbb997690f220f54b194c9f8e765dacb1788350442198c318862510861ce439a969b2e7e171c5c68c91197e103c64f573fae725cc434a5713a99e5c3c39a87392a9a210c067969b2e265cfcbbc808707aa05e40959774aef32c242df8b0aae271cd439c88430b9a5dbcb8956dfa5f25b7c9745127a24e157c88b5775aede5dce4d786952a625dc600c802701855cfeb4d87350e72210cbb7973e98fb0e9c63e576f87965db63c99632aed7088c1e8576996062b54589840f160e2c1456a96cf9626537c586433d876a0cf2a67d70f0e6a1ce439d954d10865b3c50f94cf161e171c2e68cbb2e7232caa67c0cf0e621ceca675767990a100c663574786ce2072b67d70f0e6a1ce439d954d106a210cb4d85cf0b92170cbb396cf161628641ea974728e15d9eb3d973f2e722c2219ec26106795d4e1ea97478f221f32ba2c36110395d0e0268138a99f086404394ceacf70534b3d5741825e05e219ec33d07355cfe4d78695029a11a423285baae77282c5068694ae731514b9ac5b70b660554246573188d211942d9571f846a11a43bf8694ae2f171c65d57158786108422849af935a26bc34a4a1f943a287c34a5713942a285c34a570f8e621ce4aa686daae1b004400d97098376030ab83c33d07395bce2e18becaddb011404456e98f225b561e687cc9973052c1e0898c995332542e58c8e993f32a464f8b8d197e537c65c56cf9976172465756c58a26328ab59c5cf19655a6e119823129b55a3e1e387ccaceb553438d564d8636318ab20d63f2afb55f45f855fbabf65d02b1cc0b31df1587e2e48b0ea5af16e496b85b299d3027c1614c07ac3e301c18b83151851301e6748321180d587e6368bf506363262b0ed53d2af655bab0dc5f903de16eaafdc2e12bf5229645281acabf74864164919cabef004400d82130185569eafb83152b4d57de6728321180556b666e832117f52c5ead68321062a2c5aad6cae9062e2bb28efd5ad06420c548ef55ad8b9e300cad3c3171849567eb9b8ae6aafb31a418d8c94aa9b1b5405e54d1a9a232ac2898ca0a9a3147ca68550f881e2e42a7cc48d00de03a2a78cae706362bf2a68c5191935528ea8d94d0a6cb4d94ba1549388da13baa13c62f2a1d226e44d8168a83b0ce49de540f82ae0e82a02d73906460c6457453ebae2255129e0d4a30cb14dfe9bf90310592412a9bfc2df059a45129aac2cd20694bfe0f285f4a5ef146c2908c9aa5af05442ab40bd8d4a02f290ac0b30c324852967c1ef07414856104840529e1242e42c93eb1215484e105964c84b309645fc970d192e0c6c6354f5f9ebe0c6419291df8b9e33928e9cb0315fa0c7c58851c78b9e3312884d72f0376207a83dc3c32e092c7e58f8319064a2c5a58fcb3f062e2c7a7fcd63900f93e862e28d9c9f07010c2374f5f8b9e5cd278bc0ff02b13c2628d8d5c87db0fb41004dc18a52538a673c1090401308e9aa907f20ee133483d4bef992a2fa618f8c68817b1a0405e4be3892a3fe205ec6d70179288e2bb89ff899a264a4e1c9c318d1253e4a78b029387173c57e499985ee47724b9c157073d1e9624b90a08727010c9ea43919b8222ba183c4271fc9095635d8254844f483c90984971f4102f605e81df906a06ca0c0c3d30b9e2c4205ec181017a20f40ef82e126ca0b7c1c98bf92d1e0c1c39d971b208e4e6413c90a9072230cc61d84a9189e17dc5fc873b1866239411386251886566c236909887230b7c170936517f21cec9cc90a904f20c1c41e8325183a306c28b84a9215e308c2fb88e50a5e5acc31290a12b36125484c41df830202f40ef8c9717e60c6c142827918d61cec0678cad194619fc41a88e50a261e94662822101de5acc4b98b11072232f423d899911fe16fc3318cb50c6618c45c98cc9133b081c207899c9333212c39188eb1252588427a8c7b0952052c7ae8cc292e75acc65188351086082c2e685c70cc632d465e85fb0c66189431885b31726330c6648531030e12a4207899d10f217620efd70d0e76077c1938c8d017a09e406796c9030219ec41a88e512e65c5c10c807f01de51bc2978391292632442df8663191e189431884b9192632642548701264d25ceb86873b019e239464696c90cf620f4424883512e603bcb59852f0b9a171c3318c8f1922189431895890972324c64c940109521c048ed49738442253e2e78c9491cb03a47c180ec83bf06044728bf103be0e8c421879f2c65077e0c088e517e25c34067822101de44fcb5996c90e762fa441a894f2e2e0e445f685bf0cc62fac312962f0c622fbc5b681df29be2fd24a7d6c92e1a1cec5f4851717ca215c41a87230416253c0ef8445120a17344ba866317d61d0c31895f6929f20d42e6976891cb1954b86873b019e14bc07782192d89077e1fe81de90f3250448047a58b9e2c4403f946f0722170c65e4391908655f21c7c1070aad09665fc970d17e5089e61d884b18a63b2485796b301ce428423d8c49270a5d4a0efc8f92d35076e01d8e672cea09020c0d6170301))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec47c841b1ef602f4a6d82730772606205ed8312f021e6c4b586bd0db6578c33d88f908363dec41a80bd0d521aac42197ad04e260dcc0998350a521f347bc83cd3072567cc1d8faf092a3eb2c1dc4a3226d60e68f382d5093a3e52c1bc501306b60d4252849f1f5960d67d984a324a160ce93682d523d160c63a7982faf0260b635e86a50db560ae6b8831d19c960a6629831f18055ffeb94959d01e2419cbcf4a9788025ffa549ca930a3e149454b4a93952614845645827992e3ff466258238e664fdcbdd57f78c621992a33c48928de5fdcc1185e328cd609679c82d51e6d17567a585d51f014cfe182979ca6474cfc991856126354cfe2af8577267d5f2611a97c8b04751bcbfb801d0aad60860b08b1e86a30d4440e57d1a06a125c81b477f8efe5f42b4ec08d05a65a72c0fc69d27a9607635181daaaf31b8416d808d2af202dac01d8031765606e3a980ecb03320d4421977eb02f3de4c0982d523ce12548f25815a45e48c424b8fa8b027495c92f84971f715e0641a88432f0150cea1982e1215e0b7ca195811a2b60bb4832580990ee0de2c03d809300d603e9b280c6b01b131c26c924eb017479416a9156a3cf456416a91e6b0134d0c8f682d122c15f7e8f182db24954d1616b934523d93c26bef8f08b00f478c92582d522a9208641e88351041601642b88ad2a09600e6988405192960063018d7eafff061412b57b7845e091c01655cd88360fe26b7cd6f1a622ecc6ab8ce5192a061c3eb80b3054e5732784d7b71e115ff6845920b05a6461abfdc40108163202643c4051a592eae6438b9307fe2eaabfcc017004a030abfbc8430d8a5cd4bd857f5841e082c4e35125a24a15ac88a57f384921c6abf8c85708915fbe42b8748a96f52dc3a357ed9a4e0e9c5b357eb820204e2bf4c6a50e35481e9008f9b0942481a642cc8517520ffc5c857e790ae1d12bf2c8570e8a5f8ea739502990f102c2008c86990b102c2008c84afc35efc3c041db85a6076ab95cf652e565202befd7b70416081c57057ddafba100c2078ba8afbb353c2008bdaaab31f4c0c3860f0bb5229645287fc91ef557c47b9558afb7572c31f57d983de07dc0549374abf31bb427e84b8a8db18ac40d5397a8da57e49cb84e909ca4c3abebc62929c11d36310874cafab1c04b23536da6da5562be4d7c9005956feadf8658afa74dd40bd57d1821a155abe7c11106f1586e41e88432c355f365a9847b16c15f2e3568716af93212c424810519cd5d6e0cb975aaf8f0884068852901dd5f1642b8444af8708d40849368af832ecc69884091ae55efe0818138af7b133c88b57bb81a2142203bc0cd00ed5ee62a78780af6f083c104820d15b15ed60a9960e97332e645d957b3a9ca14babd8c6c509115c2e0f3970aaf5b19e4bd6560bae62582abd7ca6f0a2629aab94c1e72e513c2659e82051765357e1e4817a9aa3357c784851d0a4635425cccb9917b15eb633d873c97330c7c5cc57ab8c46183c6c657a9a3820bdc8fb5795909620f442488352f295e9e37684bcaf4b034429757a390962124bd0c099012e08029e1c84b1092468467493c2af3f01bc246570981325c22bcec6ef05855e6e07480cf04b15e660518200af2f0c546715795a90e09d2bc5d3752f1600b2bc9c2e124155cee0da80c2add35324b62c1f7131956760f2959c9abb357428f85191aa135766ae85131aad59ee53e8a6b0a2a29bab26c04d018659060118138abfb57f48c282cb22994ece11093b2ac0718d4b21557d8c62590aa78c1e72cf54db69b69646a6bb04ec1d050b9a1720b3c86051a18dde0b02868c01b01ae551265cd54d2e1d31ae17082df204d2fbe398973c944b0b3c8a34987a6ba51d2396c305130d1caeb02960287ab0b8416490d083bf10641a091a0818f031c36c80c70e5a1cac512954d106a210c1ea815f03be2fbcb74964c97df28941ea815f018e58fc2e4957c87ab0f540638a25106a2fbcb82964097df0f540638a25078e59024f8d63f17e10f5651288350b9e53c40d98b0283bf27c4b9d4181878e115a063ca25106a210c063815f04b20f5410c8087197205ec0bc8bef0f99031e0ef8b112f26031c42185cf2f0a3312063c1df2f262c445128c6b2a9a212c41e8849106a0964b828181195a1cdc0634181877631ec09f821f086220d4391864b01920604662962f0cc65b146518b930c4a081466184a9030e388abc9c1df1622077cbc8c5cd19695e3e35e86daaf1b007c24643bd810e052c1de898caf1704840b94a05846208bc15149f193e21a544fa8a0293e3281418d89f0af131a14345873cac9b59345f5578783ce16da72ac1851ca919be3378412aefb1454ab75753a82e092c02480ecac9b5934647572b832e0b0ab94c1f701e159ee0fb80ee8a8b15142db4bef86e2052435e82750545077e5f78a252cf6077cb94873f04b25cac1e49740acf728945f7971303be5ca439f82592cf616fcba9540583de4e7a5f7ca2503be20d4b8283c3078a50120efc73f144a210c0ef825917de5df4bc2c3cb2f071e84b19578187965dfe3cd87ccaefb28940ef85cd2e2531866308c8c97df28940ef85cf17dd5dee372871898c30c7c6305775846208d41cd57738dde39ea4b5c83d106a25aaba9cc65063e3242ae1d62508120614ae1573f863e2e02b89cc63063e323ab87c6e50e35) (q (ReplayFast.packedGroup 6 0x1be247806f117d609637884b8b0331b9c38c580d864e1c9428d874aaffb1b5c369940aaa471b54367940a91b324bc46c48b1843a0476432939a822f215ca91844280fb0b7c458807c800b04740028116afef1b0436d57dd850e59ba5b8c4a90e4a213c380860b0fa61d0c4bc88fd125e17740f084f696df2dbc5be831f16e15f0607c80f7251d06ae0d381ab21a95e8e1d583a516515de6bee97c0aec721544288d7499ff33fcbbc5677806659da6dcc0391b710f8e10783e2a7db0c649f65363a6ca4d8a7d8c6ef1f611d463a89848ab5b0724ad6574f90be5fdaae6c7df2b9915163da8544ae2b2184b8a57078f6e5c1a19ec7b7067954e63949538acdf1a74b3741df8fc6077aa13c7dd284d25ce3de8972ad9b1b34ba74e238dda5b32325c64b1c4502f605e98189df30bb477c5521808a038ca9046c78d8e5d8abc0d4f12ca51406280946eae8f0dcc40a8378ae8b1d3cc165521aa26030a5fdc327063e2fea9fdd23b245e139c82d4d6fa7f61c8ec3084d909c2131c848469785da451205ec79b0e461cc46b798252e8e02f43979781079a579c34b980f2c7e1d4c9b196a32f4e53449fd97aca213005400e80889adf1d3c3914ca980923b2234bc0bd109620f44248835008a036c070869702da5e8c1009109018525ae6bd97fc9043135c262924e8e470f343cd88352a423704bc080bd2bce60bc39d98250e6e1ccc41085fb2e8a5d1c1d1883d0e4620744b583fd0836108478482590db65c6c33e8ca90c5612fcc0697bb0a22038c9b1982730de2c0c2e78d6eb01b600c0358089008a4d8cbd693fb301a6182bd6cb052d67173c6504ca98e76096441a8dc10bf61c8c42196b32f5a14440719363195261bcc1357adaf765eb4a77936330ea32babd6c5b30bbe4b5ab59c06b01120114c3a936326cf5acc5845363a6c6618c9b382d320d154863cd9520ae371af435486daaa435e04b8d97ad2f1d42bea909853215e0b4c8ce571b819e20f441a982f103a02f4bc0884b109261dc10c816d076e0804a00971ab0ef5e0405e883d106a60bc40e841b019e2124af3954507725002657cb09196617146575875af7e15dc2bc90e0b0e731dc1278c62b0e316f42e58b0ab0df3ff4c028b90b0d30a3446189029b332af45618533156935ee6cc8d7aaff7322cbfd8b86b0c3618426484db261d618684c84c32151366617782d905d640b26bdcd7b20660b548264d7b85da61826bcd8691af2366428c8d7a803f005c00f8088b0db01aca3753f9a7f252cc2bc855f22513e867d08da49ac735945d886031ac561a66bc8d991b21619e2908c5299df0c6c6774d999af2147c2898d98b0bf1abcb2e583d80d260f2c2ec1ef0be9428e26590a29b43183430c8da0b0b315bc84a584f9aa6102c5dd4eedb09e0b44174904e9d931ac4125451d9d9214742918eecb037606c870857d21ad606e2c0857f24b15cce18d832719ed1a5e05e80e110962124bc080450112019441e88350d2e5c3440f4697817a5e04022808901c2212c4249732817b02f4c0d8696ae8b20f441a83692e89614ea909218b097033c074583bb0b25fc26b6c5c51ad93e867d08b5d305716f45b14fa18b963e82c14cd0b07522cf267fd82b06360c9c67f54c190aa53043a45779b0523092b9ed8532fe15bc657c85c518915bae2e08c46a3932154b784fb18d8e5baa34bc6972f021af435586da8d2f60647d88696a27f5de42e385cd195d3ec611080bd2f02619a34bd84b305e5cf405e982f23920f1c89f9781079a61a4c2586bd0db61aa43cd985d30da1a5c41e8835103a0d849a387ed30be091445b888b1bfa14bc39d84fd27ae60ec7d8585dae7a618a89fc0bd2f021af436d985d044244fac36cf3b0946417ac2ed82f30966174b9ed73d30496176c258511305e472441085fb074602f4bc0980f30b95486c3682d52a4161b681d82db22994726af291c8b0d72c242e38caeb0d3031c190939d064601ec59f51c9817a60bcc25978123920884c33d13f2f1d47268e4973d04b147267dc86bd0db61aa42519256a0af0ba482b4c0b95de306c1d38c0a9f233e448bd98671f013e468e4986704f63e428e4cfd504fa4722c33c289050644f2c32d17b20fe0b4c8ff585dabca6174c31d36305aa4d9aba3c83d106a0d7cba35825907a20d4c12586185b60bbc8a3585fa28240bc8ab84e72af1609637791a108360d44b954c2b98566092654cca9160561765f28ffd17e130ae16d82ed1ed91476618851d1855616eb85898cb0071b14280873c990b3214c015859a9ce5f9ac2bcc2516f6102c5f85855aa06614ea7397eeb0a32eac64b584fa2920b5c81a584d991e2e2c2008c82b09702f407651cb851209f48e558498d5e5c3ac23d375294161165ff8c1f063e310a458c8b10479610e1448f86b0830a0c89851db8986476ac1fc39706e560f63638270b07349dc2c190dea8af515c35086a324b1402e80585830ada4b6a805d2c90ade4b0a7b1d00b1eb63d8c2b58f68a01760e42c1856d201560e67fa856f1fdd60c63b1878aaf7f49642bd90d6ab5b01342c497be855f005415748f98ec21e2a05ed7812bca60c405e872f0e621d4cbb988f9018e5534a0b95ad2bf52ff618b8bfcab5b58fcad38d5d0a3e0c5cad658379f723dbc16a8f9491f302f43a994d5306902f6c1897810f3625ac35e86db2bc6) (ReplayFast.packedGroup 6 0x2646748823f1d820d440fe84371db60c7cb4c8c7b2a621b761d38b1086a3045421a8437087210cc62e8c711db60e0416082bf1d561a2c9e9423f886a3a4458a8ef506a251ecb4c8df11dca13544c88e171b963b4418d831f08720b0417386dd06be08fc71c4e1793223a4458a8ef506a25a646f882e7022a07f40f58437086631c41278be5054203a26e5c2e7063e32042008403310126467488b151dea0d44b4c8df105ce10d4a3d8ee509aa10e462f4351962a3bd47488e751db60b3c1a88ed106c20d447688ef506be38e44c8809086a310e421a8c5b08663174420883907fa100c1ec8c6d06a23aaa58ace91086a07ac0f9843908662c541fe96871cea3b6c1658f2118ba316c76083d908023aac5c0834f31060aa258acf051b963a4476896871db639d408a81f903d610dc21c8f0f059a0b241548e391d560dac1af8e1702e63b040b0838116293c3e74881151e0a372c140805d1da25a1c76d8e751e1e0d7c71c803506c219c40484f0f886e10e47488ed12d0e3b6c62c843318ba04547828dcb05022f7c12681f903d63b0415183a706d605cc57e4f059d225a1c76d8e75022a10dc21c8433276a38e413c82c917be317462c82a11d820e9c0438afc9de713ec25e4edb822a0bdc73a4ea190c61d72740c46b2792136c26b90b49ccb012414f80889c8f449c2bc8563263538963cd96d49c0f0e9412791a89c031b8438741ab8356405c0d4905c9bb32eec6c2861b1b01375e029941e90ab376477988551c8e4ed46eb4ddf8eae1c72444c8890231376642a96951c8d2476328865331b5215648e8ef329aa215248ec91d1baf38946eb491d90aa038c70348559c0224747798ddf007621546ec82771d02399436d86a51e5a139c6e94e659cca3762740ce0103fe07b439f8e811e5a1d5c0774e8189ce4d0424189131e1e22344c08e671d01247648e96a31bad39963618ea104f239926ecc91d1bae3764b518ef29bb3380401d88550d46090445b89111bbe2d546ec8f0e9bbf156c2bb8ddf1e6137669a08dd89d7319ec9dd4dd98f123cb248ec07903fe07b40744855b1c6247442a86ad1d420b746ec8eda9c4b1944329849731b63c12703c6531e36124c2508f052df6375a42ac855123b3a041648ea090ab21547038e0090ab215475082e1272a3cb242ac09b1e463bcc42a8eb907ca3904c7148559c4a3cc442a891d31c6160c3508e4107ae5a0419b4e259e46389475082df31cd63a62b58b55298e23e275ac6a11d6a23e2c73ce0131cb026c770c04d1dc1638e79682e11d413c8e76d82dd1d41215607c80f710a924763b1876110ab3ae448e8f228ff3148c42a411790a60c9438187f9022d14fe07c856f0ec214fa85ec043008242f2c70c6af2d4919c604686698ce219ac334825d84ba0aca338c241072222bc33888c505650e461c88240b1bf5b3406c9724b1bb079c9ff58c58f6216ca3cec3c731891e463ce87910d29636e3608488b1b3163c3b358d790be189c32f419583320652c5cc0453171635605084bcb1a7087c22744538fca1a5425885f687a7066c3f483f684370f4c10d8452b1a31b046da58cfafda35c2243c737090e14320cac195005963361e68178adab216cb6a5787823a1ec4bc358cbab1a1112b72d6e50d2956562889594b193548c42658c781a222faa9ac19b2a69631621084528fcb1f843f28694b187034428658c1814a12fac5fc017005204e2b20c0132c811ed635f87b50d2962f6432865e9de30124778491b90be197a257c91b095d62be02698aeb1771624a4758b9813a00b2b4bc2ed00765a5c9df58b781c25e82c5ac01308ed025e04b809d117d62ce1768c88b163040c01654658f625192c57c1c729d962b63b68334b157218422858a980fe263212dc6a304b55246432949090ab215432c48d981922362485c20f121546868d08e5f117d629e3c78797193d548621b87b310990e363d48843071a09341884f5190d252942968f5127b24dc4a16954f2a423882701c0a71c05419e2d79066b14b14acc4958a38daa1b3c34a534da69a09d2a1ad43504891ee63dc85b8ab8f0facae358a185be4882c4ac73127426254186589f892a3ebab33c6a12ccd3dc67b893a0b13b006c0698273274162669cc98990979626e3bd877710996266069938cb12f1614a8a589581a60b12c49ceb10d825e7c03a93a08edf1dc43b7884cb1234fdc3f386f507f1623e206936ab11b218c9ec548d81925232c45c7af0f5a1a523fcc82b0ff1531643394c4a7570f04a8e4c899bfa4eac644588990ce5c12c43c4b30a1d621642d881ab10702ac0e744238846561a9d3c2130a5603449d380eeb1031c34abb8002b0fb084cb6b881903a15b9601284bea963011c044816f2c561a3c9ab53a7adca14ac068945f0e5e22fc329885d042602ac9b8875d274e1c4c38486c1276a4d5c9b9987d040202440e3879b29615b9629580d12dc9153e2a79372b0ff07440558090b0fb16bc039848eb0f71ec42dc58798d3e25243b188e8abb71064aed4f51819e3d42c37c6830d1661bac3bc6790cfa5cd496b986f8aae00742465863a4ea15c492c57b189125ec4364884cb0c3050c188873b2f61614e4328662b093592401694bb00d20c4246cc7292ada2364180578d8d125e32c17c72530a960b6342979eb04f606c92a92750b064372b50c6792d41))) (q (ReplayFast.packedGroup 6 0x4a4429c863b039618e437c885b016a20ec3df881c816b139c00784d5251613a49488ead047e14e4270928d2bf218e442d8243251e118470191f30dc2023416d863b033e08a4233884d0de22014c1284bf252a13ec27f801b004a1a643b092892ffa1aec45594b1110a3efc01880b48487626c121459389ce003c29c84e1251a08fc75684e92522135494582310d86164c94785df048657e433e989b0eee196c9fa86388b27139c00788cf0a721d7c3b885930b46050c4b0c5a525111f862f298248ee3003c27384d5251613a49488ead047e138494686c30a721dc43f084e712c11dc6273877112c31584c56477189aa139c007928b052648848b282ed018e0a5c36182310a72119c274929112c220ec378940b0fca1a5431c87712c65258611f8ead2752220e2b092948ebf139c00786c3046213549458467047e3ab43af8761315a4a5434a86ed0de24ea22c9c00f09ce3efc018859304ee0a4c14b9165244249ecbee88af116e24cc441853d00165afa2c9c6c309ce1384007928d047e3ab4274929109aa4a2c2c987e18db61d6c3a987e10de21bd4a90893b84e6245643d806d27191f863a9875b0d8608c4233988b0d2a610c42687e112aa149c31c4593801e139c4cd8fbe8a73139c270800f251a08fc75684e925221354945855b0b26162494a928f0d321d8449d8fbf13224a242d28961122a19ec7c292210a7246f414c80472a363834067816e8a731aec29c4961801e139c26a928b09c24a344c892890d6e1b0c8de92210a73118426a84e7001e4a2c29c84f1273225848f94915801e139c27492910b124a3c26a928b09c24a3449d8fbf13224a242d28593252a1d842ad866909e2233c8de85392441233e02380691c3a0a64a4594b9011114e626a84e7001e4a2c35d8061090a246448a88cf126e5f5429c91f30ba2380a334c00f09ce135494584e1251a2644944823f1d5a4e644aa91f305b6488433486db0eb61d4c426952128561ec4a45927b237a0c3413f82f7180119a6046827705320a7c8de916500c20bdc01d86689277139c00784e9252216249478593252a1d842ad84e1251a1354945849d2512394427d86c123e63ac4b928489003646f42d184bb0ba214e449d8ef3a442233cbea499b89ce003c270928d09aa4a2c454849d2511003e0078ef3093a266a779cde52d463d524cdc00f09c21354274899b1de6163c954859121d53bce87385912535266e951859121d1163e45484fb123e00440098e5d0919003e0078013270108ae24e96a31f8d003ea4284e109aa13a44cd86831f82003c2c292a32552163c779400f93361a0c26a8fc3001e4a8411592990b1f4a7c9c7422b893a3f02007cfc1133619ec341948509aa13a4007891f00221274115848d09f64a8c2c792a484574a6c2c7929c801f3f040b180f9133652142ad803909aa1d8463392a72d2a45a48b386f5228608ac046800ea54f19ec3419695123e45a494fc01122d713ec2464fc39f8252142ad84e1254e03e40b18c672d2a45aa007c46100be1694007893b0a793f06a4284e9133619ec7e185850b1e59747e0804b123d3f0eb2e8fc29337521427486a91336597494f8fc30b0a3f0294fc99b290a638c2c284e909aa138494f92a1097a13ec24e9298b1c713a426a84e113364a7c95184bd09f63bca4cdc6a909c21354274899b25464aa425e965d09f63f0c779c49d2535266ea42858f01f21aa42ad84e12d2a247c025899b22d6058c633499ba90a163cb4a86a9123e012c24e84d531c6266c9528ef32539638e8b48ef322cd56be00a8472a53f4aa494f95af254d63263b998b18bbe155ac56c6a70d524a52b1dc26106214eae3d993aa879f0f3cb1d5883874e0c7cb9e5881830a10240d747a38c1e1e8a10dc8670435468615f80d52341610e42d875331915f5617b8266aae31944ab85799aad20d22b82c67d0e2d095e0598256adc31684ad7859cacfb1d8407c967cadab0f9c1a44e538d42394a680c09d1a02142a870c21303a52d4e02398b090ff10bc09f887e927315d42b990e0926b24d45b38b4b0a2e2d4a49ac93912695a0608a8dbb050238c2ac8c1eb03f205d2a98c1ef07ed533e42981870c1e095aa1dc5ff09524f4e32c95910bb94e1e266938690d7219ca1d445190d61142893c7e3299d42d642797d49e6302cc38382f29e5b21acb824f238e0a2d12227c41507870f0c2274f1b83de073a78bd3892add0e3e06c989b071d3c3e15f809f2f313c1613d827d1f513bd6c2191a8937729ac534802c937326ec4dc802c9dcb137c26e90989db703ecc564ed18dd212fa703c31b1c0d3b0636986d70d2933be78b820098371a3c340871e97f72fec60d8cdd063a35625fdcbfb19de30ca740c4d91d0134f669e8ca50806320269ec40d07fe34f2755c23326c6283a748d7310b6e080408196309ceb157c2bb90b29c731c143838da89c2f1a3c34087169c2b1a3433f87169be35624b66897299cf10dc0a78ce71b971ecc1ce4b15ab02073a4c8c4fb2df502ee01c81a501750d46b7088b6847f2c5477a8e91047e0b9c1678e151be108fe08a8e91047e3b0413f8b151dea10e44c88dcb1db60d445ef4dcb886a51ecb4c8ee509aa37c24c8ce91047e3b0408a827f17ce0d4436c899086a33a4411f8ec106a204540fe8437087231641c083a71d562bf415480ab2a61) (q (ReplayFast.packedGroup 6 0x17242e685bf1392519455d54e1832256eaa5fc31f29ed52e62e294b90f622aaa0e9c46508d204fc0a081d2a9731714a58d7311555522e06c8824a81f0ce46e553f58d3e63a2951c4cf1515074e52488e31555062e0c5812303a54a7e10a841f03a5335e1e094f48a93148c38094c080b7335c2a4843927ea17ac94f8863109a016ca57529f8d924a7cb63936f2b711b36bb0837c80b717ac36686f300b540feb71903e80b717ac366940f2c9210e466b846500b51b36a1f98df2719016ec6f86cd26de055c95182c52bb20fc402d54799ba64b02a07c1432b721da29fac6c11b6a1524b7d95b929160364a4e873b2fee4a8c33d82c527e70ee4a0e52a399ae119495195e6a77f173c57d53918b9e2b4a9c7c14d1e494e0e2e78aeea547055c95193b0a68b2034403884ca5535f6c32152a7843e500a951c4390432020c10081070146612270dc4fb1c354a86c4d855690d321a4a7043a186720e8294fc6c90f7a36d294dc16f03a12f262ff86190c222f22948c0d10a5603ba946cc5f17ce0c74651518bb0e62faa788c4e7099e3c4281cc61b041251ca78ccf19207200f48c54f198076010c84849f98d921ec46da454993f21524073961504b127ee401871693f3152429596fa93ef13942678f0c8a931524b0b82588bd71cbcc36454990c647cc66b806b08ca1b04b7d86d51b6a034439793a50eee1ec4374928d04325194077965d01561c2472785490bd6150c2f68453276e045411f849f1e3227dca6b82790f0927de4fc89f70c2227ea946c8632dda007ca7880ef31461dc40f5877b2ae147ce110811c8dcb1b94373884ca3df1dcc1bd51bd860655fc7205169a8e21a54375938c87db0e5c1f6514390621e02885c7b32c6943ae37286eb29fd41ae190832518a53f0eadc97a71f851136ae3844d109935b659f8d6d1ae10aee15d873529fd3f0e9cc830c9f832194a884f858b9636aa2a3c547096b05443b840d581aa12d23cbc78f0f2e1a527aac12102ed3bce77990ff0aee442a779c5790af64baa774d5b927313ab62a3859c9cb74b0c2b092c89bdf44642b9911497ff1ecc1d04b71ae66338418e8d669673190c31f85df0b39231e37588c69343023c05b499b883e51e249bc0d131a92466aa780c2922f0a44a6b48cfac2e2ce215ac3d91bde0ad2466c3d918b5231e72082c1013e0c4225ac4b5117d22e6b66936f293a4ef4a5f48a98dd25fca43ac8132f95201606783108eef0344397852b117d1dc63d885b68ebf145c5b846698dd63dea2c9c8651b8114ee0a596bc89ff0ff4a3a93f32689090e1fe824305ba5ada121c9a122c20ba4834410f8f7a503a05ad27720d60b6c8f7405f8b0e632202dc0e70401003e00784e709aa4a2c270928d00b646f4230928909d24a4405a810f0d86439491082e700be090c00d80a704e2031c9c6424389ce003c02d91bd09aa4a2c270928d08c24a2412180690eed121637885e5097d090e273800f016a439402d91bd09aa4a2c270928d08c24a24910805f09d24a4408786c3007208fc75680ab04e209cc11485df0bca179c94782430e22080432e875f2855090e910823121ca119c11f8ead24f6090c073820126ee01248b2869d050a3ba2121d70b1b95017e01c827705320a4c14b8fbf22ca49ec02f824288c313ecb92424382c201f2114ce03293a12ea087c23108ce02ac0f881f700da028429c85df021e00b403686c3019e037c138829300b1016e00784e7016a439401c84e1251a13a494884d5251608a402d80a109fe14e425e93990bbe1a0c8f997c1251e5e7c04684612512018443a88cd1009016e273800f049a090c02d91f309aa4a2c37a80a727220b0a02dc08d09ce1384007928d09aa4a2c12184fd09e2016c94480610d76117411480b521ca00e411f8ead09d24a4491097d505ee2334463891710ea4e0c24280f52f8209542d185df04fe156493d87cb3135090e27384e1001e4a3402d928909aa4a2c9cc91f3011a018422e8229016a439401c823f1d5a13a494892212faa0bdc46688c710ea4e0cbe082550bbe09fcafc9825285649ea02dc229001e139c05a90e500721384946823f1d5a13a494884d52516394445484fb0d82122475891f312aa168c02d801b011a12ecbd385d10bbe5f04947846110ea21c4466893727525f54bdf853a816b139c00784e1251a13549458593237a02d43b88243251213ec758801b097514e605084ff0975090e00784e7016a46f427484e7001e4a44270928d047e3ab426a928b0a72196c3b895f904864a3c2d28e0323e622e425c86830cd122e603086bb09ce003c27884851de62462402d7d524411dc600784e709c24a3427492910cba196c29c823f1d5a135494585df0bca179c314928f0ee213c427d84ff251203fc35d80610b4a201424281391232014c45c93bf22c91dc6273800f1d5a08fcab3928f0a72135494587712512169446780a1097a19a633d86690eed233e756823f0ee24a2407f98c5100a04e4b2080112f4e54846774805847e3ab40b78777893a3efa3b8d5672f623ac4bcf8155040102d600784e7237a14e4270928d047e3ab4274929109aa4a2c05a85d10bbe1794947875f275250ac94a927b0ec215843b893990a5e47cca5286d9244209fc17b8bfe8ee313c427d92890d7601842d28e5b09091d7e3a984fd0a5d02d627484e7001e) (ReplayFast.packedGroup 6 0x324885893110fe292a4dbc5150412061c42c93c11353102c50c4961805600840138019137123aea2480ae91c712a4a2d48838816287a416c27d04f23e9a29ec46708d252ac0d68a5d2a6a2ae20d6c207030e06b21c5c7d310a61fea0e9c46308ca14f40e9835507164a5424a929c871714f40e98883071654441aa846308d220b48b2906d251e00ec3b098a12ccd20b6232882d092a41bc2678a8e905b118c23284672516125494b438b86aa0e2a2d4c93f0c9216942d4882c87170e2c232846708d2125494b9167253241bc94e86a30ec2532c5aa438b88c611942348961251d074e29e949911c60de41d1888307fa19fc013868d142e0f344df94b903a62acc1dc8a49071623ac47f89a908fe02bc16184212af526a610597c52c7e2ad21c5c38b2a3e1ea4a5848e3a932220c4d489bf13760d2c348802b08ce11a44db846508d2238c0a58aab02ee08744ecc5c3156526ee1a586910056106c1a4814b043205da4d4c883135126de1a49535083219024d4d5110b8e2aaa29ec88306de0d8c1ab846308d226a44db85a51376459483690e524f600ecbe08ed702ca223c499853d0cda59c41429220937726a424a89b788c6119423392972512459c873906f24fa42f43518ecd28a63b5a4d4c46308ca11a494784952531220e23488830abe15e44d4836f06ae43b24d4c8830aee157c231846927f20d54956488388c611a44d493f906aa118c2348883251d26a6231846906de0d5c8728563251d25be2fd846308d219044ed8a91153a167410381872ac20444730492583ea2132491c6a3072523d63d9839a866f0f6419b937b28b921a6097859c8857063c1f943ad885e10ac1d648298d4623d22ccc12f0b3119c601d86708e1702f4a7f46ff8dbe13343854665852609ca32fc33907360e6441d95308be31a8c12045d78e4e1c94519951b150d141e41d88310f9913ae42d977e88fb20ec40e44598bfe5872057d7310a0e2a140588a7914d60884232846708fa11642838a85016229e4535847f145e14442968529150229bc39380c9095255bc494896f09d6276430680af10521be4413874289d711642838a850cfe1a3431a871b2e6511662838a8514d611fc517867f0d1a118c23280ab08b2544cb0180e31502283438d83190e0a604a22cc507150a02c453c8a6b13b218342838a85016229e4535822108ca119c22c847daf765d3c537847d14e511662838a85016229e4535885f08fe28bc288852914de55bc254892b124613b427586f908da11643188a7289ef1814ab784a9125624a427b8941129613ac32c855f104e175a29bc1cb0b39141e28397308a6b04ac0e745078a6a27643148a790a0e18cc53985370a52119423397ba8a6f29ac537847d895211f2283ca6b0a6a27643f6850710d22a0470a87010a6a27643148a790c16119c99b84a90a5229ba283c53513b218a453c8a6b0c16085c3f6846508ce1994aab8835150238542838701265a29bc99d84f3266d14d623285350be214dca2f8a808be329f4104885114d6188c23f8a2f08ce11a4537967b0cb2252c4a68929114225b4ab7956d14f254d4529988109aa5b8a29bc53514fa0824535862308fe28bc39387010a46472229ac46508ce11a429a840914a654d429b8a7914d6188c23f8a2f09e212a4a2d8943125a5ebcab7453594d614d4b1f8a808b6b1194233872f0a4e141a29ac46508ce14d429bca6f0a525eea29ac47f145e1c04393884f0c46119c23494df0a2e29e4a9a8a53216a5bbc4ca447f88c6119423384692a36378423f961714de27645428f511502213c29b853514a61f545358e150c461c04a6f851726da29e481c82a514fa17c4a7f86252c3629cc53a846d08f64c1229ac53708fe3784b0b8a851ea22a04a8d8a6f13b200ac01080270032119c23495350a6a29e229bcde108fe585c54289d90822283229ad4df137511feb0b973110be0884331951b14de29ac0588a79095218c4539847d94d629bc231846508ce11a4236930108f629d42e685b5029a26da22cc46308ca119cb99865f261a4c9407184971ffd02c63138924815f26a422c846308ca119c23497330c62189c5398a7908da12a4980930f2616424423f847d0dfa1bfc29a8537016202bca304f51ac2e3d426f0d6171bc23d463988f512e613786add9617141a546c537867f0d1a2a046f08a6b0e361c14233942714f2283453584a90a2e4cc493392f908c6119c9878465264e0b8c85480e3092e40026f0d617150256ec33f868d150a1c64b0b951b14de2834381846708d237842038a532a6a55fc53c4de1ac2e546c53780270d1a119c23492f92c920b14a7f883d1bc25afab24d51b2c2e29bc0158021004e006423384692a6a592453c56bfad7e29e2addc0270d1a56ec20c82c4ae67118c233939714d556eeb0b846708d253fc41e8de114f25294540951b14de02f4542957f8056008401380192afd0e561ca8272aaf71c7c9b1550d86be4d8aa70c7032c8d38fe266932e8b2f118c23487a10b2d17c623384692b7617c40f8883d271926264188454924b119c2348e3e90535434abd898889ef2484492892912a220a427b46298c525382b98ca7d0b86544453a56e38812591ab5fc02b0042009c00c9649895226eaabfc75f1375546e39d846508ce036428755118f625cc2a7ac46508d205342da546588d2)))) (q (q (ReplayFast.packedGroup 6 0x15dc99a49b983a658fc31889b39c2a21fe231846510fe26e444184d51366169484749bb95521c04552488388c611942338469110526e627384cd0b6921fe23285a910d2133c24a90a090d3118c232846926361694982465bac7e26e423184671c2a35bc32d8869141a27b44f486250e02370439185a909522772434c46708c638546b7865b0c6618a445285bf1c2a168c55b8dc110fe21a24dcd4fd0c6228324d9c46308ca11a484f849521291c8e4f186331149191eb1f8865004e18c43128e150042171c4e689cf138a1c042d484a91b8226f2013c5c70b7e26fa010c02b0042009c00c85c7137116d6232846708d242742d290a483a75444348867f0d1a118c343846708d2074c55587231576191c4f0862915722a3c49485b5154212a42e6846d261627042b1812b221d24a6a7e8abf151e1a4433f868d08c61a1c2348abd1c2a1c0450f8e468c8f074c55586910cfe1a343438a110e462aec0e980c5065a191c3fdd63f151e2aac432821d0cfe1a342368dc115421fec494935113b21c5c25480b1157124a6555867f08c61a1c23489b327f20d8449449b3957a2aac231846906de205c55f8e150e02391a3fdc46308d226cc840909506de158c80f472383a61724555464787fa086c057840f157e1e6c1e683748a7b1c0455e44f5951e2afc23184672c7e2af470a94df1ade14a455041d383a613d455f83fd0a6a2aec31988650c4a278454787fb157114d6348867f0d1a118c34384690f421674097892a89eb0ff42fd846308ce11a440b88190c6e18c4315859d13c22aec55c8a8f022208240c387232782216421080ae83a727944f080c50bf6119423381d3015e14d455f86310c562aec55c84f51542034405e850e8a6b0cb4207846308d21e842ce837502220e8c29e958d1339074e4989449157503160e99511018a191c4f089e513762afc29a94c5015e103450c4a1f825628462e689c08a6b2aac348867f0d1a1a1c2e689c1151e2aac4ec85350c52219455c84a91b822a824ecc46308ce11a44ec4535842226ec6f58534937718dc4dd8aaa93b34bd42af92e093771a34343867f0d2253f455d85cb138204ac231846912c31e6c9fc4647818a074c32389611376169c0158021004e006454a85c5137126ee54a85bd151526ae4d58ab30b8a26fa4d5c5bd0b8227224b0c1d3018a191c233846906ba26ac4b0855b0b7a170431c8acf139254d410d89d914c525864d581d3018a191c1ae89611422171450f89bb156d287e0e980c50c8e27944b04a119566279609a87a12931276620180ae9357074c062864712c218dca3289d892c327942de85c513be169c4d546478c8e2584a7e8a0d8b7e277a4b0c64712c216fc55b49618b8e28344b089db043a0f340958f1b292d283632385c706ba16fc4ddc9bf043602bc2068a16914b16fc557487f88c611a42548a9f154a14cc38090b1099e4c6a434c46308ce11a42d487011b324294273930a8b53119423384690b51191e31985a70b8e26aa2d4d3330b4a4c9a2d3c46308d21e8443443c5878a512a1aec87f0b52133c2d340c5aa22074c06288a510ca0d7455586310c4a2a3c55f8ab90c8e1fee6e08aa129be58fc55e4647881e23aa1aec35d135223aa1aec46308d2191c3fd92e5250243fc2b0835d25d524a64dd86da914b03140e988a512525124057840b0b7e285a4ddc087136f5c2c0bd49b388c611a44b7ce75212a158484d4929914a03140e9863111d6171c49448a5818a074c43f85a90b4e133c4d987a10c4a18c423184690b3a04444758a91030e2a743e9819f0bf6081c429896f114a0b9c50849b38b4e1fec951887e8ff711a44d940c5aa22074c23480c510a21fec43f85a90b4e133c54589b38c8e157c2bb9285220e0d7497e47fb833e119c23489b3156652e44df821b015e10043fd8a5a9367067c23384690b7a17044e4821b015e10043fd8a6290a3519455547fbaa6a18ea323c46308d2158c2bc92e4818b54442fd846708d203143238abb15720824a9a862b14ba2afc3ea962510a21024ae188f10222263ca4c87830ff5191e06281d30b86191a441d30b0b4a4c023ccc46508ce11a48c885a5232d169e231846508d2169a323c46308ca119c2348ac12a6a18ac5318a95159e102443f85a9099e169e97285a525bd0316a8881d30bf6119423381871106191c55d8aa32a3629042188941043602bc1038799136e2b2c42b831f13664dac28885a7018a14224dbc46528bd26ce2d4887f2a362904a9384d515291e662318469081e2b3c3cc894b8b3a04bc4a0c5c71391191e441951103a617ec4a085c3154226a4a8d8a3b08ca119c3bb97bb157a1444a5f45a988ca11a484185a52111169e323846508d2241c47f81e30b52169c97749418b8602bc498c6910cfe1a34343821b1257173c4e04929881e273c3d0812f079a0df2441c5d1033e54440e985fb0c7e13d455d8a95110657940574883895221fc348867f0d1a1a1c441487f88ca119c23492ed0b4a4bd227ac18708c611a4104887f09ea1e6443445d9843602ba27ac6910056008433f80270d1a1a1c00c89c1137212a428a892b136611fc42c865927a6252c4158929127e13d42d285d8925712a4218956f0e520324495864b1282169c2ec487f8412061c323846308d2171454787990a2a167408889b708fe02bc51d83c72ade) (q (ReplayFast.packedGroup 6 0xe6e340868f07361c6a1d9ca03004228b41ff840d14562084522439b804228b411a80250d1e0e6c4e98a3118365cacb0193a7145628fc51a84bd10b2083c28a9427147a06243eb943a8737067cbfc43318faa5542197c7dd103d094629182398c3253da010ca030042584c4f9402182be26c41288a29027e220c01088271456269c11883a9078e08e421094c5148a274c197833110fe472c088889b105d0cc61288a2902be26c41d4832f298a274c2108a45027e209c515823106de1e8451b81130c42431c13e882e865f53144e9815f13620084117917d06de1e8485f8113146d0ab611891aa847308d41178231046645c493c91f704724702128c3b3046a08c41cd83991066637211cc2ad05560cc4197823b04720942010c0211107209c5158a03080e1014522944313a5008601094c513a5008601095e5148900864138a2b02be26c4102888302220f1c501889b0042228c4cb88691e5a290a44dc5fb0c3621b451f48838f060f1c43fc235045e0de2434c84f29c1214611a822f025e0de2417c20511360082413c235046610541f981e513120fd22eac19b0ba9208611a823308363d92400c2212c891ffe5188a3f13a628ac30c8a968ff71fec2af856321e11fee87c857925851eae04c80ee8f33214c19084428edb200441387fe8e973ba4a6d47238d860a64a44471780821a7cb3f469187ee0fcc346c6f31cf51a1e06896908cff158c8ae465b927243722ecc853114e110a2ebc5d90bae127c5f146478c8e208493284c324a9191e931926b09964942314c0190fc61f9cc5145d98bae3fa424c8fec8baf127425284a3260506ae0d594b48bab08d411987e907f516d62fc85f30fba190a2d5d063249e139c93345a990ae23222d3c6a50e2d16667c591cf092e47322cbc79b0c710e4e3b09665072515763ab98128aab1c9c78b97ee8a7b22b49b545359e0a3bd2299cc2b0ba90e7e3d9839e89eb136c2b590aa88ff49cc9c3926488d320ec40f4467817a1d7212bc1870c1a102c12b4465a672527c98884d52135118e393938a878b145422c438b817a20120c1d37f030509168f0915305aa48ea0c1d1e122a60b4c82d40c5819e58ea057c087294100ae20c95b680431024a544019aa2200642d380af00420064a488ab30b7e00aa057c5c300570064010846308d200ac2cc8aaa8057006401085c929222aea013d349222a158c98c4019804202bc0138abb2c5a00842cb802713c21a34343867f0d222704010802b08c600642348aab0272044c9a491150163157488940278042165c01340af8042165c1c54021aa220f142e180af004254444a083c4815f54441e285c3004251941224021ac7e0084a8883c5018a118c2328865015e18c43128e1523e63704071818301622b1c561847b0e0215547fd41839c2a118c23289bb10d215540c140b188ca119c254888308f614d2057c865004254441e280c5015617ec2328467004e22c423f8a0d01c6057c057820709ea2ad4299885708f602c445284a9110614d62518ff68163119c23495350162296cae08ab689eb54442df83c488ff54441e285bf004253f4a8883c50c52067c3918865156a2adc3af8532804354441e280210b7e169c54543c5878a5dc406243c588fe03140e683c5015e24c455d447f818a073447583c58d2219fc3468687078a270423f89e509e911fe1e2802b08c60064234847f157e14d455d8631155604e44b045358d1a1a1c33f8691078a24aa23fc68d0d0e19fc34883c5138211fc2e78aba88ff278420788530d1a1a1c33f8691078a270410580c508fe13d62e68aaa88ff27840558625151e2ae4b1f853d0f450f161e280c511625dc40e480e3319910be72d85770abe4b6a1e2c5a710a1031606285c3018a544429a80c50caa54442e1885087171954348867f0d1a1a1c4d58aab0b9627021aec52f03a7034428740c583a6031454a835d03a60314a888abb0cfe1a3423f435d83a60314a888abb08c611a454a887f1026252a062c6330c6218941ae838b018a53d41e289e1157e2ae4057840f09e903161c5835d0c4a18c431980c50d2219fc34684630d0e119c23487a10b3a0d94a2580af085e544443287cd138227845478ab91b821ecc2078aa1149612a41d392b6885f544455f438b818a118c234836d06d616721aec5a70c8d074e0e9838b0c8e10bc2d485ab15160d7410d80af0816285a2d5c42f071619fc3468a8b2db621fa2d4c42f071619fc34689df29fa2a2c23fc71f10fd10be2df838b871653d4555842f13c21feca7a83fd13521762217d63f12510e2e348867f0d1a1a1ca888a111555074ea328ab2828b15dc92940c5828a074c06285c728ca2724122c5a7156505162e181d281f7215c18f874a818b074c32380c5048a16fc07d8631151503ee19685bf0c9217ec2d486330c4a276c5488a9d10ca536445881870fa6291c288842f028a1eacb1f8dc115322a1c2eb884f08f625644ad882f113e23fc4c7893d125a16aca74953901f61db40ee8a3308fe103c4ce838b035a50a40d780392d0916a62df8a8a848b074c12286f910fd09164dc81d32c7e09144d9885f0162229425485bf0a67370454f42459372074cb1f865b0cfe1a34231846508ce3c643cc85b50b52220c059871710261a8c3f680b1114a091445a895f0a6612543c693288a67220c23384690a66) (ReplayFast.packedGroup 6 0x155c40984a92c3a4b8427a92f4830b283c11a8233000e3d9450480210d021a3c38d8a21030a145c50d82ab8c1a58720f1c0072ff2086c11a82331eca175452883310fad061642f9564812b0aac11a8233000e3d940108231070a110c50489d1143a061410481e3065646ac1ef82fd05f60ab450380952882282a156c02105f60bf43228431049e21bc4f788590559078e11a8233000e3d94198842c812b19140108431046a08c442c95cf120e23fc0f1809512b1110e15582350466001c7b28021054e27541c3840b2bca29421c3d7f90fad0e16155838505960b2422143858042001ca2082f9941627d418f86d914410ab6b8a8a0a8557001ca2082f9055a08d411980071eca008450589f505550be61568a1d055a0e1c32282350466001c7b28021086208c450589d10662083c42c8185234a47c48f182f9070a078c483844507460e0444d8a06870f0ab411a8233000e3d9450442ad846a08cc0038f65055a227c1c38a50855b08cc11782ad080a451c2ee97f91041177611982ad080a478a156c2ad07fe227c4eb42ad80420ab44f383190466478a156c2350466001c7b280212b0e0ab44eb45d9845e08cc82b914e8bab10143eb4387846a08cc0038f6500420ab618b82ab8662478a003c021000e0ab415382ab0466306c1c3920a855b0ab4003889f004208bc1198a51062e306cc034387846608bc00382ab00420a9c8a382e10df2601a156c387055910ae90582e1300d0e1e11a823307e6063cbfc42ad85561f5c00342ab855a001c44f82350466103420882ab0856275a156c007113e08d41198a83055a0ffc2058a67085627aa156c0070042227c541831704660e1c50082ad049e293c456957514cd0ab60038021113e2a0c18b82ac870f0f2c11a82330042001c1c382a714ce0fcc0c78029045e005c1b983750f4204e40439458870f08d41188233234a47c48fb838107ba293a003c3870796001a1c3c42d144e214c0038021086208d411885d9135a082c47a86d9140e28841d38727063e5fc42ea983b23523a2c90e88ff0fde0e1c4ac45d9800e08c411780870545110e010822f046208cc22191548bab008411882332f5248b2221d14705ee44d2216c89f14150f7611a8231077e23d2195c021046a08c411991f1243e0bdc8dd4007913e001c505417f846a08c411991a307b2469a003c02113de0c6c003889f0d2608bc340868f04621a245138a090656214c8d58e8f22aa093c13d8a070886241c47f817f04164eac4d743b3afea29ec10689b486570ecc505417f804210c411a8231046646ac8f1921f049e0bf417d83dd140e10b40f180958f524d72003c89f004208d411985d507ea0fcc45687cf02fe07940c785d9150628045278ac513d60c6c1d28207049e001c04a85dd0c1a2a6a04ac0211286251c46b8909291a4fa4bf88aa7159a562c56840078bb228044568a4f07ae0084127889f15060c6c11a822f046208cc70391ab2262468c8d3945d0dc6025419588cb118a431447088af06d2001c8dc45d9846a08cc1f9818f0bb22742003c00712ed176644f85d9081e282a2ecc0211182176412789ee918322b450345d9846208bc89a8235046646941f9818f07ea1f3c2ea83d7113e00844fa8a0b13de286c4e883a50c1e081ca6785d9095600ec35094351b6d22b611a823104660fd41f9883b259d0f0e10f83c2914f093c9f088c10519229613e8faa80435a6c010489fa98a086e11a822f078e086c1b983750f4262fa44dc235046223d21ccc14d30f50e1611a823102760e1450383b50731220e11a8233244a0f648f4486f87be0e141c3895c8fff186ca7b43b3880628221cdc20b075616a2198c33113a21004504433187fe102c4ea42ab94162a0c2038a5084a3288453f83ff14c908963828701144d008611a822f0d021a3c11282310466269c0108a2d14060e6c518833114861c6c192870504a228fc3ff97f9038e07341d9819f148a49cc8b091ed236e48a486f860b0c3a00fc07b8a3d146e046c2ea888f14560aac437805d1f72038caef47ff94060cc434786810e36220a1d9c39b084a5fe2128ca03004228b41988a43064a28c41cd83b304a2148c4e994f70c2e1094522433191360cc41cd8a03045e08cc3ff8a3f0a5a590c857881918351ffe44f833114620ecc0108a2d004a1a3ca7b86190c2e17fc3ff89d2913f226c518839b140608bc119936518362064b218a3f113e274c059861920aa0b2481e489f940608bc119889b26ca0e6c2128c1a91370cc41cd83b314060084516822f046208ccbfc81cd2c8628fc44d94f712160c841d189f3054610940718c1b2bf5226e1cd97f9039a590c51f8a31004a1a3c30b85ff0fff291451e93a7097a509a198c01914620e6c1d98a03004228b4349822f0d021a3c34482330a221ffcbfc81cd2aae28fc1078515146a1ddc9d396e5148a306c2ea87070c2e486c8cf8a2b05920cc23ffca31140608bc11987ff26ca227c28f8a3e8fff00645188a03004228b434986810d1e1a2444d8c1b113e28fc42c8515146a1ddc9d396e513a6175405987fe913f0e6c60d881910ba54da44dca03110708bc119936290ff1754213439b8766280c11782330fae0e6cc03887f05925e4a43fc22f046620be51291868faf08bc11987d71042209e81982cd228d208616482df20991f5e11782332b69))) (q (ReplayFast.packedGroup 6 0x2c524d7c019309126ae00c958293530064ac049a78032548a4d2c0193115267e00c953a932f0064c53498f8032628a4c4c0192fa525de00c984692d70064be4496180325f624aec0192f6d256e00c975a92b30064ac2495380325ed24a5c0192f15251e00c97c29287006464f494180323d7249ec019299924c600c9628925b0064b15492b803258c2494c0192c1d249600c954a91d700649f348e3803251c2470c0192bb1235e00c95a0919300649fe48c180325092456c019133d227e00c942e82fb00640be489b8032504a441c019281521be00c937690d300649ba472180321c82416c01926d100b600c802c8d2b006434a47ef8fde0b24aa947efa29a0b3481d47998f3241023ebd63701511dee3bd85e10ab11c363f8870c8f530c14c07479d85be0b8484c479985be0b8485b474d807e1bf63b196668dc71ec49c7836f0f991ae611a8231077223d2322d02b05b644ba31ad0671d6117c60f989248bbb08d41188bfe8bb3101c43445d5881a1e622cac60b11c503ee39380fa8b1b103ca67455d8a5234022aac22f1d55149e2888e808a2b09e478244f78fba51b212dc04304b50bee3d682fa89eb010c2f844598772503a222d3af2d01110e08496d4885b00ec729442b829262a2211c8670f390f8e42c976287bf27d401043db8136571a06ac73301a90f1600c82f5004252ea1c3c6c528cd0e1601d969c8663608cc61432b840a1d3217ec6ef27850bee3429738855b187c6d042518f5a5dba0f1c5352262454c1418f6e82ff08bc1198095b066456a012c425000f0084119817f04a20bec15391e30042094417d81e3012a001c012868f062e510c1568a7b274e29a425e8a6d284e0f1453b42fb83c6025400393a7000e02543478025097a509c0bf8021046208cc5078a13143612a490291d105ee490a0f1c32b012a28840f1817f113e282c17e8a1d2b9e241c4a9820f000e1a04347871b141e1fe430885ff142a286ca8082fa85fb0cac04a8a2103c60bf40bf80070d02009434780172a2614a438d8a0f097a247c973924a865705fc119802104a20a9c11791470d021a3c38d842a85fb025444f825102fe001c0108693005208bc340868f0466005c31a86370c5e1c6c23b855705fa0cac153896b241248042b681c921990cae00380950c6a17ec44f817f141628845078a1d03c6148ca7b42fd80422ab45388ab107c6285217dc095000e1a4c01493730c5e0644a3f88230b1a4382128c095046a08cc0038f6504a20bec288951305f90bee01082350466001c7b2825114ca227c528831f14aa05fc04a8681004a1a3c00b82fb14c2544c31a8529097a295c48f942725ce155452f42fb804208d411980071eca0944532889f14a20c7c3938a5502fe083cc2a87051411094611a8233000e3d9452a817f012a0084012868f2c064e9c2118a61097a0cac5048a51284e0c5c52f85ff29ed05fe04a82350466001c7b2817f0a22544c12882fb07fe0bf49d3832a85f7227c04a800702fe1444a8982fb14f629a49d3851514d90cae5308a570a2a2952128ca0f012a001c0bf85112a262874291851514424e9c50941e3812a001c010831f2886282a0bfc331134a08d411980071eca282401082510e4e1cfc04a8431045e1a04347871b141e0e140f183db07b20cac07194431416215c18f817f1f2a450473691ed00ba09f434e86fd0d724e2a195c019046a08cc0038f65066228240f183d9141e1a3c34082510e7e1c6c04a82130d261a2400b832b0c6e18bc23b8a152dca11b4827921109aa48320f1c331141e1a3c34082510e7e1c6c11a8007012a084c00b81e3065618dc23b8a1508da4a4c007906c83c70e1412882350466001c7b2833114120254010822f01c6510c505831f22a205fc41681e313dd0e1611a8233000e3d941988a0904a20254010944311060c7c505433184a21cfc010822f0d021a3c11983190e36601a128c095046a08cc0038f65004a1a3c128951306620f7c9d38423070a12f4a13838714a2083c53043df804208bc340868f0466299438d82a72b250e161988095000e0944a89842d015608d41198f650042009434793a7084612f4a13838714c2295c52a8a5f0192588c27b83de84a3025421682350466001c7b28021004a1a3c071944304a2580c9d384bd284e0e14bc68681002e247c010822f04664d0c1c38a51062e1572216c2350466001c7b28331085a5104128442d812a08d411980071eca00841178681004a1a3c00b9603274e108c48f84bd1dda509c1c38a5114aa0c5c23683e107bf18dc52c438780420ffc5348a7b14da116453b4331812a08d411980071eca0084012868f14122884b0193a7143a284c25e8a0f284e0cc21c2ca09143a284c507833188b2286a195c1d703aa4d5c9cb859510450bf65328a550a46298217dca7f14d2148c53d42ad800e217404a8021004a1a3ca89852714d2144425e8a6d284e29dcb0e860527be29c210dd04905a240ba0f1c007046a08bc3cd83cb06e902560f18095070e27420f1c2350466001c7b2809513aa008411786810d1e078c4eb958713a25fe438d8d7b054e17620f1c2350466001c7b28330830b1a0434486da812b086c04a82350466001c7b280210d2600a434080250d1e005cbfc81e31412282c50783312f8e284c25e81852afa590c2968a1508ee17ec3138d6f1436) (q (ReplayFast.packedGroup 6 0x39c06f814b07825364100894114c20fb449680a30339297e219821f1e5a033c52f94a51e5a561c398843301461f0c2264a79814608024a9c3b512a517d625e84bb0de217d253bc0e511d529d635288ad30311b2642186c9318e12324fac9f502ce058c85f49f59ee605947a741ed83da27d24e0c1ed138114160f6850494e707b48de4a7183da4a6a372c1ed0dc929be0f692a094db07b49a2444d83da11321f6c1ed07d929ae0f68cee94d307b47874a6783da3a42532c1ed2f31298e0f698b694c307b46734a5f83da3dc252ec1ed2f41296e0f6989a8edf07b43b74a5983da5ec252bc1ed269929560f6952082df07b40b74a5383da4f6a528c1ed2acd02b60f680ac949f07b4ab44a4383da5772475c1ed11d5041e0f6810691af07b446b49a383da55aa032c1ed00c926060f689a2923b07b4a4348d983da500244fc1ed285521560f6889e909b07b49d4484983da4eda422c1ed27c503fe0f680fe906f07b4426420183da0802342c2070802632ca55465383da626cb804651967a16f459d464d8c9a194462085c5187919462e596ea8c9b2bcc57a85bd15ed17f64d287cc8b2f07b44fa848c8aa72f5c521448387ca0ce475d41ed83da127c2414551ab464ee2241c1ed092a154c32996fb1e0215440f686530aa65bec2cb8df5007a1934297873f0eae3a5c78382e709ce4d0424189131dfa22344c08e768b2f038c2a9455183da11ac2fe88550aa2157c48e41ff80d20a64a8b41fb849e23620fac40f121507b60f696a30aa507b632885530b2e21240ff864d106e0a841dc87231cb207b418885c70b9e33ec623824f1a4907b62cb8837079a194c32885530ed23b8c32697cd0aa6165c41b81ed1cb20ee439141ed8b8619442a9884503f607b415081f52caa2bd20fac5c30ca619442a987691dc61264775884503f607b40fa80e31d2637cc13c8e3b06be0d940e78ed31c320694b2a8ade8cfb1a1433e86da908b165c2a885530c9a194432996fb1dc621145278d9b0b9e0f345ab4a4f8c9a194c2e1847b1b2921162cb8837906e21143e6464f8d7622aa2cbc5fd10aa193432787a10b2d247673c8f028aa7293c2a98a511b99154e2358495123915462fe88550aa2294c77d8e2b0abe154c7944a538aa217f442a85770ac238642a98eee94a307fc0f68a4a949f07fc0f6849d123a292ea6a80e89493449c34a491d923a37442518ee2948b1d8c34f94cb277119963618664946f1b0c36d44c1951a13023c4c6a13061181e49186a32a863e0a300c31f30a917f6303864d0f1217f40fd81ed148a59545a545fd946e18042fe4a47874e344a522c6510c9a21f62e38d888c0f181c30085fb03da07d42fe81350f420744a6a85a08c0f181c2e1887c8c0f170c5e845fd8f12193432785fd1b1a364c3038d80907f50845a385cb1af918062fd883f106e10943cd881e8bfb180430985fd1b1d18066c286011afd290e51f8bc50c022efa51fc6030c36363a51bc7890c9e28dc51eca3d0c2a600251ecbbf0bfa2eea51dc68b0cfa1c6a3c4c789147a19343298a3f098a132c7258a3b0f1228fc51e864d0ca614bc26984c5149528ee52187898c9e194c3c48a3b097128fe51e864d0ca628fc77384d71c8528fe51e864d0ca614bc51f8f0b272a137c6fc4a418d5e1c6a51eca470ca6193c52284b9147a53545208ee71e26135c3ab8f0a947b28f46fc875709be3c2a523c6530c9e291425c84c509a613442658a470eae28f4a6a8ef6948f212441b8a4f0eb929165228a471492131426984cb149f3bac525d3951bf5292652286e9148e3c2c26f8df909ae4e547734a478eae291651d8a43947a53545208f1309963bda520c4e309a23b9a51fca3f09ba13447854a3f9e26131478e4a3d947a38142698f12947b13a42688df8947719ec3278653282a12ec9dd8a3b1dee13a46f94a3b89c613947024a378c9a193c51b8bcb178218145ea4a378c9a193c6ee82ad1b0128d6239847100224f3a519c6171ff90e3e39d865308720e3a518c843106a1cdc3998a2f944e1f3233bc67715ae100c56c4a2d8b9217345a54a2ba94657dc1384a298c2e242a513c79f0f261a52512d6cd2b11287e3b186990fe61b843c5897d118a237c15a4993853a5142439c69f0afa138c3f888731325286e28f94f69433556cad598808a931c9c2a44a178f621f32508c22f04621f241514a0d8e025cf24ecc60f13b128269cb8554940707cc0f5987e940332bcc388b0f0b8232ea4fac07328a927ce192985493db185c3fc486190c21e9c210881e93d71054ac349e9814e1bd4161441d831e107487049e78f6613aa4f2c725064a1c14c2a49e3881653da4f0c0c12dad277eaf180e893bb02fc060886893b7150cae5862b280927660c39477133b21e44ce45058dd21abc360891f0022004c246848f097e14143da87e5276e213442d98e093af0b7c01a83512fb90006000800b0231275602689d093a71f7440e49d181325cea4e7c007086a256c41680e101b60cfc1b983f7107e03fa4e6c84f0e0257124e4c58929052716312866303ce572a2a4c6170a91270636182310d4e1f149d4876f0de61a524dfc6c305321b6a00cc01922d11e5e00c8796937b00645a949bb80323b023c8c0190f2126e600c98b893670064b7244538032114a3f2c0190fc91ed600c87b4832b00640ca49b18032) (ReplayFast.packedGroup 6 0x1cc442486690d4a1d5445693a103e213ca456c7570eaa1a9433487310dd610e400386c311c21a54ace89a29093057464f94af02ba327c39888210dd60b7c16e8439000e1a943aa86c30d2a1dbc52d908d21121c7c3f688ad1092207c3db87231e8200d41438eb50ad615bc8408591203936663aa86a50dd61b0c34a8a4f0eae1c8c14c88e1058a5364af34d7b8e3210e418286c31a253476b3a83109a27269442a4c9f9976208616482dd02ba527441093952402327ca1f972524061d5c24995fc993f327c0ae4d01a1d61c6a64fd0eb2cea53fa279c9a30d2a1afc056871e82bb3664ac38c9f05ca057468984f32d6e0b2c6804cdf9f02128ca6a918e993f344c279815d1bba5ada1a2d4d522fd05766cc8d1309e61d5c0ae95d3272a57f46bd83450596337c150805b0926452a1a2cd1302ba4e54ae98d7b1b321d5cafe834509423dd21a2cd1302ba574c9ca8d7b1b321d5cafe84f30542016c68e415d9b32344c41395d10dd60d146748c9f0026006c0ae4d9989e637846cc8dd09bc3344c27996b71bc20b2c1728d01a29e39246804de19a265adc2798ddd9c6e461c1678d01228d37462798bf90542344c6f082cb1ba2574c9ca8ddd1ed937862798bf90542344c7ba8dd12ba64e546eec4a31af537466898dcd8d4a387c4134db7899a3376bae8325063233725fec2cb05ca453a413c82705960b8c8164abf957e2ff26bdd17f05964522689c4f305ba0b2417082df1a2635ea6d0d4d525d1344e2798d131b33087c3e584549a270b2416e84f31b32574c9ca92011b420a846894da185ba3664ae982c9272a48045fc8757093e57f26ccc6a505ba2084ae886eb068a004c00d809f02ba327c38d415d9b3205745fc4d7ba4163b748458d01aee639ec379889e99cf35ec7f24c9f8e9e574437588c70146327a657ca432bc5273e1da8e2c89e732bc67389cf09e635f2657c4f319ce634c6808da12d6d13ce68089e9139e339c8c198d3195e36dcbb98e7b01c6631c34191852d8e13cc8c04db79a02339cc6996b72ba21bac009801b013e028c16086a51b3236dc38d4ce79a02273c1708ce71b9a574c7f295d31af5373667382df05c2634c68089cf2116368607683450eae0a8c5fc4ce785c2634c68089e9139e32bc6d095d32ee639ec07192f9318e1a0c97d96c725e213ce2798ce717f9368616f82e131a634044e7908b2ba21bac009801b013e028c1608d991b4236de3a78c9e9b430b844e782df211632ec6804d9997f202243ab8d8f843203ba6becf7529aa128c8bf4d7ba9aa0c221a2c6c3000e574437586a50036028c1608695068a1f8c1fb4343808a01a41a14bfd97fa30721a1ce7b01361a0c1a182be9a0334044e79147059a40cc1679187272a45fcb7a89cf1a02451c166903301c646141679187272a127c8bf4d1d89264602680c9cf05920b84410920b272a48046808d1389463e6a680c9cf05922084170920b01c657f49ca849f2401273e16e82cb05ca0b8c4e7914f205a4e548a48d0101c6128c7b64d01a72a452424f914c99bf12847b649cf800e273cb4386eb0582337c67d87df0e2a26944244cfb8d4a1c7a66fc9cf19771bacbf44c9f800e1b44352875513461a524e7c2e5193e10f416e82431c92337cbb98e7b0de6273cc698bf910c658fc41b95a70f6232ea4e7c2430136273c15f4cef9486030a1a1c007005a09d40c983430d21339e04d82bf000e0114040895b0d220cfc01649cf8db20b9416e8243193e001cc6989cf1f02059c2518b1f231e0864028898899bf09fc145913d03fe3e0264fcc9f05ba0b2c17282e3228a45ecae990309977170c6104caf993e0a1413f828b226a07fc7ba4c9fa2e20b2417082df23ee4aecae99074933326649364c2b90d24f125ffd16326be49da5f1d433302249b25ebc7210b752f4605e8854977f07ac0fe80ee95a314945684b579066210c3ae4b55820a05625a9d6a706f12c561d186d32e3e0de256bc31f2fc92b4628c8d1c959f479c92f4acda2be47ac16a9272958f1cac5634acb8d42598a563d6052475251e11a8947105a041410049a180762682562c7b12e692b0e3c885fc895b1b7c2564ac1a3be2c5a55fc321062a337a55ec0bd084d2aeeae882c32f3a1a0c75086da95732ae42e385c315c22da42078b3c95732ae455d840f16ca173c6d64abb9676173c6b54ab995be173c5e94ab7a2f248d413c91c4956b09fc1429138812b57ec04a47efaa5a02ac3f7915b05a647a2559c03b0df917be2f785f09563093c42983a530d21122557c43d1a1d2ab63f285f695571f943294aa9886a18a441b4aa7967a2ca457b8e0716392a962e385cf19f634946238e071ad5222601c88891bf92a8e0c9802c896f1e8409783cd2caa0de4428859b0f9a21dc4d284b710d116c62d8959695431a94b524a9f953e1254965816522352a7e960816522212a7652995e29537417c92884c9249d2a66a6a96a301d92a5e29593a4952b084403f892d0402032c06d892503a12a460f49540951f10dc0a58200951b0864067820095170adc0cb955d271900663578018950f1a94bfb4a8590be54fa541c5ad0bc2178c540c83703da14022b3c21d029a05da036c07100da08022b2ca810aca44a42be91128acb15942b39118950344948954a7dad9a38b41df93bc91c31b0c391875511c21a543db883687db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca5686c31312270443187b314aa091c1bb8aa90de61f943be87ea915302bc0ae86ab282e1b6c3618df48e130124125954d10090b2e0ae80af28a2535c7648ca9002622a4ae88a730eae1c24057815d14e61d5c76488a90026574465494d728a20b2c1718f39209e12848294a73915202bc4358bf8915302bc0ae86b1115227463ab975293130ee4a5648a9815e057435886db0d862742365cb55040102be36c80ae878710445a042cf892e22a2123c0071106268a113c73511c6077c16240af844e057414e8293276a09241e18a9d015e337cb85839f048e33544c34247ae160b94171843d208e3d2c539835920e20e046868319199502be54e83c3044e057414e82470d9602bc4c494d502ba4ed416784a31b41262607294d502ba4ed400389e9013626247298b1f02ce3f947ec8db71fb902be3658227015e05749da82cf2cf2128470240af82ba4ed4ace97290d960f0c54e829d0d220d640578d7d163e059c68a46cb8d96535417282cb02ba089c9da8b991f46128c9084b9981ca0374a6a82e5153a089c0ae93b5048e026c15f80c31486063c6e680730df51b2e0ae969505ca0b2c113815d276a1b2c9088fa309424862365c15d276a1b2cace972907862a74113829d1cf61a446e686f306b2294c4d180af23e62c7c2e78b99081610446b94a9d82ba0a741498007145f201442188350e721cd451748a9a5e20b9c841482fa5d20b9c8404709905e386490384a1059a421a113c6d3044d153e7e492b3092e4ad2113c54f044e05749da80ed0eae0a4c124970f100a091c9c096d91ba220bc2518e188a9f1b4c2a745b19e7e41dc24b90788a9f05741498249044e4ed407687572e1e20141238e1507865b646e88d98844f4e540ae93b5000e089c3ab86d12e5256743658a9d0a9e1ddc6fc454f848e092404e86e90e1253b44ae86950a9e1c7a113c15d0526327cae983c3044e4e5414e93b5048e09244548e4b01ba039438d871d2e1e1b9c3cd885b103e5c2427596690402396467180730b61338e27587b10b32143c297964505ee338c1928cf70b7e33f2671cce10b7e338a72ccf9b09464802729cfc909464aca725c15d11524e549da82492e5256743658a9d2e1e5fccc6386831bf312342eb4d7da57212947e446cb83d607f4078422785964e540ae829d05264ed41238c9f0786574c36587570da25ca4ace8d7d0bae10f46fc82270d0e12326fcc0cd153a07ac0784227a72a084c11094ed0eee357424682269afb3e648fe84a123f11b2e0ae8293193e574c1e19395053a091c12486cb01ba039438d871d2e1e1b9cb4684eb0f36216c6fc88470f66207c0dd81c904020ddc0828a648d970f0c0ae93b52b3a175c3608d7d0d96084c724c0f103fa5ffa66ac15d2d2a335466e4e438dca1c7a71dc82d125602a2699cbb5080a34ca71bc211039d38ae18b8b9a9c33420416692009c2b5b64003969f1be65b5a6e6c09b1b993816b4a8da091d323a408d4dfb8e4253ca6fcc0c301321b2a6fac007019e0c44aa688e30496004c02495452db2449a6f9c12312553746ae88dd1118d373673d86f31b9937863728a6d0e3d3776b6c96d69ba30af42824dcd92ba583415f4cd593d2387c66a42cf9fca0b3c7cd4da1a4020b3c9744d998d9635f61fc87e70a0935ee7f282e71e8134769cc8d6e8d23026c34882be905f3e6c1668f408d9720bc1928baa872b1b2c1ca4cdf99be0b94171907e9a2b05947ac4cdfa0ea0b9c95d4cd5adbe0b9c8424cb9874e3452539c2e505c641fc5fc9027015e6082530c92b01d120be417831914c120be4178bb494c333542028b969493093408a820110de295a4d1c79b10b62072417c411080a35d4a3e8d328a0b001c1248a4885bb09cc4d4886f04010576282815d01c60b746be850502ba038c53982dd05ca337a1a2c01d135d05760ae8a61068a1414539882f0136033ca5793eb0622553439c89a30db52986282834501c20574539882f0136011418289af06060a643918e0d078229821a2ca730a0a0b7465c82e51eea4614250834499733e04252919c94e705745398c9fa95e2742539c15d000e29cc352875709e65c3ca7f4a738a0a057464f8a73294a03844134a73993e14140ae8cb92a9e01144d7843901c253fc3348a7303260414a40871c993f14149ca82dd01712ff60e281bb040120be16e8bfd105d22b6456840d08162f3a4e8c0cf21d63472424c0e5109122b66b484111761209e398954f008a26bc21c800714e621bc391450585ba5adc41386eb0d4a5ad445682e305ba5adc0ae8439000e40ec64f90352d463cdc4e8849b206e624c282939299cf1dbc527837a993f0b7445682e32076327c2508f36993f0b7445682e320765adc413815d0872001c67387311b32327a673c00709e6327eadc96fb092640da4e8c2dd1b9a5ada456c2dd2d6e209c37586a52d6a0b740ae89d12b72461464f88ad1ee9327eb7d96a32302124c8bf49d185ba209cb5b815d0872001c18284f31b323dd43ab88ad85ba12948c244f38d4a1bac6bd42dd82ba0b7416482e105be13cc845920b0136033c45694af0622563caa6978f19ce268e41e8007008a0384040895b12d60fda456c2e105ba13cc16f908b1b4222b4071829925f6016c24992f0915b128c7f24849809a29dc4e8806c9043056410044f382ba001c41086eb193e) (ReplayFast.packedGroup 6 0x1d5410c86e3062f170c18b83212f2d1b463678aa910aa109a364c0bf039a071c0608a0312ee21a454a4483817253545fc94192bc6120c071852b1d623b8a18bcc01062e3082241c0b917f25064431963f0eba2a5cad39773157e1464afd43d581722fe405783d5038e0134061809d0eee578ca6a95e71d62120c3ab85d6890702bc1ea81c72bc602e45fc804d018602743bb8eb12bce5354a0c8ee287ab02e45fc80af07aa0734b218ac087ab120c1ea4633ae065672241c6a501722fe43a795e307be506405580af29aa5bb404886cf09061c4c68944838d9e1a943a787550eae109c38f89890dd21b242eb43d581722c5c241941907aa0594745448381722c5ca0c809b0186011477b43c99256532218cc0db01fe20b2173c3fb0fc6337a16fc7bb225502e6b0980b884a7027428740b981720f2405c82e701720f2412983190172086404380af090601340e3836b0546093408a82df04c6033c47580ff29fe00b442188352a9a238c55e809928c61f3216fc0b9010e02bc241836b05461b0c16f4483aa8e02e21dec6c314ad094e05c825307920b9e043985a85c304b44a542538172021c057825301ba0b8421c94a5295e0a5c424817885c302bc05c808719fa1b441e482df877a0864043898d28b20a8c0fc8a5684a70864043972901260d844c640b981721a9436c8d0101721b64057871d101e2064a728edc81731b6418c825301720a641508a2e817302e436c825305be4d940678439063202bcb85939d2d3e1b4c36b88e52b721cec14b89c10e56128c3ce847505c2050c41242e188721b5c36987b10ee2215458a82b9084d0b7e06793b5052656e4472425381721b6466e825326ca27a417396a30f3a40fc17082df1dba1254be396fb21410b9e05c82530db22c7c9ce86d702c6128c3e084750f39094e36c8cdd01721b4cb4a93b51cee5b64057835f163e3b742e682212f8e2194a728ce10b2e18cc173881102ce0594059836b1e6902e605780b9276a0a64150808101c2036c129843929b620149f588eb0e7222a2129c0b901c6038436c811d1db902e612980af01722194a7281cd055e578c77e8efa817353543698253019e10e436c8319015e02e4072852f293a56e439d809b10920a4c14b826104c62704771986113560abc24183788173535412996e7055e578c05c8efd85265c444ae4ef793ea0b8466a960684a7094c77b88651df753540578ee329ca370475881cd2bc53bde36c8edc9deb39ec04a4eef873a3bb619c842684a71b64057835f05260d4c47a825295572aac41b4253815e013c129972f06a60db41af85072cd20fec76e886523e6539472581cd055e578c21381591dd71ec427542538136094cb394ee7860a0a8a771cf7905c21bea76ecf5f163d3b4e4de8091020d3b363f187e713753b0636087b8931310d441b884513113aee42381f90b71049e093802c817302e41708eb59d6a3fcc24f90049d6b128c25293149cb3128c3ce45b18f3a125c72c879d092e5f4417090a085cf16c41738d99a58e3f5424b92cc85930b246cc84930fdd091e1238a6885975744165968701960802755c4c3214d3a5e2e18b3a9d271b9438c4a7f8b8e36aa18cc021063229fa748c0bf13553a063798e809d1f011404e89b90e42041c2db4a7f80420c5c53f42cd8fd25d42164c2cd05920b7c8284e8b9d1647fc164917a9d170b84baf49fd94ba030a18ac02106320c544fe42e580360b926cccd9905920b7c8274e8187d60b0273cc3fb084d39de0f581fd01d139b64338a549cc307b42474e5b80da09b20cece4b14ba067272cc2df232938ae10981d099c333846b3831719ed20464088e2b176920461928319172d202e40588109c33382c0f48e189c97039406e82009c3333a43418a5699c30c9418c8ce09c2b217470a880911b1385639882f5004210e4389885d0e2a2024702c7b7106d0d1600d83449bf320fc6c0472d90ce500c1dd872d14a937d620a8c189ba3216c52a4dcd8e620bd4010843910c6269441b4db7a0d630926d0c5c7188d30561d38c14923b24741394d99a6aa4522166d037059a452a6bec57f0ac935ee2b28583267926263f18694868b00441a244838906262268ac36f2fc1343632888cf1ac217146b246518ca2172c2e08d6a99fb0dac1af817899c754a41fd8cdf8fce1a5266ac16702ca3d9a64fc56d0b0642ca635ca5b1733041ca3f4b53a03e40a42b590229023204441b4a9daf7a447a539d01f204e13348104a719ace2d741d38d208f7715e42bd857526411ede3dd87b70d29209641788248bef06542fb43d587aa42e24c4c2c50d160d224c3c6f1106d1e763ce919891530bd401083e50572289c1bc482f8dea51ec51397608f8f19ec7bd47c198d6404c17390c08f4b1f043e3883684230844538477d8dd61a52228c48306f10b96011815885c726f45a942cfad4e1672165c3e901463902123c3e904010576404880f106d02be003815d015e0b2c12386ab276a507ca0b80110026014c4c395172f3a0b0c15f8abb0d061bcc21a86db10c6227c554817914aa11443d88b170a5a2a92123c2cb02ba02bca2884390d564ed4a0f94170022261c4548731048e56e475882e3105e0b3c6bd42e382ba02bc3559417059610e44c388a90e62091ca0f80112b723ac49da945105ca0b8c84c87a51e95091ea0f80530d56)) (q (ReplayFast.packedGroup 6 0xe72125c2dd254e218c3a98a550daa1b3c3d984370db208cc37986290d2a3dec1609895058a293c134801329b2092c0448a2f05961b42175d22d22a60bac91d479da47e128c7d542dd8f3a1b64a0c82dc8f7b1ef428049eb9d621ef6b96859685bb1e74a6a80e3015e0b7456084a312950b76367875301ba039443186d904665a6404d87bd295e27044248caf2c225af47bd801d2bc61bcc53282dd113e0dda3dec7bd01365a6411994d50ea60394b0a80dd01c6218c29686d9015e21ec16196730de62aa444f87b11d1663342158a7683f712a40fd47c19bf642123cec6d91cb25144296852b015e4ed4a0f94ad2e160044a578eb10f8213fc1af879d1e5a61ec74547c18a56396436c941f00223ac4a5694af276a1d4ca28822f10c614b40578d6d155218a44f587b10f861f04745ce8b30293ae615f82e514d1396672c93629d1f30c42e18c2e9cb3396474747678f421d9a747c52b0db202bc36a8e8f312652bcb088011123e604c7bc82ed20c2127479d4e8f8ea6385451788630d9e14b436c826f1d02227c3e088371e5a2b1c3d88e8b954a2a9c2e18e9715ea0e945934e598d9e1b64a448a2f295e039c06f86d90ea60fa270ac0af1bd23a8c1768e3087d33a041f48e052b1e0b0401195e70d160f340bb834903f221341bc4e05886a0f94426889f06f10fa6119804706c20dbcb3480ff07d205bc051893087d30224af3806507d20afa6fdc4d526a536de33c96ac9b1f363c17782d723fd363e95d82db23ed35b616082bf0cf6004c1254d3d821e34d6b9295889a5b04bc3b54697828e29941bc42d5b0ca0b5416d869685ab40c416a904a9a030b0475c82be873b0d4c1af839c99fb416c91d82ef245913fe27f80af2fbe51d2657c6c32c225af4657494b9296495a560c0af306d1ef604d823301ba039429598a515820b0c008868309190e860ab87bd074133be057981685975c2c73b969f019e0b2a670c0a3058a0b0c0c98731135d2eb61ff840d1759337e33b8ae499bb34f469684071ab52fe69ca9834963f5a54c1a4b17a0be0b5c8f24b15881610442028d349583026cb398dfb19dd2afe0578e6b05b23a8a413d2451f56128491f4343904e0d0a55ec0af1cd60b447184a95815e456c16891e894bf124c92042e981b60384a2f8777152a3a3cc68421b815e297c10d82e905ae450210dc0af04352a56a2f877731a21ba43da4825ad0e2092548c0e701c6001c4ac95ec94bf02bcada4a538e261c544418e04945f02bc121915520ba0bb4925480990121b9c38f4a038f6205624d5d39512ef02bcc1a494b815e602a470c0af153260d2233c85d08cd09160578244904b02bc73595d51bd1130e54d84db0986418a408c0af2899203e495969e816b02bc05a475b815e478491d82db20b51cae82c82ed24511b262e78b368633038418c45b182ca059c7a942cb84260b2a2d6c1f903d602441af93b502e511360fb871106210c8e051971886432bdc2e18af4862b0b14c4a86c331390b262d6883681730ef415140af81720b240578315064a2fe218ac4333112219c3e18482815f16c40678439064611349da936501720b2418a86c906221b0ca4480af07da363a057c0b9089a16c406782c90d920c443619489254e0c8c9da936500b602bcaf395c714aa219419045b1864611349da9365059202e40578bf91d0210ccc4486c9113d1136191844d019e0b2405c86c906221b0c36d86ab0d5239649ce444d864639dc16480b9015e2fe410f988901d20d7c3e180cb26ca5e7422642c9864602e405782c90872033cb4d94af0e6216c4352875721d6511407680ef11c2385410984268b630b24a5786c3294a5a6c0678439064602e4c4685b12a5e0fb4a4445b190c60b24a5786c30e62529405c80af0b625224af395c714a916c6164988d314a02e452f88630daa1cc4a57969b019e10e419180af2d3e1b443d994ad2c224e74008891f0b610c5e05182c48597106453442c9864602e405783170d4a1d5c07694f12ea6016cb51872b04320b2c164472b81720c8c076805b2ea6579c55d82c8862f0c8c05c80af0daa218c54b872b02be58fcad38abf0a321d6c3a9879d26ca3a043e0805b07320c5a3e0ce77113e616a3cec35f276a0dac548952e8eb70c8c05c975328651cae43186d5064602e4057872b0ea61d6c219988906be227c74093648eb702e419186d510c61cac2968ac08e5703b43ae97532bce5e74c0743d5850e0a0489d432386460f341ea43dfae5205d2192d0eb2fd10c8e05780b907be1cac3ad4321ab120c9419083231ad90c961928db68e575a6c06784390e551d6eaf1875b07be033c1ea80b9077258443648310864b1e7419296f08f3b2bb42e28c208eb70f7c21c83d5015e529439884f387b6227a16ec2130372030452982dc89071b94bf443df81720f7c5fc83c707a90f7eb0b80b92c7e2b021ead88907aa033c21c80b907be02bc27984830e57084c05f81b901821b8c18894af0d911b8e361806d05b913ce06786a521d65d1418894ff07b63734279448387aa033c05c9419015e120c364831129fe1b0c36d867b0d52553c16289192bc60f940228273277a123c77146c9aa9a5e3a241d4a5295e1cc41ed86c31232578c022827309061d6c52a4483a7b25ca4419885d1ddd0f5605c8bf907aa02bca0c83df29aa1b24241963f2b4e) (q (ReplayFast.packedGroup 6 0x845038e07141512de0af93ab12aa213441b851916721eb425b947f27f2202663b8c8f1c0e318a398c3cd00551b4601588630eba1b449ca80ab276a1b54b1f802519f6263ca6886e70e6205c4048889e8e632adc55a8dfa8da3218c3ae802b043203bca788bbf10c6020c60d8cfb12561b943e18f548bff02fc060802c87ab0f547c782791efd16e68aa8dd3247d14b654a8b02805714b405e802b0f6610dc29689810d9e1b5435c8d128a5b00ac43180250b722a5c2ff852d0da25c9423346d18bfe00ac2968025077225cc52f45ff90c609dc01585b90d9e4f6436880ed145600ac2dc88630eba00940638a970bfd1b460128277005616e4431875d018e4f6454b983d0bff58fc36a82772ea600ac01283b929a237ea2dcc6d50f66218c21b8e4288cf562452f4315943a173c4d641b382aa3a42015d63f10c600ac01281b3129d07eeaf388d90fbe3902015c02b04ee0094b1f83150a2214ac42c8a5f0f6258d44ed85b90e6207ea18ad63f005609dc0128315295e1cc442c8a5f0f62276c36a86cf017a119c38986d129a217fa368c85d0eee1b444d981eb0fb255c2398d63f004a270a015c7310a5a218c012885914be1ec49bc87310a5a009452f87b100562ac442c852b0a22286c21d82770d9e2b142a185b90bfe0c6c6038c691452317a2ffc27703f516e63a998a5089a16e20fdc5ff0b9e07ea398d63f04ee2a6418ac863046221eca528731311a43ac9b8880906292a66a5780251532270e18d89c295632a542e78ba295331b5443180251532263ca6898352df639624c7c7771bc64e92422cc5f1c0e31ca17dcc79049e31a2015d63f0056330413b802504261b4452f82fb14be1ec443183fd000e263c4228be50b9e5d9a52fca5f19562c3a368d29128be1b44343402b804a00ac50dc3ab074a2bfa015cab1000e58fc660813510c6084c0128a1b031e077c01595e10bf618b4c48877729a2242c5878cab0f6221144c74ab1ac7e106450dc86304ee009450d80c706362ac45878c69195610e4a5287b1106e1bcc18a4ab1804a173c5fc8b050a3e242a50dc02514362c3c63c8cc7041601ec220890311862ac41468c69049a52ba50dc5cf17f2286c5824cc1804a21669b385cd2c3d167e200859e8bff2bf45878b05160e2c3442c820f2efa17fcadf4cab94be5c5a5fccb130c2e2c125f2cb1308062c025d1d50f198d2af6091813100592a56589840f15a9297e2e185cf1615293e72693c6944b041c2ab49d1832624c23aac4a5149d1c7e08a871f050609ec6dd474f86aa0d5c2ce471f822a371c13e8e348e2b011c88481388d2f2f9457383a717c1191e24c94790739126624f84992579146620c812b0d2e05da0fdcca118d22fc463c8cab03f633021a1cb0300f62f92125c20d1605043e512810e804b1b6412580250d622742174cd2f080a2ec2056d31328d6425a012c24b015e2e8c01293950eae60d2012c24b0e3e1c54389885d17460094ac38007015e038c1a1939514be2af454a874f05d2517ca6e8d130d7e3784b2186471aba0ffc0568d3b0a3234da38fcba3049602bc3ab8bf90db22e8c52f8343157a0ba4a2f94a503fe092c9ca874f0eaa1a943ab80af0e3e1b9c372889f0f6258fc7124a5f9746092c9ca8757004a02bc746923f248a297c174c24b0d4a2e8c01280072df601ac174434397460384012824b2ba60d0ca574e79800e07540eb8047135138860f780a910dd343e2ff861916f130a61ff840b1749307e30b8e20833306640cb87ea981f30a41d48d0e8d972bdc61283a71821137e60f83a7181d131626f84c509ae4242221c4430d95363607f8138837b16842ce81bd0bc618fa410c06510412f26127948c8c1328f46c68d810c122f0251ecbc914793136626860d16f538863118b7a9adb109c9ee86408a6f18fc29b8638955310d41a449ab815226a40cb842691631cc4c1e402584961d5c01289ab01d920264d28aa8804b00945d180e104964e5405586cf0e9e1d5435287570db202bc31988090e3e38846b68a550dd2057c45887230eee1cbcb6380910732227c712ce251d1e396428f85131871396692d849524a1389658a8dfba2b646c413d9234804b2e8c070824b272a1a943ab86d90e2618cc6b68dfb04961c4c9ca80ab0d9e1d3c35281c7012200946894dfbaff226947124d6d808a02acaf396ed018601940e38090974735b412587570d4a388454c8ba29adb092c3ab8bbf0d9e1d3c35287131a262a641198ba39746127c3f74cafa26e3eb25d6d5e32c212e8e057905f22ae0b4c8f24b15893e12649264abb800e1e5c40e4a77806a3fe2397c1c70e5d1246039814d09210b461688fa291c303fc083859c8e5f0d5473c42cba0960b6483a424b84960b2c53b872f30da2382168c2d11fc929de1258ea0949f12647ed42cb8596092c47042cb90c61b641659419049602bcb51875d311a5dcc5678095092619124f5d1dd23b6475a166c42706960b324a5c91327711b4603596ec8c8b02bc4a5462990d200b407f81768a67126424f9188873b464c8c642fd962a2eb45d18407176d0b5616a853305120a0c3228f9085bb1bcc41b42cb84961b6407694f1276a4d8c51788630daa62343ae8abb05fa0864af3424b85ba1ecc21b852b0db202bc367824b0596038c07294d52832601c4f58cee85974d8c27f93b52e16) (ReplayFast.packedGroup 6 0x37ac9da87c90e46515c3958a2f0b72011c1a7808912562acc033855b0ae604e41098a43036e563c46b8de91d4a39ac7518e311d1a00ec3f995788b731cac517945730ea16e4446925720be455c86b8d092d2d1caea2b834b06c261d4395874d1ba640bc8b0916322a21e6673493408e57515c67d87991a0e4ee4487895f2cb61cac8a84ab38b72223482f915724422acc92c4d15960a173464e4d09801a3aba60ecca50fee3ff2606ce0307a6397a18dc31b17691e0641e878112852fde4f4936295d30c7c5fb83a715d12bc65788c0d074e3072575c61b15b9244e4d78bfa88072bac2018afa89bf137c54c8d090752233a446cdd3205e458c01e846f1226243c446895f0006596c0d29151069e42ea2a8cdd3205e458c8a090bb007a15447334c0bafd634525e7d0c5235a15b48d94bc795fe302a2b9d8630aee15cc92a467f8cfe42ea5d8cba7179e100c5d8493997962f1c2e28adc8cb724e432d857b24e907eea4496a110b607ea6fdc1fb00d137be3cd871c9bd700946f1c6a52d161b6a286c9430a1936de47183109afb417c01c90d697370e5c1bc431b96de0c6c5cd4b9796de0c745cb4d7b804a2b3a187c0250e3901a6b2880692c9e033c1874d6b8d165c125ffc5a10b3a18942ac4acf815e5b246514019ad3600623ccc79917fd2b360578acc93cb02bc56747d78a2e2792338c0cb0fad045e105811685a70b4c33849b1800e26c201ac287006902b628880ac9abb0c0c70c4d3b804a5c3a51fc619147d273630589cc8e2f160c38b417f815e05fa12bc0af04ad2a6e2088a9a9a6f215cc064b258b0661e255bc0af300d2a2e0578fd691835a6c46042f1815e0bc2179c0af05e509fe13f8b24908b2adc42240d381a62a2a546c4391519096e057825a888f02bc223456f8ade59f208bc727310501f62068116806b00d403e4d35804a5c72472c02511c92a6e0578f3092535dd449440c7815e031a515c61514562f2a261c4c31536498c26790649a0f455c92b82ed20bd33ee05790bb21be0bb480b42df8ae20b7a3ddc7bb1bdd0b3e167837899cf46b413d915685bf15dc16f4ce18abe15e487c4cc78b3a168431685588e9b496491091570e9a435a57fcd0715fd3306918922f092648d2655cd731aae18746b24c699ab6186c5d744c5815a4cbc85684cf262502b626280ac8ad315a46be931c9837306c83494eb20c9306e60d925109ce49b260dc4e109b6495a60acfd1050e45e2556c6430c7e178c2ce49c98bf22724556499faeea267a607c49d2579301e52d85b6948f291c5a54be5874e347a5d1cd130f2e59a25abc4cd25a10426084820084ff0454141827f1b852c9608a8e890502371a591c23f092a3b0a26fc4df15e52c566fe957727952bfe59b83a516452ade08a827b04fe38c255aca2d16892ac675184e71bd12a661d583a51649126624c92c1092a4b2a422c84502292a5e003892a952b3f2c2738fd494df303c5a04a53982a2bea515c61f0c46369a19fc33f07e5274e41189d30c7528a67dd84a324b1287659e85c71ad527de57085c717a527c62e38d9a93872b842e68bca87df0fbc1bd49a78e4216da4c7c7e52a6526063098d5a929f083459b43d587aa3d142668f4a87ab139c267900084fb0f547db91b504fa457a458d33d1af6529c2b246158caa57a430a48a5820e29ba30acdd90c2618545e246d58c2e18645db468793ee37fa056c0ad28d63aaa2f5c6170c2235a2295c5c30b9e2d1a015c5cf2be1009636c8025005627c401285eb0056229410c852b10c61b5434388b08a5714acb798399029a5bec0bd4687914a0864343898e9163009401586d9114a58fc5f882190eee170c1cc8bec914b58fc01580250db2567a42ed7250d8225cc24447779d625beca95475d9a6a25ca398c0e701be0802389c9a7113d1a1e3bb92910d0e4e9ca7745eb879a0f2c2f546cf97ca2c0a2f5c02b004a2b9cb1f973684e314ec10c806d151a09c229ac51522a63dcc14091328a33455445291aa87d32e8c64a424784de36dc136402b848e00ac13b83e90d9e14ec398898c892361047b743e984ee00ac123873107d21b3c10c868709210fa6a0c941f2e160fa2248c5150432616c0bd94d509223de228ac5350a2a0a1c1428f8887d3014ca504247805609dc03f83e910ba091c1189651116207fc3619611294a294c1f6875c848f52bc1f4802b004a4eac0af8247108e045439896352cae61cc11f846d0919091e01285eb0d9e1b54015815f275652bc9da83e910ba020c03f8219004a1cc428c89a71a262154426868b0e262d5c40e80df0c52008c4a782470402029437b494f82d621ee1bc841b06910fa613b83e911625944015808300fe218c36781ff2c2214eca528a8d14aa1bcc67048459d1209e471a43e9804a0fa42f5c0c70bd61d4cb5186d1962a39621f4c02b02be4eaca578219004a1b54b2e83e903f2045411f83cd091a11b4b2a987287d30094a57802b2756057c3688731091a146436a965d0eae037c071852b2c7e08641f482012caa25046f59397096f029425d448d908a322a1f4c02500564eac0af87310a324ed436786d510c605ac0a383e906fa339c1b987bf13120d221f4c02b010600949d5815f0e621464434814702d61b3c03f86d10a5612341cc86d52cba037c07193b52c7e218ca57821904ee0fa425b89aa8a33)))) (q (q (ReplayFast.packedGroup 6 0x19421980670e121152033c01f2dda01ac07180651096630c08a8437108e10e42198067004a11545fd8493108a130c77f8ec718262bc4574847b181230841c085bb2d523aca249c02500ca10e422a8433003e5bb45fd806b01c6212cc6180ab2d46045411f82a901221e14351825b08da0da413c88b50986257c759965b1e3d1156032801f2dda01ac74a80e31d365a8c249823e8273147cc334065ad46007c07180e12dda019409c88670c66115209cc01f2dda01ac012813901c61b42084c0af021126be1068548930f009412c891d818e201246cc19319c5235e06182e513f922c63d085a09153070c0dc8200821300844f7831d1441041608281088e9b2eac69998508ad300943a6871c8acb22c42b285810ad120be0c8862d1c551fa65398a9d09aa139c88746ad8d5a1b944fd47a991ae3e823d2c71509711da603494da8bdf17bc4524717a73216aa378d36307ca28ba2d5c7170b551bb637686f1113d1d2e917857921a51c563768986899330cc2928c30898f031ca7f8258872b35f4020803d202d0d1684984d326110c963b48db50e6e631a135ca55123908a6057928c83f721540ae80068273096406383448113031c287401fad46007a024c08902720124834413989c2131c8314089a0ca498c26a926c80931324933401f804a02240fd801f00923834c448708803f07ec0448025311209640fd801f02720094114826b100a1d2cadc88430e6a1ce46b7852f144e58ca135ce0d008e08a40fd808900b6579c00f8139004a1c8c3d494ff14366224135832506fa0dcc3d08a2706721bcc3238a00864b571c4178a55291621942974229804a0c920fdc089004a07ec0248e0d078e1c220fdc089004a0f1c12c83b92212579c21c81fb017a1e6c42d89af068a2014a7f804707de24720fdc0cf078e0ee40fd808900b602bc88495e7027200940638a53135e0d1440294ff01ce011c1ca94890d060b14af082292f8e21949cc88d927ba4e5c1f787a10c8108a621c852f0a1e08a43f487a50e2907ee1e383b90112009418780bd04b220140fd94fe898714842898c3a87c30b8c2d34089abce007c09c80250986039c1f096151bd61c5c2d58aa9115201240448e0d00ce4fec1cf87170b561d2c288987b05c61aac25e89a50a5213ac55281bd154e1e84b7081350b8600ac55c94f716752bfe4159550915304e46f595e709861c5c2d58aa907c24fec0739615004a0b8c25e852915fe4d8c51789e911523f0a57fc46709bd22a63918e0d03fe09ac023949d1152191a54fc9290b4d0f861f08049283d1c56b70885887c31f241f081390e2e16acaf380250e2a5f1c17184bc8e2b0f8454f8715008e0d840448a2f00ce2ad6c3d8a5e8e2b04e41f083b90e2e16acaf3802505c61c8cb70874b17ee21621f0c02527de0ee409c83e1153e130c07380df2212579c0128ca914761c749e88def017a20342878dfb0a5e201454294fd0c6257442ab8715043663149fc986a953f130caf38139153e1c5c2d58aa989f63974b634a9f80d602240238ef10986140488495e70272009470d83e1077227e46f78a3b0e3a4f445368aa906f5130e09c84c3183600949f74a01815e0964a7f93991402308a529c0c704b2286ca7f4a4587560e945954a0189be2954ac488651401286eaeb8d1c92531e6c42d85fc92273f0c606487d87a6380a38bc7172ae641a238bc4cd0e2d1d3e06394fe86370c6c5cb832716dd1d3605e8a6c8e2f135482f469794a629ba33dce0f1d0e160c5224647a93a51eca4545b98f6624a22a8c20106060e7a26fca1b0d2d04e6b518138837b2c9c26f4139827262240de448da34e46b48628717237106f609c8025037a1166b7f978e85c71a0c33d86da837b00945678deb027211642dc81bd004a0b8c0248e650d56383403386db30f60e7c3d7848d0f42137c2e685bf168d1236b19864685c737ac09c81bd004a579c17186a70f421b6c4df8683100a0b0c9b1913f2b1212345f342e39bd604e422c85b9037a579c00f850705c6191c4328a5515fe30bc2e38aee85c7141c3d8958930f6582c2d98067008e0b8cc3a837d1c0a4d8c2a88b628c8f191cac486518a5621f45a5464795fe4e0c36541bd88b20094073813900d627e4bfb96fb31a2022473284eb0f3e14a4023966906f20df428e874f037a18d22dcd05b245e00f42dc8495246116e682d923b00d65bec4c88e6509e248cc5638c888a3b28b455a85cf1b01116622c86bd02720094b7e86a70db5116622c81393111116601295e72212116428e804912251476012813929e21164323805b30f647ccc61851d100a16e467f451d80b647cc70680470e9a147454f464780b653c4012987b23e602bc328864688b34ed422c4b63a4ae417c8ab90d72d2e05940068c6688b337ac09c8b63004a53c4af384590e462014368806b2fee5bec044879f01a25664023987526c61544673869688b30e7c22c81ff04d653fc6de86da96c748bc24f92348a3b24d46a883ab0a392c9e686864d2f460eac1d285bd164d286e50d8c7107522c0a559c37d1dda0de21f7c6f32b8e0fbc162413982720f1c6bd46518ab61944326832711af235cc158b6691af17047c2488d815e28023a6cb4d166e0c9c577472b96e26112384c70904b116e62e185cf1d2e2d8c1938af4869f156c35a4139ad464424af3801f0772) (q (ReplayFast.packedGroup 6 0x22e414485c522c21ea4381941b16c9070eb0b96fd015e062403e828328320bb4361823107fa057409b827f0a4e0de42d8826b039a070c0dc865b00da2804139954f06760e5c01682010aa2014406c8645159a16845a284e3047509aeb7e8507283216ec2138ab304d61b3448a4527adfa141c057941905da1b0cc7285268b7737445d64527838e2754af1872f1ba209ca141c15d015e0a0c51794510d56123624684918946125436d86c11f5d12360579257247e0bbc82f42ed8a2a1242165c7c50f420b2c4268a510dde289a165c6a9316a571a141c15d00fa062405782cb28a20daca0f836d06a600bc1769875091a0a0c7dd94371ea659fc7d342ed8d5628da165c18902ba0b2c05782d59a0e128c168cfb91ede0bb479d42cb8d520b8c36d84750ece247c36183790026391416a415d8b82062413f878d02b908ee4678b5d0a4e2d4203ec23b0b760b4409b818904fe1cb43c3883f28a2507ca0c835b0026005416587650e3e1e4c3cd87a10f7e1e0c0038a27058a4f9436083d30aae4b5c67087a900fa233a41fc78704760baa3c6c6a70f7e1f143cd8e928f0f08ec003872d0d4e195a396c23b0b7602bc1be94190e5a33f23b2d07725660bbc963472d847616ec1be86ab000e195e1718a9e847702bc11d94510adf3ea4167c4a3245d091632b8b4c847716ec168818904fe02bc3b2824507b6026c29a8fa921a6454c99f8033047627047028379247a59cc9b0856f246e5a9c6e8872d072e22a4559424584d20912135c26b059e58423b2c269158d1c7e37786f310991716ac489fa8597363c165907e8b77375c2dd85c505d51a164d1883b09d517162e2804d038e58246eb85bb048917166eb8ac70b7716ec2e0c71d000e1a9417189288b77062413f836f02bb5bf40ae43a5ae963562183c10506910b462e78136859f219c55942698e3a1a9427587af0db5080e3b295db0c7506f607f9742826f062413f80af037a0b3c5b38b690e060c1c09b8b5b05a219f42dd85bf1d6a2d84288874712f624242e08e47074a531459e97a3081a540c4b99589277a37c410182690c6a06443bf45c1815e1c0c3a3897b12122d6c4e3827f074a53140988123167a507cbd1840d2a063e449d88df102ae080c36182691192523c9d1889a874b02bc381874712e225b44278ae108221884b7183a516661054c6943a5967a3c2457f97e4826f0c1c0de82cf16d22d9c3818189015e1e8416881370b763ad445885110bf61d1c4b8896d0bb22ccc1d286ab0db61b0437d43a586fa106420a83a48b7751443548a371f2104de5b38703015e04d409b8ae1283e10447c886c30db61aa475a85110e8e25ec48495052c2e2cf21d2cb3d15665e8a183c1bd059e2da45b387030e3a286a168c1bd0e390b3e0de818904fe1e1c17194230b4e0c1c38183a519aa0eac0b383a9059e16ec16843a58f0e06f4a1182e30b4e0e940c445bb86e21c7a1d2c3070e061712183c5cd1b490b463d885072dfa1f3418388671ae2342c38193bd067233541aa8d31080e3f92167c3a902ce0eac1678d0d19aa5314b2083a506e20dbc7c08f9105a24cfc4e043a58a0e5bf4686886714aa1e32167c7a90e06369c2e08dac837b0624275879b10761ebc3d887b3037a2d9c5b08b290db61a9435586a9147216fcc428425083610845ad85fb15c22ccc59e82cf074a215c0888684837b13ac3d987b10f5e20ec3cd80af0f0e1ea436d86a50d5628e4c428425083610842fd8f09138606f468688572fe216ec48381110226228cb0389f51df235023c6cd1f0b8234922ddc5bb12721a146a045bb8b8216ec3428d468f0f06243c382e30b4e02bcb008aa30b891e1e3d0850709d61ebc3d886db0d4a268c328842114fe1c142e283ab1439171603d8fd4888f1e343368786860f35cc7368d28831329cc18381890b86111c57a85c90a4a1ec457984eb0f422bec3e6826f10ce25ec41f8aec888f173c1834189ae922be43d085c50a0e5bf4b348c490f6213ac41b8c5710ce304c61396c327e656949de84471832352c627832d11fe0624a1e4aa382ce3ee2183ca7315ee05940b38c5305c617342e38c41188e1e843d884eb0f9a31542d388670e063d9c3658c25026a4fcc2068306953b02bcc474a73815e29cc2e185cf15f22bd42e485250f622bcc27587a115f61f34137886712f6361c5764a7385c602bc57b8c530b9a171c6208c470f421ec43e684eb10ce31542d38c250e063f5410597f1094a294e482897504dd049e09b8126943702bc91d4a0180da545a32bc703169d01f605793e9120225b4206807d0cae57fa4fdd36f2d7a61ea456c4a3092a3f3241fc909088d1c7e38f86a70f8a1efcbc786db106e1b0c3568f9084df02bc381874684db37c413696cd04de05543dc47bb8d525fda0aec2e30d4a1c6436d86bf02b91c260678ce88a4f083c39297e488131c0ca1142eb815e0baa1fad74d2da102c61fa83f7056e2a8a013d349004e15d405842df85be1eea1a2c345176235a42048d2e898b52f440f40ada792149c05643459762103c2008d44815b3b9498f84e1212d019e05684c500ce0d12319c6e50b4d0ab61568bca8b772f4c2e08ae08927124c6fc44c38aee15849724493907e36242e08b4a88f722b465b8c8f081e2e2a22acda72836367a033c4e52145019605982f0803f007c0228e0d004a) (ReplayFast.packedGroup 6 0x286e0128ac89403009452649cb804a272a4fdc02514411ef642587bc9357006c4d549f780523b4a4e4c7e513910676072819c9093382c42449f5810a38ea1f6c3ed275518d631a966c844f089cbce4533846229221cec5330739277642d8aba81630d0405849d98e4a33ca43dc1ef03ee21ea1ffc3ff174d0b5e05782d68f0f1e1cbfd49cf8dd65cacaaa49c782ca059c7b040a181420b94768432f90be189c19747b59dd227a2050c7b501423b42494c26112e522feae68348859316241644145828a458a39bd7ab1251142645f85090e6e123a4e1c53113b12636920849d1f55260611f84951d291ede1e587b682eb01840ba4385a15a466c1c292168f5306543d4406b80d614020a2c561028922c642f94e482eb0bdc1c8412dae1605d4090812d116125de06c8e2c927724ec251989e92773eb424e924c92730a5c51b480f847e128c6e14679a5d64bcc24b8fe681b3527433c40d7b0c2035c06c848a8cf3203cb9286792ec924a66c9860d1b61245606e95ee92273ba472f48d791c2331a164ca5b05912326a4e8e03291523061dc936e824b5b6409296d69173273cb66460582864ec471642ad947a181415646d58daa31a2407d49d2e4a2304c16830a82671c9c3928cea824b0494099880e916324aca9745c393ee173c2e18ade915b0414532461d9a1e3132234c83308d1070695284cf20e506de0e081b704010b26c5d85e10592187243dc0a90e41187652d94828c131824310861f186918265bf861d16e50ab651e82ad0c11218e29087468c0b1824302861f17a920fe3088980902f28ac6ec47b9a9ce1d1a3dbc3cd003d1ed637498c0876f0edc00f47af8efe47bc2ab40679da218ec03347a98fca17e23c6cb53193e616484d47879852321c5d74783815e416a1f4c3e90f0635cc2088bb28f0710342058bda8cef220c40e44898f6e547204fc09f14f10f0e1e1867715b10f0e20583c288531224245868308511d965898c7d19311cb66ad8d17074e2d3a371cad5074e2e0a35fcc8b074e31ca34bca471aad196e32d8b0e8cef1034572465b992a195e1d38c788ca702bc32942dba0be0b6c8f24653a1be432c16d90168b8b48bc2e28fa885af416c8f082d724591916053891285bb5a6416e8f7a8b8b128491a45c183ee3882050c0a10401116622c85c109ca139c96e45c1a0fe138c83e45bb86ee04144ae44df99ba5b72246c4df091a138c5ab44dfa58e4b7426592d2880f28742e78e96826f04dc5a084071659124643d837c891b4b1426892be88b34b1c96284e920ed100e2018aec88871ec4bc143139d821a543da8c06850b0dd4b2c837c83c7078c0c44253915a303c7e5421d850a0a2c7be406f80de636a0a4c67719be2d042008b3480fb37ac03e405380a63b2203ec25300fa0524a2886a9004a1b6c35f86c32c66078c10e98d92921087635486db0d82219457398d90cc6079c3dc85c717d9052603e8253004a110cb25945902f25b14189821d02f62a3c1368dd7029258440f18bf317da2f9c37d87010b7e2fd4b228bea8887123403e845704a614a4221807d004a2194a72848d0a52088422c82e308ae15bc4c38259159e5abca7f98990b76308c008970900d912368f9807c8887137c3d9885d2c6656243d0913e859745b45f942699fa2058c87b425384a60094134404b9e76012c7da425380fa094c0bc94910b22094cb62945900fa08740bd81490626592c13681791bae54bc4758cee84a701f412994510d52535451793631c2a0b2cb1987af05ab009436d425380fa02bc012848d2c661ebc36d86ab05aa009403e848d2c661ebc36d86ab0f661ec4b3482530cfa25dc432822101ba53940e695e311ae110c0268378891b094c1b680250d4e1efc1298459015e12342488d06891b01f422b886529ca073440b87a11ad9094e01282e300fa115c43280af000e094c24696330a0e1ecc4d2881d0b821aac2e2936f30261c1c5e3448d804a02bc35386db0d861714a0c848c8b8b00941718459145e2adc04d8805058517065378a450d2d16eeb088fb10f6615464e096328a6b132c93342eb97fe5e243294253815e0bac916923b28320bbc82d407d80fa5b14a978551004a01f418996c502f25164026898d043211640a6853504da094c061455180fa0094b62937c8a6b071c00389dc8a4f08cc38f8a268a2b145462385bf188114562e185c918790c4e0f581f902f509b63608e6080fb09b4352807d062a195c431831284db01f452f88590f621e843e688632b3e09b40f194190d561b6c360970b0f7109b603e88590f42297c3d887cd10c60b8c27586c304da27ec36d846710ba50740ab86a931be52747bd947b2d3e5eb495493968677456c7d982892469078e0f185350a2a3daa190d4f719150c4e52f88590f624de2165c23305950bb63908b5484e71cec13942838a0e2952139c0d9062509ae2d89468847702bc2b741c38d8624ea03ec02500f9062619085cf1b410576af894f6826f10341ff8b3480fb01f40c480af0506506417681c30f261a9c0ae8137000e0a0ca0c818904fe1b0c34a871f156d070e141941900fa062405782ed026e0a0ca0c837506fa0404026800702ba062413f86c311922adc04d802d2bc606d40df86e2826f0a0ca0c815d00fa04dc0c4827f015e0bb411886c303860dbc1ab87a10f36289c2d8871f1582))) (q (ReplayFast.packedGroup 6 0x16845fe872111ad051e0578851170901fe012807e828b5aac64c412d804a031c4028120825302bc034802523a504860578c8b2e42328a084cc8b12163282049c3d502c61fa2045c2f700c20972043cf3d001e3f12041c0af07e101fe05780c7191e32d4402831f18c501a6034812b00fe07e410c8f2480ff01a409583cd00d201fc05f80c1004a05e46158087030901fe10c80250126020c0c2810900fe0f340778069043207dc065892502ed020e0498069043200940c2867d05c6042404180df125a1cc40b78211151e05b471b87230116578421286a7144e1efc3e2978f144220dc160944f0bca258208fc2e3030a1a94ba283e1134a29b2084c025012606140964093810e01a408480252d3e5c2c06580cd01261dac094811f014a249434797e9126e2822049c0872e16086404940a583962a5c0db40a3906a20f440e40698212086401280a300d220e40fc811527360294043959b079a59a40bb86a706e25fdc1cc8515164609ec1ce406980d2033c0518219014a020c03f82f5004205140b881210c5105160518069014a033c17a8021010e0864041807f19ae051c0a28628828f029401280870432335c03482f500420b8c0b68a8d032e0c5c3b44069814a01a40b583cd004a021c0c28083014608640bd89311256052a034c3cd014a07fc012808727560614084959b043205dc0a3814d31a20664c44806883330f3410c817703ee028c077417b828e3d520a5ca6301dd0516067876901de0aec15b8f7a82431eac0b740a5814a028cb7440a5828a001c05180ed014a013409083c8828b0864051836107bd0296051821907bd028e10c8025014610cc21c843703f20454052808701c64ed412c867d104a0f340bb8e89108a597c5f083811d0d029605184390866042401295910ed61a2410c80a303f2357a051c511021208640ad8025079a10ac0a58083010e038c06f959b0cfa0b8c0c298890c5205ecc688b99283e092405186a70f7e1f144df978f0912288441b87cf0d5a1e6c0cc816f014a09449b18e81145d02961ca867f0e962f3c723827b303e22d447783ad075e0ec47048383014a28bc5f68bf317be192442b8462814b0ff41ab84c9244e169491140a38296021c06f8025030a038c1e696fd011607fc39183ed2719022eb7e8087311208642158083004a06143148249283e042433e817b1732008c04582e32b364eac402827102de065c05280a3050a26ac3f684eb147e269435293630b56462c0a293232d2e39d482f427186f212449fc83490b4e1bc4128c80917d509264c384c70d86028c138417b829a25043b8414b879a0864a2c940d04da26dc10c83cd02f601f40bc842b021201343b5814b281a516412480b91232031c0974249936e0f3403e8a0502f2086421581092d8a0b8404e817b11d602ac3b5814b281a5164288829304920d641b5837107e60f3c33d852904a252443698685173227242fd86f909861e1c09780af309a10bca49843d124224fc53944c3907e19e42a78599144a130c1c08c768d0b1a1412894910da62724320483f815e263233dc0250a5e28c448a44c996ee30045518c48825b086409643d587aa20fa033c63b00ce02b209cc139099116d633d8ea48a97152c2da4a25a5023ef424b92829283042410c89411449131e01284c6939f00942974851ae7e2e4a2f8d247249248fc713924287e35c4c65a42dd8be20fc416e45dd846201d401645598c362e7a287c7252a490f06352852f27de5c3c287410984321564084843702962974428807f0106036c0a5843707821774314490d949a3ee2434c6990e1e24349dc4851879a5d02344c259101d04beb36893a821304bc084432589c620a2084c3cd31120f34c66855901c6021c03f8aa9043200940bb8147029a0c9403481090da101a607180871262026c03489870da10c960718db5064a1a244dc4037847e00dc2518ab88bcf453489c82f722b5159e4e7963c8ab308641e68559136e021c5548025025e05dc2b381470cfa1e845ff45598ab20f3410c97808ab326dc04380830bce0f345548219004a037c3d096fd2cd22384428867d0e6205bc9c288690b3a63442ac98870a5d179e0f783cd0432594a25bc5e7096d2ae66e28ddb0dfa36ea3e0c7c12dbd0bae175859c954b009455280ec898302942f684c095535a8ca6a89b784320f344db431b86362fec30c8cfe954f146c68d41d988665b640ec8e5a954b5e9407449d1804a5e6a45fc71d1476387c45f4197832e2742551c72730092a7e3829272953b02bc7fe4a7f98a630c43808c5494f349648f29221143e495a17dc2fb17e113fea8684fe94e731fc646953d192529be2d584de8e2f02bc38b936294cb32bc89b8f7704f23e32526cf951f563eec50f8fa694934044271900e907f3fcc7f584d51e850cee19d92508bd732ac2f5883f1aa5291e5fc8b0e907f20fc6554a45881a554251fd1af237246b482193f5236517ce2fa85f2947b05c400f433b8af2436a10ec33b043a305243dc87b30f51cde60f8a3d16fd154e39b855317822f6c3058bd4947b186462a4a39af4660a21a2d5f115c105260a483450b965de22e0c5c1073d28ae0578d06844f08cc1134737947e1cda2dcc3b90b712886b4d8db691b300a446c4a1f85b2287a50ec853153920964128e1483e307c46ae43b7876a0eda3bec2330ef9) (q (ReplayFast.packedGroup 6 0x2ac04880db0dae02643cd809701c2584c36982a101aa00a40828a2706e61c7c46c842681ab01a400f86d300ce0264562829f015602443e287bf00be035411a8a270e3e03fa06ac069003e0a7c0558091053202643d0879b012e0384b09805f0102021415088f502b2297406a802c81ff1e84034823506ae289c3728ab710b1026604b80e101b602ac03396fb00d2007c36b96130da6017c14c829f054209dc0b580ff01220de409181050132027404d82e727f2167403f817e85cf0de4012971f2dfa141c37b871d1ba222fa07fc16b05ce1b44034801f010a141c06d80e102d659a40de858901fe0204475961305da0d540038375137217dc43b435580d2007c13b80af01c2036c07f808111d60d5447a81591042297426083190d1e00842f38069004a1c6c1d8865085db141c4b987b130f613ac0f782ed0e5e0dd2176c3552d1a5a9a173c06901b6038400f9669037a156c13b817f158a02bc112c06914bd05fea2b926f22b649441c992688247038406d80ab0122251c1bc41018f622f5a04bc069003e0a7c1508097017e038406d80ab0102021403485b9015a3b840dc809106f2080411a82ec815b001c1be8375020220b204bc069003e0a843df84eb00ce017c0128d79017e02ac034801f0dae584c369829f0e3a1e840bf882d144e048c048871f012a2162033c069003e1b5c040829f010a034403380ab01c202b43df8097004600a44fb89a731a21e4c286409780ce01a400f82a1044a20b45188096844b02b4034801f0dae584c02f879b02fd03560348643044a0b9c1c292d501aa0fb21c2c0210bd6185418f8a1a85cf190c19d881724d508960128a9282ff01a41d9868f004a1c6c1128a9302fd089650589fb141e08941fa40ad80d2007c150966901590356010831f085502b6034801f0542584c3698067015a0b9c042808101c20354016868f0dae5bf428398c3318e63444fc87cd10b60e1431a85ed27ed0e1600386930d1e08cc2db81ef07f60e140e6950b13650e16213800685cf08d441680d5adfa025a056c069003e0a7c068808100ce038401180ab13ee021436b8029015a630c25a98d0815b210c4b5878080cf01a400f82a1177e02b406a96fd00d2007c05680290046017c14f98c331a227e42a380670a9a12d2033cbbf0dae1b4c42a98c701a203bc1098277004a26eca4a86e909624d8c32180670aa606641c240d580521efc3e280d5318e1dbc38a89ba81ab00a451840ad80d2007c150829f00be1b4cb0986d7053256e4128882d01aa26ec2178453144e01a400f882d01aa2694b098081010a09dc06880ef042653c4b1b8069015a109c1a087e305ce0de40538c0b0a8a1422056c0d101de084cb1b8025145e449c0cc91a10ce212cc31f8553015a0e12229c069003e20b406a8bbf1a261e5cb7e442f81aa0094bf4425180d20fb434780250e360084119855518364d8c128442b93960e9c50043f5800e0ff4010872715ad0fb653d85cf1369044e04181290226051a1efc23f10521e1210dd23b245e454c82d9233008632220eacef517c5017e034801f054247cc29486d30dae017c11988652d46037c071845704420a7c04280251c3e075438b8825145e28ac56397b3043658bc56186310f42238421382bd1059086e5178825043633ec07f9692843715e40b28b4483ab017c8f98069003e1b5c15085292df61b4c0ea823310ca5a8c06f822105320204042821b0d161bcc3778a2114aa0fb4b348eb9057a00b447083de87db1efcbc283df80d244fa10dc2330dae0a844d2976d137507561198ac50f6261ecb1981f90ee61c7c34a405f90ca01a400f86d70da647cc29496fb2d46037c07185110542115c14c8081053e021401294db2f66086c02f81d512e621ec0108a13140e26b450589fb0e520e9c105831f0b51075622b85110a52536c1ef83ed025207541f843ed844201a401285ab0e3a591489f41d588ae009409485c7197a0c7c632405f90ca115c1108069004a129c25b8955280e29541f6812900be0fc41f08b23227e21340ea43f18b8e324202fd87b02a22b143d8805f2c650fb64328a55044201a40128981109a20dc3d8913f03ab29ac0ea43e180d200941f683a716222bf41f08b0687db31ec63a8c5907c303ec9c4956c87bf01a4012812119162c146518c5f1936283c105872901f616a44bc83a7125e31ccab684a70b81086e10d93d126c50f6e2e38d5481171aec04543cf90a61ff21e4d3631ade536c034802502422c146458c73074e33021d8c3b1262a4c242689312876313d445788bb07624cac90c89eb133209521d8c4e31c7d0eb69ad92c50abe4b621d2c069003d0e76360916a87330a8451e43958c4a150c4e2866310764bfa1c1c75706930f2c6f1430989be17c2175c4c506f505ee1d2870702f50b86b8580e9019e29a2165c3f505950aeec1c925684f703344ef405180a224620eac62511c20baa098c8332285029610981d5024604c4052427186123f9212ec0af192a2fa46624251863e27ea124ceb10bad091611080d10a5203c210cd2f70a2632b2108c45310ed07fe348818f2ce506de51d83488333066428f8521198906666508525194501ce0398158832f38e4bac417b8e0a35d20bbc069004a57ac0348025048905c641e83db29fd05be6368c99063e33220b6ccbf192d05ae0128d788297) (ReplayFast.packedGroup 6 0x48e1dd8df081f72e1c0128b930b264bdc5c4822102b62e1410581491702051c07d83a30eba1b8a07dc8570892048c4838b95125e2a1407d41498b262194a7287b101c210e441b81492e4a61ec2d9815114b617842ab85870e2258ca0a4c0e11009048e3928517141903eeab78b8e81c301a456a80e10b9a2e2a070c025172603ec5c8883504423704a72964501c22e2207dc65501be039e0348ad481c318945c38b950ebe2e3a06fc5cf172102a600f807c811b01a4bd6406780d2007c07840618f4259a2014c069003e021436b891f00d2007cb09806700521b24054405f863e5f8c07d402980be019c01480690ca100a607080df00ce018401480e30a2201a400f961300be0a6414f82a112e60234adc869701fe048c39380e70b9e2c12091c069004a32e45a640ff999a0e9c58c40e790ae02bc121853c81c3019c034801f2c26017c0708d5704162d2a070c20f129d037e0338069003e017c1508025015214ac28e87b12c6a1c72054c0a900d2007c14c82a112e6019c02f86508153019c0308069003e584c02f8696812f01a401298ce80cf00a4034801f0dae1b4c02f82a1004a14bc03384fd012e5a9437480a91745025e012805f005214bc0338069003e02041ce82992b7201840719613053e2fdc06f8097041e092a06fd61300d22c3c64a84670cad025e034801f0532009402f80290a5e56e40718067053e2fdc150809714be21642e787b12c6a2bf458885491625025e034801f0532009402f80290a5e56e4b098096815b03fc18f8dce80cf01a400f8299004a017c014852f2b72038cb09806701c216aa033c0250e3a019c012805f0052037c42d97e9078227e437240a98dae0094054406780d2007c36b802500ce02a6347871a80cf0c3c012805f005214bc42581d331a2037c03380e303e602a4034801f047e07e44fa8547015a152c31d82ad0d0d02b601480e300d2007c040987d137a1dc2033c069003e009401480e30dae1b4c150823300ce08fc731808b0efa1bac6b5884b1745022e78888dd1bed019e1198069003e0a64012805f005214bc36b86d301020214150815900ce022c4cb96fc8117038c012977b018e16aa033c069003e021404082990da61b5c014802500be14bc0ac823301ce038c15081230a4e63444fc8855015a4e5c03389590c6a1ea429b8a910c71019e283863f032a54ca030c02901c601a400f86d70da60a64040808505420234045806100ce05240acc39d2dee048a0a4c06704660094611877d0f5a35ac3c796fd10a9019e11f8ded1cc6133c7624061811600a40718069003e020414f82a104ee019c08a823f1bda38d47388e8905ee133c1698ec500c20e747614067811600a40468069003e0a64adc82a101c6584c02f802500ce4fec070c25d012f173c0944067861e022c014808d00d2007c150829f0da61b5c03380e300be009404b80998f62297a04bc0971846116427e880b000e215204bc85b0905022e014808d09e201a400f82a1053e0a6436986d700ce038cb09808104ee009404b808b0a0227e44c880990f8a03840a481fb0c650526096821a81c308fc6f68e35303a39c204cc029012e01a400f829905420a7c071961304ee04b48a9905b23c2515c0ed408b812e00a4034801f05320a8414f86d700ce038c13b808a812f023407080971096398c0e9409780d2007c13b809905420a7c14c86d30dae00a403380850102038c04680e1012e20a42ad823300be048c41e894309fa5bf44cb87731bce0eb204bc23309e2009411f90770076048c39984fd257e32244d092c7111605f445b80970481048e11981d30a4e029c37a94951226380c01689a50fc60d1cbdc40e1813208cc014808d00d2007c27882a1053e1b4c36b806701c60204012850113f22644070823f20ee4afc42a803b191202b496340e180d2007c02f8277145a20a204cc233005202342788069003e0a8414f86d30dae019c0718081004a38d48189173007a026428089f9132221548bb8c8922f602b66b5877c813301a400f82a1053e5c8a046c02900be273a045c0ad011647ec24a91f88117026433586a320ee470c95e922f011a022a056d175092a45ca04cc1db20b641dc822907900861aec0ba40978d421a8c964406781c600940c18e1f158d00a60148069003e0a8403396fb093100a6034801f05420a7c14c805f00ce5bec014809729e20e7cb09802501321be407094db0246633c09180d50fde325409180d50fde01a405683fd161e0e9c1058d1b19a21c9456b412381aa1fbc0918149015a173c0ac40ad8fde01a400f80ad0ce2129c1f04159841e01a41fe8b07025260ba0a4c7ef00d2173c58141238fde01a4012975701ff01a401286dd18f503560348025126a35441d38ad100d2009449a83a701a9038604c8069003e00a45df86d70da60094119877d0f5a2f446b540d5954e5fb204cc069003e0a7c02f80672df600a4a78987b01a9025ea78839f177e584c36987bf0f8a025c51387150e3e026206ac0251af22f8c11240998dca0f2204bc6d72c260942014c099012e038406d8069003e584c02f879b0f4200a41b781bd086a08fc0a4849f1da900a604c87a10f261e6c04b80e101b602ac03396fb00d2007c36b96130da6017c040829f012200a40838b990aae61ec0f780d51372263a06ac87f000d00a6034801f053e))))) (q (q (q (ReplayFast.packedGroup 6 0x22bc12d966f252a5354839400980764a94029800322de00d4958869d003246fc13c80af118a22ec4998255253a163c72884fb252a47d402186e104ce0acc8398009001a50541c885d1085219cc2d18541255a177c9578571064900ee01d907329aa4a5407182ac807700d4958800322de00648df8279015e00ec1a8966e80a7000c8b78035256200648df8279015e014c839800f2cde22dc44580b113424a92058c019237e0bdc8fa8e51253a08ac11a405380a6038c7e34053a9aa4a5402984972539014e001916f003246fca6a929504b622cc4b282f723ea00d4958869d04f202bc72892a50dfe133418f80e519160f445f34035803246fc01a805305ea0bdcae991f480a700648df80b10eae000c8b78053252a096c45788bb04f2095494e8a8702070f2c15140b181c600d2029d395006b41cc02992951b7e00648df985f1f8e0174001916f21de058c01a4053803246fc001916f015e096c25188b7092a3f1c445929d1322040a00cd22b015e000c8b7805320e600ec0588fc7050e006445b823c803302c47e38019093a4a7200cc88b01623f1c00c8075894a4aaa00cc0750d86070494a848f2e4a48ac029907301623f1c057800322de3af42c797270a064a944eb89a12562134c3ab8a75255e1ec453e9897106e04c400c41c1a456014c0588fc7000645bc14380af09ea22dc445810309424aac24b84612539040e839800322de4a940e089a0816348ac14c824080a7014c1218fc680a7014c75e80b1253a040c14b96cd31be1b1c279938c820702c494e80750d86123c1188003277a25dc04d97cf21de0134016872102061dc2058c4970161014e001805306f5090e14c83a480a7014c058d4d52529014e00184a31f8e38741ba4003a76a3f1c001927f02ce000c9da8fc70486014c95880b120e6003c93f828b00d22bba121d22b00a64ac40589073001e000c93f80af018e4ed414991bf100a090c94398d32df1090e0348fc7015e02c4001927f1d7a25140b0812915fa087c20a82f705c247d2058c0b1025b0a4ca0c40b181622514001927f2456031c40281652c2e04a2058c069000649fc943922b31a602bc21e8b030052059c7e34053804a000c096805320e649fc1218917245602c4c698fc702ce04a2121c6b11a76000c09691bf100a159c8fa928724fe48acc698e3c825b014c839812d272a4a52096c30f00a641cc12192af29ae013c210842529da4a942658293025a48aa121c819061d014e121802504961ac4001927f1a7648aca7f805306d625149da80ab1f8e5b640b093d102524abc94f81a701bd014e12586b11a7648aca7f805323ea000c93f928731a610f462e82f7052646fa029c00324fe32a40298fc721de05840348ae705170a2c915424b804a1bac00197f30dd61ac4764805300260ddcae88e412b8e0c8c09e8dcd0e31090e057922a8007000c1c192ab2d2a092c7e384a12529000e1218fc725620d941af90ef250e5a2483982d3252a0d3c0b181a505de003c0028893110e000a169c243055b128c7e342a18bbe380a121c29b04850946b51929484970a84121d22b0483016c94e96a3046b125494a4225a75a001210dc06901510866ad883d9119623ec2094125800e04920fdc00710b61b4c36b867683b720cc23e41d98d5228da091c123103506f6012874f024106ce00381b326b106560578b1682ff32546ab80b31765056e41195c7310902c6358969b29ae013c187870b0cd21bac3ef841b0716098c13280b10d29047652a8a0281cf07240de406ba27e21643d8886501ce056c03595492bc60884a7194e501c603740458eb10b663aec0b888368117031ca37893a80d700940ad80e710b2219489f811d2f661974045948502fe61ec035838730965e220bfc7b1023a2194bd9865d109620f40f78a810b66031c0bf98770f4a5c3c2d5417f8cba2a142ef871d0b5505f637d83d5093a128c98084d5211d022e89f885901ce056c012811d10ca5ecc32e87b1011607dc0fc883702e205d60aa85b282e31784452415582aa3ac2045d13f10b2039c0ad8025023a2194bd9865d0432037cc3d8a35011610cc21c8435047e11b45848c8f309a318c65a820500bd022ec3d8a352f1a1dc43d88a830c8229b4045411d90ca1ec408e98bd2f0e079c0f5987b146a05c441b87e10bc235bc536864082e3031cc36983481171ec4c3b85af30de12e4189808b047d039e42c8865227e53f4b168fc12fae17ec07385cd02e2164c420883d10ca5f5c10b94fd0f6205d4a27973514b62294bcf92d682eb1ec443297d730ee28543f187e725ae1b0434a41718b9a32c465b851110ca1ec42c98ca702e220dc21c843518c658746414171994e32c43af87531969039e42c88652fae44fc3d88b0908da039c2c98b0d160e61dc2548471047e20dc3d280c7249d039e584846d10b22194beb8b0d29fa2c4cb16913f0f6220f4420815b160e61dc3f084a908e23784987870101cd056e2c9885881cf009458840df81be039a0acc7010e8d05463d995a881c3056c00f40df81c2037a0a4c76301ee23a20a3cdd102471f643ed89ba81f70c9c1d5844881c303842e38b8c81c300945c987b110ca056c0708593171203ec2199613106e2db40a3807b0245051eb0982213112033ca2483bb0622007c0b881d882472db45c080c9063a048c5c183a9114d) (q (ReplayFast.packedGroup 6 0x2dc86784e904320f6450f9115033e06842ad94b301ea177cc5895f90c76190442f8a5a80630d941a6969521c9003eb44836706ca09e414a87f306021a641a686750ec64064007870f12ce257c223836706ca09e41a687630ab60ad435a90e480135a241b3836504f20a543f983010d321be41a696950fd2002433a87630e1e406487490e512d200f44888a2280130d9437c96892d2a1fa41b38279052a1fcc180869900121e2c4c1897f1222259438786df20424d04887400986ca5a541b38279001215dc887400986ca1be4b4496950fd20d9c13c82950fe60c0434c834d08be1b7c387896312d2222c15a901f21ca435c047822d00624f347ad86b70536016c004910d0656432215ac36706ca0cfa05bd0e5056a433a018c031016d0ad63f986990dc238044b188c511be1d8c15a43478796505a1a2c3272c2e356a19fc57704f10cde37a887d1ef50a56b44829505360e92195c45d0c9d0a561b2835f052a264c87f429586be0d9480e832b219a1b847ac803106ce09e41a690e30ec608b4180869908b6139c7338295110a1cfc14e86ab066d0cae1af8365203a3d64b4a90ff09ce116c018836706ca09e41af834d21c61d8c11683010d320a74355832b22061b7c6fe8b15110a1cfc19bc8ab0d6e1b6a195c4a1220a394424b910086030d941af80af21aa0f2c1b282ef015e506480b428d9fb20b647ce424f95161c0c427944682a7093c0348b3317520a34057833731a634c40a98d03074e48b20a9c0af00d22ccc0128d4d31a634c47cb88ff11aa086c4828975120e23f445187b302a613ac6a78703060200a4b3687550e8d0c064b989292762093466c85310e4e55641808d4903c256941954337849e622419b432b8656350219bc24f00d22ccc213879b10b6171c50b8d46849f2ea41d183c71a620ee41e580691666340c60b8205004a353405797f1120a25d448188c300f634dc03a824f1a7e0934adc8cd8851b0ff44358c84849f0ea4127828c865311d41be41a38d321d040d14289851259c2005d671001629da192c0f70ec623ca191c0f70ec60cda0f9c17700d20094afa41e583e6079218cc03706310ab635c82ac81f7082c07d431f806e23aa0c9c193067d0c760128cba863716ec1be43178d8a1ef2189c3eb1c0907960f285ee8623084c74842ed81ba2122173c1ed0c6901be360806e85a7001c33b42c5878614b2160c06915cd0ace110862530a50ab63d98952813f0b04162844d013d09fe72785df0d1614e42ab80e5020d09e613f827880771aac01d427f8d52247c0089695218600a4a6a934720523da424e84a5223a448c758839d04fe13c489098b322590a56273869b149d09e601482791ed10a2e44f807c850f13eca6e427f8eae38a413c93812d2a1d445208ddf147600543738dd1113e124213cc4a32231099e0eb80de84b74c7c80684972659095658e8b6916664fb4587425189c614d211bcd23074e35a207fc1370d9d018637082f707b20ac2021c7f70fea49da01bc069008602aca6a80370f0a0d94030964c808707ac02188390392198a01bc0ff00d208dc02180ab29aa0aa411f8255107207ac33195ad1e4e1edc40780af006d03fea6a8255046e03fc05582a906e9045e752856b1d3903fe0218255108e0d84b194043908e0954021883906c21f32021c25500860d94b34404381fe010c03495ac8087045408b94d5047e02ac3c2825b116e24443518043015e03fc0e482a904aa210441c81f304a2099c0018edf06520f6474296cb1cc63ccc40e8f150bf218f44ff4267808615ac3b0966684a3535411f80ab055209541ba84a30732375208bc0ff03925354012843508663a34642874d0f0e148c74d80e3101d03fe05594d5055208fc12a826701fe1e1402181171d4a3a1c74f857d1cae181c45a84cb12be3a643c498af0fea3a3208bc1170156535407f878504f2071c012843908660c6c08a824d06c2094213cd699022a535411f825b115e23140578e7f05ee262cc578f0c822f095408b94d5004a3b6405582a91d6e3cbc41c8841103e5a6438e8e7f1e561fcc13c4117804a10e4219825d29aa08fc14384e309ae10cc21c802504ce02ac07f878510720954420881f00d202bc21b827f0c3218444c28135068a2e845ce8bb7022e2f72143d4d5047e099c05580ff015e15c41ef427f8c26185c4144279822a10d421c827e81ff09e4b4c80ab29aa0aa412a8115108210d441c843906ca0dac40f80ff1d123b3c75f8e711d4e1fd413fc2f707b2336a07fd699022a10d421b80ff1d4a3a1c7358e8d07020f643fa8d0481ff5a6408a8437086609fc1c080ff05ee3a1473987f5155d09fe7548f211cdd03fe0348437087210cc6698ccb19a2185c07f4279ad3239fc74f836506d63b2c7908ed884cf09dc1338365074a09fa133c277088a28f4422425586e21f24014807d06d20454126825180520a8a0d4c1a90afe092e020811b28a611ba121cddd2db25c2c0524171844205c4a724241819e019a11ed4c32cb508d67bd8317039d08ae34f878a83831ba45204157840a081c581413196aa0de2058c2051ca901d603d820b10ae61a407d40538f36216c4e9403b852628da01ac295003d006614b81d8801b055c4bb4009876e39f2001c00904a2000c24f92aa80133f1c03a8003a45600648df800322de09e401a92b10012) (ReplayFast.packedGroup 6 0x4540fc843503d610dc7358de91d0e00dc1ec80911c1e000c9da8e8902e6370c1c081611641015e21a8439001e02ac01b96730552024455f803d822a10d421b800300ae39ac01e8e8680af000c02b8e6f008239c202bc115086a10e479082f7119a3a9a01ec3d91d120e046374039807200f404880558156003a01ec00f000600f401c80ab05524ed402a8e130082384202ac433087204a402a81610082371202ac433087204a40b18dc6808310cc21c8129015e045421b8381015a31c201ec039047e383c0208055007a37a415480912d323a1c1b680031cd63a949da85ad1d121a7c2c196832cc2370a01ec23f0156136c5588e9b0eae00f202ac0391c1e015c0558055047e10d421996a906ae3a7408b8ea501f21a7c9dc890f12be092cb5c88f880ab383c11f80551c62209407a8dd280ab015411f4057847e0aa4048805586da16d201ec23f09ca133c74f8e9910322a8201cc037001f00a473b4009806e0242001c03d00c2021c00480390066000c00780bb2d2a4c140b1857b00c6015c84c8055016d02ee23c8061276a003cb4a86fa816f5a5403093b5001e3ad2030c009000600e4043869900c21fcc15a405d804a01a457c405780c2000c00783d707b2015c9084055801201840d28087007200cc00180f7045a003c02a8279023648441bf88951ca20a5498791d708be023c02e8870810f00f403080090072003c1af8367045e058c252849d2d2a4c5c35593070d820a743e592590db60b4c1e383b9079a1f0c3a9829513124764140840280c30d9c1af80612d2a00f49754061ad2a0d7c0078061276a09c2030c0390012058cb4a86990006002401c803306be0d9c1b280f71de608f408c403d894600e6004800301ee4ed4007835f069a0d9cb4a827f00723f9c0898fd90b0600f40308f41066e05247ee819f099a092a030c5830f3100f69da969506be00e47ec83671fce00240018583001e044c01e8e69277100f613f835f00724ed47cd86e12d2a3f641b38fe700120104001876310e63f8c007811309b2139c2668fdf1e823f74027803d1fc253b47f38fd90b06116c3b18dc9045a067c0e281bb1292223c49988ab2cd61adc2d184811cc23f6a01ec04f276a00e41af96951fb209fc1b38fe700120104001876310e63f8c6e48365045e02dca76403984fe5a54004800301ee4ed4007835f069a0d9c1b2803d00723fd40d48fa500820b641ec86e1034202ec7dd80870236223c46288df00c20ac41998f9305ea0dfc1478246810f3fd42738f4d0ab6021c7b140bba76a0d9c1b2835f0012000c13f803d00725a547fa800f01ee0d340d0869b0175068601c8fa507b20b64b4a8ff501ee06a40cf81a51e9a013c10c4039ad2a1d8c34c87f3034201042c18b25143e00e4115819f1e72260c027891113fe53b47cf41a18fe61d8c07b8f9d051a287c1ec83230ab616047b181a105363fac7f885df1e86067c177863a807b09fcb4a8009000603dc9da800f06be0d341b38365007a06a434c87f305422c94b448ff103ae0852150c19f02923d220d4cff5201e292434d81a8807b09fcb4a8009000603dc9da8367007a3fd434d96891e9a069427380bb8af2092a01ec27f000600243b186990fe600f44be857b0f1500f613f969500064ed4007800911be24ccb6083d700ae00f47a18db901763fba01ec7f30ec6160c115803d164a25fc20289651c5e3d1470182a10ba214fc7a3427fad2a000c9da800f00120d7c1b390111fca3fcc16a8fa304fe2c944a487f5111e225480688df1266243cb6093b907ae015c1ea8e030542174429f900885ab0d9c00793b520220024b4a8ff30b06000c3b1835f1fca0f6402a96c11e96239c46f804f112e25f44a4822b033e104419194ed200109fe0cf81a502923d2a05dc2a107aa02ec7f54219ae1253b41f99003099a32020a4c04f2c11021e6ed84d9099a401c13f9002807300e40d2814880af1f1c1a34003a76a0d3410c8367001e0d7c7de8057053a000c00496951f7e50640434219869a0a74355969509461274944814b8d820b5202bc00f069a1aac0a580572525052e9da800f069a128c7e240b7838a02742ef8e4f04fe14e4345814a810f160c3f982191e7a021c05b42ef848a505215ac57b02c600cc192429b8cde5b0205dc2ef0dbe023ca1c957701750a56147936e842b160410a87f102924a0483682ef01bd09e63b194d2842b00e401980411e85073e10a81ce84333cf41778fc482271a6434f92e881eb15e411f40b7807a19d44344055834a00e407b876307b2015408d405b94f248fa018c02502250026004800f853a37aa004c365001200a47b384a32d2a445a004c36706ca09e414a87f3001e00c40048577007b1a643c594c7268100261b2834d2d124064018836704f20a5400490150aee287a004c365069a5a2480c803108d6003c004836704f20a543f9830106be380c3229017051e00f43c6857d0bbe409201ec5d104f21a6437c878b12fa25fc49989651c66408c2ef90251046138c3868345186900c601883652d125a5480f4031801e00241b3836504f20a54180835f069a00c41db96950e4600f432280b6807b0edc39190e509c24444322803c80630d9401896951eb500c61b280312d2a016c252911080b7003c004829506020d9c1b2827906be0d3401e8e0307a651ea01ec23f0fe6))) (q (ReplayFast.packedGroup 6 0xee46908003056204fc0b4811102aa07e42db84b703ca041c2f18093062e1eba09dc5290442090206ac33300fe2fac0128cb510ae01a458480fb120a25d469b85cf194e164c65940a3815e32d41938bea80ff0ccc01082d50146035406394ff087606a403f40d985fa5a7a06ac02901aa1f247d4813b0352036424e923082773ea40d686b5059d035601483a30f261e7c069c1d702a1028e16a833300420634031802106660b5403482350052028c05793668147028c069818d046a052413083cb01aa52749c995b3027656f41f2882681ab5c9406a92351f52126c91840d5887603547d9849d24b504eeace80ab087601a4012949d2b660a9411b834714e204ecae7813d1202234420482f0846f4e4cade85c482930f2c067830b029206b211ac18d005250b20c6c0d3014610ec03480250a2206342948235046e027c538813b015e1c14142820b074e1f5c68c428595ba143c5a8423780d22d141d3809f1a2108d603483cb046a02bc035c06b00c108d601494850add063605180d30796063403488592dfa02bc01494ff100a3ea418e826104c619945639549059d06362888069013e0d1c42c96fd0a0e02bca7f94f7063a17ecc428236827731dc1d38b0881a7034c067823504c6098409d80cf00d200a4b4f83cb05b2071c17e8b55025a0de209dc0d30426028c0678069004a027c1aa824d04c60c4405f818d2d3e39e40fc8035052204ec1ba8285065a1de41588a2f196a31dc5848857074e484c1c44355819e08d69f5835e81a7033c0c7823504c610640698356846b1064067830b056e201439a8739107a063c10983f7020a20b41e585051dcd028e21d83fd06aa201405187390e6a11ec11a818f0a0a0f2c0d64235887611ec10980cf06160c74402873500fe0ff49f590d128f608d4b4f8e790b2229ba1aac3fd019e09941318355062202fc1afc0292d3d0c461098abd07960c421abc213157a278404a810500590d5621d847b06a21f7c1fe870b063a0ae44ee43518876613420583fe8147033c402830b063a028a1a7d39700c106b60678805035a0c2a1a6cb5d0b9e369211bc43b069a0e9c2ac8236869b2bac5af434797ca2d6a1a2c70510c50b56014833300d22c6c105802519ee10ec1a28cf5048a33c4392834719da145c16a80830b510b560348b1b0666008416a4347804a33dc014834519ea09146788725066601a458d820b19f2146c6318703081a27ca1a2c0690b9e2c6a16ac3a7199e1b4c36b87b305a90cfe4279618867b3d4c86f941105950cceb0b8069119e0ccc2e78d64866f02bc38194c0866700946b38069119e0884c298d530b8e35843d89485191e1c1405782b10657495c25180291f71027e0678261067a0ed4402830b144200a43558ee68013002404f430780120c1a0b8c00902e10c960048d8c8487002412140e78012039a0d9c0090365029600480a485c30024170411f8012047a05cc0090171028600480a0859300241644323801222b218dc00917f90c46004831a84db002413643058012149a180c00911c10416004810485fb002418842ef80121bb2173c00917310b6600488a885ab00245e842b580121c52158c0090ad10aa6004871285430024405419d8012067214dc00913f90a5600483bc851f0024555428d8012392a145c00915050a060048d1280db0024036427f8012165a0f6c00903d909e600489c084e30024173426780121b92125c00914d9091e0048a66847f00243b7422d80122962115c00914ad08a60048a50820f002408342258012227a10cc00910a90856004889a8403002442641fd801220da0fcc0090401011e0238e0c83eb07d42e689f083eb2d842df8b5a83e3002463541ebab96150cc2e41e9801206d455e81bf03d9075e004807d04661c7c3698a26838b1af451341a980120c144e041a5a8fe0024bc48a5a828b0bf40a24179853205e208dc5930235051606f859f0289054647194fe82433ee40b090de822f002414540618352031c090811702a2048436c80af00d22c14639813f018e048408b81a51946018406f80cf2c262014a7f820519160e9cbe2890311da0e34b5980090aa106f646489ce835b00a477341ab840e01a459b406180c206a61e5812080c30ff405781a531a61e1c06f8c8b00c2103c65287df1345069603481a5015e5eb20d2c069015e58bc68a41a18dae2b0a0b9c61b03e904860908025015e328c1939617191504860578be6822f00941149613022d046e1df875c822f009409041158f625e12089ca2f0356099a07ac1a5044a10b205dc0090d4a1f143df86d30dca1e5c74940b780121a9c012887510265dec373884c812b0dec00183768123024424e84951fb1024696f84a31fb5021e0a185470bb9018e01480ec80c30c740de40578c1e1f4c0c38207120e240445188fd12da06b40d795070bb60f3c07c870311110156ac4941d11720e82020c0af24760b648f0403d807a5a5405780db01ba60d201ec025007a1c2406d82e30206009401e870905c607dc0f882971b96033c01e80cb057e0ce40f8403d81b62b0406e809501a207a43bb849b13c90026014800903fa07ac5254039805203c201bc7a108ed003eb5182a2801300e4004800f1d1a02ac01b82a901223aa400180411d7d002608a824d086a212c02b88c700aa0aa403080af007a002400740618552) (q (ReplayFast.packedGroup 6 0xb0403a87c9104623040de40a7818e571c1f580a7084e0a841a74237863a131a117c7bf056a0b520afc15f003e0f1c03e42159ade01820eac68b03de07dc3908307057a0fe20e5ca390d9506e6b4a8328822b2c1438180fb03562cdc0308411022a55444159525037214945a541b9960a1c0c07d81ab166e018420881152aa220aca92851123e504560309561120a25d42fd861b169662f4288826e81f703ec2e7806915b503ee0128bc1178604540dc8baf10ae01a456d80fb120a25d469b8593177104565e08b7300d22b6c2e685c7177604545de41b9844606e42118bc4838b1c0c52241b981be018438181c5037226544ba86670a221d1a0e2c3fd289106e6381884f10da17ecb23813b174906de92b9387249d06869da807c81b70c74a7f4089906a210c06d81a101162fbc01280290112040c171816b3006031c49d41a180061f32044c08b17de06dc05e802503721ccc2d380d109fa022c0d0806907965c9c01d823102d61af40e28275003602242d5933f26c65eb20e2c0292e165c1c4dd41b7906a068483d80db0796009401d80bd107a03940db828d052a0e5c1bc83752ee61cba0dbc0bd004a06dc41a81a120f6036c1e5803b2bc6275455997948373022c4e741b78052036c0d083cb004a00ec04586bd036e273c10980d12d3e030405f85332e5e08da0dbc73b019e34d20d0c08b17de009435e93d704620b8c518873c81b7022c06d8733139d036e0148025107a20d406d8a11038905ae0458029004a5c6c0b587c914225c6c4e78733034105ae012971b106a210c0b541a38442068c03a830117fd068e2ad82e727f105ae1e587cc81170884012808b2e360f2c0b5408b906a088433180c70a521af4014893b29f2031c49d808b04fe06ec13d41a18d7a20d40d0948482d7614cc6c96fc82470a84033404b8096041e24e915924c2497c86c906103464972078c6f72e3d038e05782d081b71a9c11486da81031ec410c406790b6048a01cc025042600e403380c1017e03740408425000e036c20e80e30f36208c04a846906fa28ec183895329ad038e040842501b6084c0c5800310b61e6c1dc82ea81b71094040802501b60da41a4882281b7019c2128007007206d41098081031617fc03680e300fa0a8c1b8846909d5020603380bf01820734003803901ba0c6c4378637039206ec01294fd0f360d5c04a8081003a52f418e8203036d020601c8067039a072405f80c1000e037418d886f03760d5c04a801d297a268a033c0db00ce072c014824280cf0204033969e8103084c034801f0102109473c4021804202bc17c40db842601a4a7e8aa5003e02140408425136100e601c806280cf10949a740398072030403380db019a4e041244039842600e2033c16b042601a401294fd01a2019c07881070d1e1a04117969b0e36075418a416b84260094a7e82fd02d6034403380f11526041e18b81b9039a020406880bf0182084c4168215020e14249cf830a862f020406880bf0182084c003831912b2085487085090c5e0c2e9fb83310d0636d20b5d4fd02d50bf607780d102d50b0605783cb05820bf4057802500d22c44193961716050bf605783cb0582172c0128cc5064e585c64a42c18582172c5f842d58d4e08fc34a4285850a205416a800712790a1670b96a105090b564018200850b24f435382850d2907ae1ca883303d50b3e40986e92f9507ae41881ea85630a6400f429189d20182142c6e7040107b627d839d096e273c32e81ec84c31d64406871c84af442c24841cf90ca285a052c41f014a073a11ac27700d208d211bc9d506f900f6034801f042600f211ac01f074601f2103cfd51fa2138479f41bd8c5606f20f2c02930960a520ebcd972ade368a0c6c46509aa139c2b0930a82ef05f4030893a82ab07b424541498e560bd403a413b882a512206ac0af13c5028e0f68eb0812717ec458407f8b9e2d7203ac07f00ea024c62080690b9e2bca049c33300fe01a403a8af30416009462180d5012624144ba80a3188a09bc2908c2c814701a4579820b004a310c42b94fd185a2dd412b840b187e1f5cc6b8529186d024e50e8f97188a53f45ba403d81da009438e803d01e101d6012806901260d3403483330126028c06a807507462a641d58b5b0a4a279c5af8a531439028e107820b16b501d604980d5004a0ccc03f80a300d25fc4482897500ea2d6c2928f230e8d01d6012833300fe028cbf8890512ea024c06a806900ea173c69b85c7049a33d46ca8d9b04e6033c18e81550292369c00f813a82ab14443a387051b0105261398487272651ec37a87df0836277209dc70304de1444aeb87bb1d69024e06a8025066601fc051806901262c6c67b820b0756007cbf88245120a33c44ba8d3681270094051806901260eac5ae813b02aa24144ba85930291055650e8f9716be53f456e413b80d200941d58b5d10ca10fc1038add29fa2d7c0bb8b450a421d1c4b8896d139a5f5c5ac409380d204ec04981550416081c0a48add12f653f448485d516bd055601280a32fe224144ba8d37068a35da0a4cd3716a1024e012806916ba024c09ec5c71b39024e01280a30276024ca4283a51275024e01280a300d22d74105813d120622740678092827b110450e840b1b5253f45e6409380d200945ae807b0442614c43291f30f6252146c183a500fa) (ReplayFast.packedGroup 6 0x3eca038c07100f22c7a024d26324da4194024966f011e12b2050d251094601c60148fb280df379401f404b804a37ba01fc029306900ce1a59224800300fc00091b122b63ecc0b0922501ee09dc019837f009659c42bd926f093a06a492d404b807e0e8c088802522b61a7493697470e3900ce8ad8161006603dc13b88bd24de012c9ea981f0cda49b419a80b711ce49ac44b85751d05012e13b88b511de0eba01fc001052646c2000d225074603dc13b824d070200047d982a300660584124888f0232156c35a9834800348941c080f704ee0a7c8ad803f117a49bc000959b0b1649a476d94311dad00061c080f70222494449188af116e22ec46f8897066a19cc12f833b02ca0002023c9c704d100de40c880d10261a94c558a17037200a40348039006e18c452f84070b8602bc205879c806f201c40c880d10261a94c558a17037200e418e802900d244fc057803704063704c6d893a806f02bc097879d1452578c1428577032900c62ce8877012900be40c85fb006200dc288802f011201a4c55824b0f62297c2038a9d03e900de40996fd00625454406880704521a9440c800704960a043d886e900de1262018c6a51032204c0dc86370c62203440c8813142e1f3403498ab005202642e184070816394a017c813100e20640038025147624f4318951510b6092c3d8832f14aa01a411080a10a1608b40148252803b030c172829a802f01a40128b11160a5b3c58340158062005c00e87230046005411887bf0352582c0174031802e1a9c00a8036802f00549c086c3003a1c8c00b827505ea094c0a18ead00e9005e00e87230d8609d400b86a7046200c43b980d280631fec2ad95ae802f0074332855b002a11cc0e0900b021a0de2006c04b03ce0f4438880310532011c006801700e21b0c5cd8131142e216cb7e807103ee08c406c81d906f9021eb1987b10f5a068a025c711002e02a2023c293034100c6353801703ee079c15888db0e22079c3e293ff0d4e00340e0807103ee07bc36182310ade031c182823f01d20544115814f0f4217fc018400d8e22005c006804700f900beb368252801b379414c80710e2207dc0f3802f063e094c0068142805f0a64b854017802e1c44361853b05320534038966d1a5a094a00bc7110d8605e429d40138c4a07aa007c025002e004c43286a9005e5974a6a816b001e0884a7296d903ca6364141400f805e5a540074017805e1aa42388013123e005c17189a52f05004e01786a9123e005c00989cf0112012c3dd82e3146e074c4d284bf08e201a4b4a965d2be6078a040d4f7163a017c5b3404bac261b4c4e780d1011200bc12b86a9123e004423896952cba11d4a6a804b293a06b4b85969f060a02042c28771091e1b343234081923e004c008969508ea056c0ec81b880971b4c04489cf005e095c354891f002e0044a6a804b091e074c040827b2c26247c00b806708e25a5423a859b010e20bcc04408788e211d42cd891f002e5a540dc842706f20d041f382108103584c36989cf01a200bc354891f002211c4b4a965d08ea5354c6c82a32d3e09d48858ab280971aa423886d3011200bc12b96952cba11d4a6a876706f2141c02585852e3e02042c7970b30f502063548767037211c4b4a847501e2340437b404bad2a5974c628605054500be01283cb0d5224e414587c90102095c48f802f002611c4b4a965d08ea5354b8d82e300320cf440282c3010e044c2c2804a810f4d8c00c87cb0f92156c1a5825902c60a4408393df319a021a148c44b2c29041e9b180df00320e8c16683cd020e0d0c58989c316190a2e01283cb0f7509667b78fbb0dfa3e9a040c6a9123e005c00882590d821404040966c84b31f240b586a908e2247c009801704ae216c112825909ee1f6c25f4259855220041ae42579bbe095c42d87c304ce5aea12bcddf05161aa4238875704b2247c00a969508ea095a145c757147506a671681a912ed074655e81d0850f02fc43782d8850b0d44174427f80721c72130d6a300f903c61bc831301e2166a124c8bb11be0b1cae4417582ea16da11bc5e10bd2028c2d9410fab124ec4145877f021e0e3c69e41d988a2109a0e0c1c121fa08dc85f90d304fe43c41248f5729aa076480d424984fe5a8c878423784fe5a5487841c184fe43c40e0829521ee1abc0148f57046e247c008849d21e659b41308a16846f09fc87898d90383434c11b901b21f60a5487b828521fa1d5c124806109a6070487a4249805209247ab4285a1a608dc80d829121f5096614287951ad508dea6a90f121f60a5487b823721a6018426590f5050e096211bd0fb29aa43c487e84e3046d0a5625280291ead09fe0148f5708d6092213dc7c5045d096624a90f28493128c878423780c2434a0ecc9d7093a43d4879858f00c2138487b401982be0062052d6d92e160292053d67305c1021eb858ab4803301a400f807d004a09642638987018e11343e587c300320b7414681d91182175a00cc069003e01f43e180c7022e1f2c01289870006096422682f5098e0c0c11b80af00c62744b4f801904420b0403a80a7049209ec15b8ab501ae4dbc230808727620d3c164805884f7261c0128259098e0c0c034801f2d3e08dc0a2947b0f820182124c4c7046e01a400f80c7022e1f0c4c3802504b20c0cb4f80630032029c17a89d10442)))) (q (q (ReplayFast.packedGroup 6 0x3de2e68c428087010cab040ad815e6224156810101a602b41f840f58c4a091425d40f180d25d52070c2af033902861918378811f1c9c300406d88d200dc0ed401380d22c44bb4806d238e004cb1797908027037c10280a11992038464b816d2f22023c66280130126558448388fd0b1a183c255950909aa328a009c013198503860c08cc50b9632d43d887a110ce5a3a050c0a1011e3312050c5cd100232d2049c09307960062049c08f198a115c0699791011e33142e384431979023e2e7806d80d22c42032c197196e1c0464e405780ae00e4032806d18aa01a49df406d80ca185c00c8bf1004a04e40348af718a629fcb0b8c2504161ee450e40658bf658b402bc08f00ae1cdc2fd806516fe182c0368b7880cb023c02b86230c1a0194628408f80ae18245ba86231889019602b87370bf60194036d49115a617442e380a080cb015c31187370bf652442e8806d0b8e2bea02bc0f101c2024c2fd861d0c3e310402b806915ee08140128c53184a00645f898572a0a1c143eb8903120230e447688d100ca0a9407a819b182e0a9c60180bd04e609343ee885b011e295462381cb2c42304207ac069273e150c0c440f181c217ec4588b7a81c31864034939081432ddc0098b7880db31440098c4a808721e4a84402d879602840e38007039206d40df812b009a0e9405f8003051a006401c807901fa1c84016806d2c5a038428c827d29aa1f240218573026a1152070c12b026a1932050c1c7039206d40df804d0f86028409583cb074a038407e83b929aa01cc2eb40e1837e06d40fc81c7000e01346f940a1800e028412340958efe0252050c1e70141036e10281aa81b3087c12040d3806a04a205dc025122902de08e81fc815b00d405640a183ee06ca043caff30a9015e3ee862b10c1002e0438b4f004a2d3405b805700c2585c59b800b16960284ae7890512ea00943a38b4c816f1c0c58240a98822082430d8703066e20ac81c405780162d2c01285251699002e0128b4d010e2d3c582870300162d14030805701f6104431080a9166e06acbf2882b038902a60438b4f00162d1402b80fb0c422c140548025169a088c05b897112da176409d8b2e816f00945a68087169e1c0c427806104de1d14288872704822c6202bc057298a2cda054d76b010e2d3c0128b4d166e045402bc21710ca5ddc0438b4f160a10340128b4d0e061c74005859316861c9454589f3290a00a44bc81dd125e13e423c86fa8017002c0c08b368017002cb1780fa801702840128b4d001614a45a1872500ae0184c02400b80ae002a050c087169e103458240578a22060459b80572bbe03ea02bc511004a2d34110855b010e2d3c0309561081e015c5a486250cc1021e0508801010d02860438b052bca2cdc0128b4d1696149401c80fb01aa180c3288b49011f1ec44ed40878a3a217c5a285bf29c62d1c58295e5166e00945a694fd01f63e5c48289750f3614a45a18d3715de0f2c0e74063a9aa003c03140858e020cfa03cc02504fd01c63d986d7043101ae057816e80a301847d4403f8f66267a017c02f0f061d6c05782d7030648e41b581c1034e00fcb4a922f09ca1c7401c80fa807f1d5c3ad402f8eb600bc6ef4017804a005c12e4035802e00e406780c7100a01a400c803f044220040288085006a566c192879b00e1014601c83cb00a100fe00b8019018e2014a7f80db00d25a6c057827903f602640914017818e53fc03480af007e2c4c00b8b0f00d6026c15b8b010052033cb4f80c729fe0a9405780df00f223da035c03f00d202bc589801700d6297c0578069161e0064b098b03018e53fc152880504ca098c067969b0a8e20b406c80df00f223dc0b98b0107460ae43c8812712ba1b32035c0192c2600fc00b80c7100a098c067969b05ea01d4035802900d202bc5898b0300c207cc5878613004a2c4410787f912a225d4291884f01b20b14a39882b0e8501ae034888c802f02bc00c9613007e005c034806a802f2194034962f0566370406f82c5002d00fe00c80c7007e023cb1783cb00520146110880504ca098ca7f80cf05ea612c18f8051060a021a047c019079600a401f8019018e201413194ff019e5a6c047940930960c7c012827929aa0c042d0859d0bfe2ce4556827106b9023e04780e50426079c063880529fe036c0078069015e2ad40a18e510f624aa41a7408f807e00a403c8019018e2014131969b01da553c093804680f302bc0128198807f0bd401f407185ea01d44328221018e033c0e781f127f101be3808cd480931e6c0fd403f8b9a01d2019c003145d002e0308001807e02dc050926900de436c0478071246a01e4000800b24de00fc2c5877f0ba21dd43598a0500660a8c361869522b609dc3df87c504ce0ad49a58048814301e40478071006648d4037915b140a436c0128165001649bc2b180f905121a7405d926c806701bc86d808f00e248d403c80330001023e0388261007d01c600587c924dd00ce005835b24dd002e05096a300de436c019923502ca01c48ad86a10af63ecc10e800a806701bc86d807122b6023c13b8acb116e225cb518fb301524fc492280f70065023e04792250696491405480b7ad463eca054c06f21b601c48ad857b02c6535407a9064811f01c48ad86a100de436c2bd80f7047a01bc86d807122b615ec9f88e8301c2) (q (ReplayFast.packedGroup 6 0x2954c29811f009d012e47289370b55008e1e5822130a6009433e80230f6214a40ba808b044a08dcc5d818505c61f2400780030096591415080948097088400898bb009600a402c86411d5a2982025d4fd2bc21faa011c22130a621940758037002214a401480250096008c026808b044a013e3f08176809b08b40aa810b0ef5008e2c295af0349006e3f084b7097657e429c81f90036008c05b404b80960acc294802505c6003cc6d84b92c5e03ac1d180370022060429480290a2201a4012817d001603ec06d804d0b8e362a026c13300c216a41ed404b8442614c07580110a5200a402580450116003c11298db0fc205f2025c221002200a402580cb01d1012e07580110a5201a401287c905c6003c25e804b0b9a002a025c96f031a4c8a01bc011044200a4c2540118022006401b87cb0442198c0078529005224ec051970d1d6100fec6d80c9039d00de10d801181ba088401483cb011600dc00880c5100a53fc09686c304c60c7c50288650dae0c142fe82b9014100de1e5801d8442009438e803730a500461e5802900220a8c027808b29aa281406e82210a5201a4432804d31b600fc1b6972f06d60d4c14688f505ca0074b1781cd03e217d42b28085008900fe29480dd079600a400882a32ac60134c6d86d310ca013c04594d5140a08840c0806901c600fc00e80bf2c5e07c4025831100ee07bc03880e706b217cc2fa81ff07e602140308308810b1234056805c80e300a4a6a8181004a4fe4041893a80972814034837104023b3404880ff009602b4135404d811614a40e787a101dd00fe3698865079600a41519563009e022ca6a8a0501ba08840c08025007e25cc47a8a550f66197c05f809d051e0d6c1ac87e52f0a05149fc8641010617c2008c08b00520f2c5028181025a1b0c0428011009a030413a88650dae01c452a8ecd0fca0384213983e810b1b5c361808b00520f2c50280dd04420604294851110ca021405f85332e12614a042c6c3025a02ac0348025055e578c14d80c3016e026c4418ecd0fca05142138ab70026037c0ab810700be31b462d808518bd038e43282d301c61e5a028c3c5135207e2000cde50002014400c82991fda0a5c96081670032584c069405180020064028802902050146012829d053e1aac02881131c3e4c52028d2c123aa000406380af241e0c3417b806915fa01441b592e301f25b4a089c2930df20004089829f05260a7404d8115057e046410f844e82333fb4960800102ce034a08ac91d0001044e3da821480d7009401a806a821f02bc630410d81d613fa083cc5d1916324c64682ab18fd040603481f3001503f6380871d264503e600198d280971f2402580f782c60702071c7db040102c667d816301c501467f681612221012e028804b01610326353814a81633f54064800f1f96138c2668fd301623f3a064cfd11faa081c26e84d91fa65ac47e540b18162003c7d48061152a3cfc711809d090a0802058c757059d01fe4678b3108022b7203ac3cb0f361f7c20d80f713450156022806916ba01d402a8da900fe585c6b3820b10a603e408084490192241c6d2892f10ca041c3d891f30b26046c07e8d972f6634845e68641027e02c46a1808b27b9041e034813d16b90406b0b807505ea020a07ec04500ea21948f985932fae14440eb40f9808a01546d4807f2c2e359c0a480c91b4a088401e806916ba082c42984490b8e367447f88d500ea21948f985931b2e53945e4810f1a41032628f8a3280ff01fc6b39613046a00f203fc06916ba10ec1d58a71007a01fc0648da480ff01a403f40c980d22d7408d813c80ab01a45ae95e51ace082c01c8bcd0b9e369442d91f32b2a539403a85291b2e0324394804508620bd40348b5d0bf6189c6d18187095258743258d43027e050469080551b3903de01b881e81df21943d8817502e207f2021c0432ab2174c25540eb879637aa032c5a105be01d2022c0f91aa603dc0228c9d309e1034a7e8d84808b01140f080f91aa601a4005820b004a360c030950311fe23c448388a301fa146c6bb851100ea0bd407b8221003e2a2464e806529fa635c48d80bd01f635fc2fd850b29f606bc4f48d39015657344ad80ea80cb03e46a980690016082c0128d8300c2540c482897500ea1c9c03297e6808b2a2400f80f701fa14440128d830a3635dc03a872700c203e46a980690016082ca8188ff11aa0bfc1528c9d054e34e4068822101de0914022855d105a030c20c819281fb00946c180750e4e03e46a980f700c2327407e94fd01f6613cc0240fd993a03e46a980690016082c0128d8300ea1c9c0308d8500ca1034c2a40f981ee088c1e8801f803e03de6c080690b9e002a00fcc2d00c201a400f800b0302354c012824500ea360c6bb87270a360e6a078c8990af2001206cc57f0009017623f8251036d00f60788c2710d603c4613801301f20364602805d007a2df410280f718ae30cc02b80b3082a286460c40f9807a2df407b8c5701e2309c288818118a6557c4a688a1186648546fa403d81ee315c0788c2700ba03e41fe8417002630643ea803d0a220604629820d2a3230ca01ec01301ee00f207cc0f110d6309a07bc0f12bca309a078c0f1043601a400f8245187630cc1d1805d01ee2194b1793b301f22df44ce8c5681f32194b1793b305662df462b8595189d) (ReplayFast.packedGroup 6 0x5e102813f02d2173408880550f42167429885432ab236ba00ac00b000e0014b0b801107d201a4784801900521444012871d2c0200546128b3d00f63ee200ac0190035002e005800d800e057a005c511002e0014003800d002a02a400c800a802b01a40088f09003214440128015176a1c0c07d94b713d90056288840d002a53da00bc005000e585c03480190a22173c162815d168100360038019000a037c0068bf5002e585c64c401780d22c4c28883ab1ffa1864652400d800e006400280df0a22557c4ab89092ac2585c64580df0a22557c4a88975004a05640094007ac2e004400380170b9e034a003c277000a01a40088f09000e00341f4801d004a004c6d98bd91ae2273c50e890711fa010c48088d1124e228c0088511004a13c46c880b30c462a6caa8962709da13bc49187d1095d00760088005001a0fa400380691e1209dc288801d09e2007c5d98c951ae605fc6ab884f0f46188c0118749049e25e44b887d11146249c468896d2c4e06c427682f30eda12bc5654023909e20ac39387fd19ca2654a4e88d3054a0bc200fc5110037215c3dc936a801b0014003800d003601a40088f090a22007c0118027194a1864a608ffd0e4e1d9404f8c6c804f1444034802b01a9008e288800500d200447848007001a006c00f85cf15c9007e00f80df01f6103430b8086803f186c2078086803700941f1806900223c2428886d5296e1962006c005001a002e2e7800a802b185c07d400d80d200942e78b6a801700442888069004a0b145718b670ffe2cfa003c025002258042e78100800b00940038005001600e41e582ca80170014075800f00520f2c00c8014800b01a40068039000e0044014899b061e002c00f801b018202fc00280270046034c5239272804700344cd806900720c3c005801b018202fc0138029000e007c002800f002200b432d87650d7e008c30b81e904b500b605f80c100720c3c014886f051a275466a4027804a004c0348039000e040416582ad004e1d92002c0bf01820374012801300d200e40e4831b0e4221bc3b280050202009e38086be800b01a4008865b00720c3c003819f001e00a401180d316163ee492b90df0b7a0012011c02919a9006e014800700d2003401c830f0016007c01280131336084c00885112d3e090cb6c80cf0196033406883fd0832074455e85fb003601ac069806f00c1006e010802301e6006a011d4f7160631744d78c9880430c84650401f940a27ba005c0af001a00e40038213033e003c014800b04861064170936310220dac1b68653016a058400f92570576001200fc1f3003e03c44a5401f815e0b6a005c99b00d2003401c8007004a030405f801f0046008400f80af133600340148fb902ce003c057925700523ee40118233017e030406e80690072001c109819f001604dc0ef8a430e42009c86f81c905da1ed402e4027800a156c2b682e724e1001601280051122225444088b52cee248c8db803b22c1008e057800f005201a4011924b0832071c0e6947b02420174005401f81820374057899b001a001c109819f001e00a4034801f00463ee492b924b038e5cbc0e690df024249cc00580d904a2015c4488e23140a2204a7f82872cee02e414991b6804702bc01c801100520094b0081010b9616c409a8196803f02fc06080690072001c012801f00430b2c080817b074e1034156872d0e0a34aa00fc0af001e0caa00ad25709463ee2006c00d003e02bc017801500f2010200fc99b0072084c007801100520094009802301ba030405f8079003e008400b806b00c2185c38092dd063606ec390826d1b31007e03c8025002600e400780110a2248ec9179601002a007c60e8c8a803f1c042718ffd1931005601c8079247604040148fa9245a071c07b400d8466084c008802900d2003405389e90832063c12181ff051a0374060868d2ee639ec082833903aa01cc05d400d80720c740038029004a033c01a969f247602fc165809f001a2014ab18226801b03041198213001a0bb4131801500a1001e014827700fa00b400f80270f9202fc06080dd001e16840e6831b0c5a001c3908030804f00b400f800f0f42168401680690a2200a40088037007e009c1fe800b000603ac11a85fb01620422013c029024a007e01b804504ee0064016801f06c6009c20f841907fa08d4109800f002200a428882e1303604340844027801e0734c138044803f00b40148ddd04ee000c01b802d003e001c008806901ba030405f831b0e42124a00fc213001e43840c581910f5e009c00f402d805200b201bc029006e00b60168361048500de13b8019006e03ac00780292d3e16ac1778936807f00a40524037807202fc007800301d61f2413b8019002200a41dc8089022e0fbca7f81c314ca128c7c38fb915820bec2e781f28047084c00880291549007600889ce8037006c00e820b04a9007604789d930a9006e64a8d7319ca4fb46984011801e008c00885290052009400d8de3003200fc17198150096013200dc00f002214a401486d300360184472979f1275006e011801d0da6003c008852900522394502979f02fa00a4007852900222394bcf893b015e009404980cb0442614c432808b006e0604034801b01ea08bc2ef8a85010603f4035404d804601a40c0806310ca14a45e3885d0022088401480250116))) (q (ReplayFast.packedGroup 4 0xb7c3ee805500be358a00ac011011900260058007000a0044288800d01d600641e389a30fbe005400b800d01d600240194017904617ec3c38020802b0034075800b0032003c00480150b550026003800d01d6039400580bd000a003c008802900320abc02989a30772156c3ed87df297a002402d84a31219005600680eb000e208c0f6800b001e00a400c893a801b086c005c01d0796006c18e800704661e6c03385fb00920ff477580bd001a002c00280110a2201a400b84070b86005406a80d7037a07d200ec3cb00360c7400382330f36019c2fd804907fa01a400e8eeb000a00440058f090a22005c20385c3015e11047fe890702a6228cb1c86508037001c0078011005201a400d83cb0476005a00dc0070036007642d8074803701a400880070746005c005800500360ff464285cf0b9201fc3d3806d2c69006e00380bd001a001c05e94ff002b0e8c0038eeb015e0e8c00280690022002c78480070a22009420385c30f3613ac00a85fb29361be4328801b04725fb200bc09909d50056008851100d2009406a8081012e0e9c02f8cd0801b0f740a3400bae2a001e01280150026002c0088db3000a2f64208806916ce08140068d7110a6001c00c936b120e23f4481889d007a0eac007802900f6171c6d580171a4e0ee4a0e84271f91) (q (ReplayFast.packedGroup 3 0x40148003306900160148004800300d40018025015e006406380132c2e034c01483cb000e630c087851b0bae011c2358000800f00a4001961701a600943608e490442173c12e400581da000e003879b00120034001800b000e006420d842107fa02f4002800f002200a4034802500fa0e8c1b08017002a0a842d082df10b22a7c02a401580d2004478485110f6202642e1840729ee11040a98907114658e2006c00b1bd5000e0038009001602f40078029002a006c006800306c21f0c08b82a100ca0bd47408acc8037002c014807d002f001c2fd800500d2004400484211e120ff40078511004a0d84c4285a100ca) (ReplayFast.packedGroup 0 0x529aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39217 : (runProg 6 (evenMask 217) (s39217,get4 s39217 0) p39217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h72 h86 h88 h90 h100 h102 h108 h116 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3203,Z6861,(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z4250,Z7434,(R u79 Z757 79)⟩,⟨Z1503,Z5216,Z1503,Z1503⟩,⟨Z2351,Z6088,Z2351,Z2351⟩⟩,⟨⟨(R u72 Z173 72),Z3352,Z6982,(R u72 Z173 72)⟩,⟨Z976,Z4544,Z7578,Z976⟩,⟨(R u36 Z1773 36),(R (R Z5354 u86 86) u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2529 113),Z6336,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3615,Z7119,(R u65 Z440 65)⟩,⟨Z1154,(R Z4940 u86 86),Z7733,Z1154⟩,⟨Z2009,Z5591,Z2009,Z2009⟩,⟨Z2767,Z6576,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z619 15),Z3847,Z7239,(R u15 Z619 15)⟩,⟨Z1343,(R Z5073 u86 86),Z1343,Z1343⟩,⟨Z2155,(R Z5798 u102 102),Z2155,Z2155⟩,⟨Z2961,Z6762,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3227,Z6893,(R u65 Z27 65)⟩,⟨(R u79 (R u72 Z793 72) 79),(R Z4302 u86 86),(R Z7491 u88 88),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u90 Z1539 90),Z5262,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2367,Z6146,Z2367,Z2367⟩⟩,⟨⟨(R u65 Z233 65),Z3452,Z7007,(R u65 Z233 65)⟩,⟨(R u116 Z1016 116),Z4628,Z7606,(R u116 Z1016 116)⟩,⟨(R u36 Z1831 36),(R (R Z5386 u86 86) u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2550 49),(R Z6388 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3671,Z7151,(R u90 Z488 90)⟩,⟨Z1193,Z4979,Z7765,Z1193⟩,⟨(R u36 Z2042 36),Z5635,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6658,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z676,Z3884,Z7292,Z676⟩,⟨Z1393,Z5126,Z1393,Z1393⟩,⟨(R Z2188 u108 108),Z5843,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R u90 Z3007 90) 124),Z6786,(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3256 127),Z6916,(R u1 Z44 1)⟩,⟨Z887,Z4356,(R Z7513 u88 88),Z887⟩,⟨Z1627,Z5294,Z1627,Z1627⟩,⟨(R Z2399 u102 102),Z6206,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u72 Z284 72),Z3508,Z7051,(R u72 Z284 72)⟩,⟨(R Z1071 u86 86),Z4696,Z7645,(R Z1071 u86 86)⟩,⟨Z1923,(R Z5408 u86 86),Z1923,Z1923⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6454,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u15 Z519 15),Z3735,(R Z7188 u88 88),(R u15 Z519 15)⟩,⟨(R u90 Z1268 90),Z5011,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2109,Z5689,Z2109,Z2109⟩,⟨Z2875,Z6720,Z2875,Z2875⟩⟩,⟨⟨Z710,Z4098,Z7332,Z710⟩,⟨(R u124 Z1430 124),(R Z5161 u102 102),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u44 Z2246 44),Z5970,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3101 124),Z6812,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3294 127),(R Z6950 u88 88),(R u1 Z104 1)⟩,⟨Z948,Z4498,(R Z7538 u88 88),Z948⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5319 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2502 u108 108),Z6270,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u72 Z390 72),Z3555,(R Z7094 u88 88),(R u72 Z390 72)⟩,⟨Z1089,Z4917,Z7689,Z1089⟩,⟨Z1940,Z5457,Z1940,Z1940⟩,⟨(R u49 Z2707 49),Z6534,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z579,Z3774,(R Z7213 u88 88),Z579⟩,⟨(R u90 Z1326 90),Z5043,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2139 44),Z5732,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2920 49),Z6741,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z732 15),Z4168,(R Z7399 u88 88),(R u15 Z732 15)⟩,⟨Z1470,(R Z5195 u86 86),Z1470,Z1470⟩,⟨Z2327,Z6030,Z2327,Z2327⟩,⟨(R u127 Z3162 127),Z6833,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3212,Z6872,(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R Z4266 u86 86),Z7438,(R u15 Z762 15)⟩,⟨Z1510,Z5236,Z1510,Z1510⟩,⟨Z2355,Z6102,Z2355,Z2355⟩⟩,⟨⟨(R Z191 u100 100),Z3376,Z6986,(R Z191 u100 100)⟩,⟨Z984,(R Z4594 u102 102),Z7588,Z984⟩,⟨(R Z1812 u100 100),(R Z5362 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2533 113),(R Z6354 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3619,Z7126,(R u65 Z449 65)⟩,⟨Z1174,(R Z4945 u86 86),Z7741,Z1174⟩,⟨Z2025,Z5601,Z2025,Z2025⟩,⟨Z2775,Z6602,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z634 15),Z3861,Z7248,(R u15 Z634 15)⟩,⟨Z1362,(R Z5080 u86 86),Z1362,Z1362⟩,⟨Z2169,(R Z5803 u102 102),Z2169,Z2169⟩,⟨(R (R Z2989 u26 26) u60 60),Z6767,(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3234 63),Z6900,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4318,(R Z7499 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1553,Z5267,Z1553,Z1553⟩,⟨Z2378,Z6166,Z2378,Z2378⟩⟩,⟨⟨Z244,Z3462,Z7014,Z244⟩,⟨Z1026,Z4648,Z7614,Z1026⟩,⟨Z1873,(R Z5391 u86 86),Z1873,Z1873⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6406,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z496,Z3680,Z7162,Z496⟩,⟨(R Z1203 u8 8),Z4987,Z7775,(R Z1203 u8 8)⟩,⟨(R u72 Z2065 72),Z5649,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u63 Z2826 63),Z6672,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z690,Z3930,(R Z7308 u88 88),Z690⟩,⟨Z1402,Z5134,Z1402,Z1402⟩,⟨(R u44 Z2198 44),Z5851,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3018,(R Z6794 u88 88),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3260 127),(R Z6932 u88 88),(R u65 Z64 65)⟩,⟨(R u90 Z905 90),Z4444,(R Z7518 u88 88),(R u90 Z905 90)⟩,⟨Z1631,Z5300,Z1631,Z1631⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6226,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3521,Z7058,(R u15 Z320 15)⟩,⟨Z1077,Z4710,Z7651,Z1077⟩,⟨Z1928,(R Z5416 u86 86),Z1928,Z1928⟩,⟨(R u113 Z2634 113),Z6470,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3756,Z7192,(R u79 Z543 79)⟩,⟨Z1287,(R Z5024 u102 102),Z1287,Z1287⟩,⟨Z2121,Z5698,Z2121,Z2121⟩,⟨Z2883,Z6727,Z2883,Z2883⟩⟩,⟨⟨Z715,Z4108,Z7341,Z715⟩,⟨(R u90 Z1434 90),Z5173,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5986,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u124 (R u116 Z3112 116) 124),Z6818,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3298 127),(R Z6957 u88 88),(R u65 Z117 65)⟩,⟨Z960,(R Z4518 u102 102),(R Z7546 u88 88),Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5323 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2509 49),Z6290,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3561,Z7099,(R (R u72 Z400 72) u88 88)⟩,⟨Z1093,Z4922,Z7695,Z1093⟩,⟨Z1944,Z5463,Z1944,Z1944⟩,⟨(R u113 Z2732 113),Z6542,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z586,Z3816,Z7219,Z586⟩,⟨(R u90 Z1330 90),Z5053,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2143,Z5737,Z2143,Z2143⟩,⟨(R u49 Z2929 49),Z6747,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z744 79),Z4180,(R Z7404 u88 88),(R u79 Z744 79)⟩,⟨Z1481,(R Z5200 u86 86),Z1481,Z1481⟩,⟨Z2331,(R Z6046 u88 88),Z2331,Z2331⟩,⟨(R u127 Z3166 127),Z6839,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3219,Z6883,(R u65 Z19 65)⟩,⟨(R u79 Z785 79),(R (R Z4280 u86 86) u102 102),Z7451,(R u79 Z785 79)⟩,⟨Z1520,Z5243,Z1520,Z1520⟩,⟨Z2359,Z6118,Z2359,Z2359⟩⟩,⟨⟨(R u1 Z206 1),Z3413,Z6993,(R u1 Z206 1)⟩,⟨Z999,(R Z4604 u102 102),Z7593,Z999⟩,⟨Z1817,(R Z5367 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2537 113),(R Z6362 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z459,Z3639,Z7130,Z459⟩,⟨(R Z1180 u88 88),(R Z4949 u86 86),Z7747,(R Z1180 u88 88)⟩,⟨Z2030,(R Z5618 u102 102),Z2030,Z2030⟩,⟨Z2779,Z6622,Z2779,Z2779⟩⟩,⟨⟨(R u79 Z648 79),Z3874,Z7257,(R u79 Z648 79)⟩,⟨Z1370,(R Z5084 u86 86),Z1370,Z1370⟩,⟨Z2180,(R Z5811 u102 102),Z2180,Z2180⟩,⟨(R u124 Z2994 124),Z6777,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3248 127),Z6905,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4334 u102 102),(R Z7503 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5281 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2386,(R Z6178 u88 88),Z2386,Z2386⟩⟩,⟨⟨Z265,Z3489,Z7025,Z265⟩,⟨Z1045,Z4658,Z7632,Z1045⟩,⟨Z1911,(R Z5398 u86 86),Z1911,Z1911⟩,⟨(R u113 Z2574 113),Z6418,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3688,(R Z7174 u88 88),(R u90 Z502 90)⟩,⟨Z1248,Z4995,Z7801,Z1248⟩,⟨Z2083,Z5659,Z2083,Z2083⟩,⟨(R u127 Z2841 127),Z6700,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z696,Z4062,(R Z7313 u88 88),Z696⟩,⟨(R (R Z1420 u26 26) u60 60),Z5141,(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2235,Z5865,Z2235,Z2235⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6798 u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3267 63),Z6937,(R u65 Z68 65)⟩,⟨Z925,Z4470,(R Z7524 u88 88),Z925⟩,⟨(R Z1654 u88 88),Z5306,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6242,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3528,Z7080,(R u79 (R u72 Z335 72) 79)⟩,⟨Z1081,Z4726,Z7663,Z1081⟩,⟨Z1932,Z5439,Z1932,Z1932⟩,⟨(R u116 Z2680 116),Z6494,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u79 Z551 79),Z3761,(R Z7202 u88 88),(R u79 Z551 79)⟩,⟨(R u90 Z1318 90),Z5029,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2130,(R Z5717 u102 102),Z2130,Z2130⟩,⟨Z2888,Z6733,Z2888,Z2888⟩⟩,⟨⟨Z719,(R Z4126 u86 86),Z7345,Z719⟩,⟨(R u124 Z1438 124),Z5178,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2295,Z5996,Z2295,Z2295⟩,⟨(R u63 Z3126 63),Z6822,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3323,Z6969,(R u65 Z128 65)⟩,⟨Z966,Z4526,(R Z7555 u88 88),Z966⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5341 u86 86),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2514 49),Z6302,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z3589,Z7108,(R (R u72 Z404 72) u88 88)⟩,⟨Z1100,Z4929,Z7703,Z1100⟩,⟨Z1977,Z5481,Z1977,Z1977⟩,⟨(R u113 Z2743 113),Z6554,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z605,Z3827,Z7227,Z605⟩,⟨(R u90 Z1334 90),Z5062,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 Z2147 44),Z5747,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2943 113),Z6751,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4192 u86 86),Z7412,(R u79 Z748 79)⟩,⟨Z1493,(R Z5204 u86 86),Z1493,Z1493⟩,⟨Z2342,Z6062,Z2342,Z2342⟩,⟨Z3194,Z6844,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3223,Z6888,(R u65 Z23 65)⟩,⟨(R u79 (R u72 Z789 72) 79),(R Z4292 u86 86),Z7472,(R u79 (R u72 Z789 72) 79)⟩,⟨(R u90 Z1532 90),Z5255,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2363,Z6132,Z2363,Z2363⟩⟩,⟨⟨(R u65 Z225 65),Z3420,Z6999,(R u65 Z225 65)⟩,⟨(R u116 Z1006 116),(R Z4612 u102 102),Z7599,(R u116 Z1006 116)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5372 u86 86),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2546 49),(R Z6370 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3651,Z7136,(R Z483 u26 26)⟩,⟨Z1186,(R Z4957 u102 102),Z7755,Z1186⟩,⟨(R u36 Z2035 36),Z5625,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2801 u86 86),Z6638,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z659 79),Z3879,Z7270,(R u79 Z659 79)⟩,⟨Z1388,Z5098,Z1388,Z1388⟩,⟨(R Z2184 u108 108),Z5832,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3003 124),Z6781,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3252 127),Z6909,(R u1 Z40 1)⟩,⟨Z876,Z4343,(R Z7508 u88 88),Z876⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5288,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2395 u102 102),Z6194,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R Z271 u8 8),Z3496,Z7038,(R Z271 u8 8)⟩,⟨Z1064,Z4676,Z7636,Z1064⟩,⟨(R Z1918 u102 102),(R Z5403 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2609 49),Z6436,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z507,Z3704,Z7181,Z507⟩,⟨(R u90 Z1262 90),Z5005,Z7817,(R u90 Z1262 90)⟩,⟨Z2104,(R Z5673 u102 102),Z2104,Z2104⟩,⟨(R u127 Z2850 127),Z6716,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z705,(R Z4086 u102 102),(R Z7319 u88 88),Z705⟩,⟨(R u124 (R u90 Z1424 90) 124),(R Z5157 u102 102),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R Z2240 u108 108),Z5958,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6804 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨Z87,(R u63 Z3274 63),(R Z6946 u88 88),Z87⟩,⟨Z936,Z4486,(R Z7530 u88 88),Z936⟩,⟨Z1659,(R Z5314 u86 86),Z1659,Z1659⟩,⟨Z2478,Z6256,Z2478,Z2478⟩⟩,⟨⟨(R u79 Z346 79),Z3542,(R Z7086 u88 88),(R u79 Z346 79)⟩,⟨Z1085,Z4910,Z7674,Z1085⟩,⟨Z1936,Z5450,Z1936,Z1936⟩,⟨(R u124 (R u116 Z2691 116) 124),Z6518,(R u124 (R u116 Z2691 116) 124),(R u124 (R u116 Z2691 116) 124)⟩⟩,⟨⟨Z562,Z3765,(R Z7206 u88 88),Z562⟩,⟨(R u90 Z1322 90),Z5037,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2135,(R Z5722 u102 102),Z2135,Z2135⟩,⟨Z2899,Z6737,Z2899,Z2899⟩⟩,⟨⟨Z723,Z4148,Z7361,Z723⟩,⟨Z1452,Z5187,Z1452,Z1452⟩,⟨Z2317,Z6025,Z2317,Z2317⟩,⟨(R u127 Z3151 127),Z6829,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z141,Z3327,Z6973,Z141⟩,⟨Z971,Z4536,Z7567,Z971⟩,⟨Z1765,(R Z5348 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2525 113),Z6318,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3598,Z7112,(R u1 Z415 1)⟩,⟨Z1135,Z4934,Z7710,Z1135⟩,⟨Z2002,Z5493,Z2002,Z2002⟩,⟨Z2753,Z6566,Z2753,Z2753⟩⟩,⟨⟨(R Z615 u108 108),Z3831,Z7231,(R Z615 u108 108)⟩,⟨(R u90 Z1338 90),Z5068,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u44 Z2151 44),(R Z5792 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2953 113),Z6755,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z752 79),Z4226,Z7424,(R u79 Z752 79)⟩,⟨Z1497,Z5211,Z1497,Z1497⟩,⟨Z2347,Z6072,Z2347,Z2347⟩,⟨Z3199,Z6849,Z3199,Z3199⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3208,Z6862,(R u1 Z4 1)⟩,⟨Z758,(R Z4254 u86 86),Z7435,Z758⟩,⟨Z1504,Z5218,Z1504,Z1504⟩,⟨Z2352,Z6094,Z2352,Z2352⟩⟩,⟨⟨(R u72 Z178 72),Z3357,Z6983,(R u72 Z178 72)⟩,⟨Z978,Z4550,Z7579,Z978⟩,⟨Z1785,(R Z5356 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2530 113),Z6342,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3616,Z7120,(R u65 Z441 65)⟩,⟨Z1167,(R Z4941 u86 86),Z7734,Z1167⟩,⟨Z2010,Z5594,Z2010,Z2010⟩,⟨Z2768,Z6580,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z620 15),Z3848,Z7240,(R u15 Z620 15)⟩,⟨Z1350,(R Z5075 u86 86),Z1350,Z1350⟩,⟨Z2156,(R Z5799 u102 102),Z2156,Z2156⟩,⟨Z2965,Z6763,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3228,Z6895,(R u65 Z28 65)⟩,⟨(R u79 Z794 79),(R Z4303 u86 86),(R Z7492 u88 88),(R u79 Z794 79)⟩,⟨Z1542,Z5263,Z1542,Z1542⟩,⟨Z2368,Z6154,Z2368,Z2368⟩⟩,⟨⟨(R u65 Z237 65),Z3456,Z7009,(R u65 Z237 65)⟩,⟨(R Z1017 u88 88),Z4636,Z7608,(R Z1017 u88 88)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5387 u86 86) u102 102),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2551 49),(R Z6394 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3672,Z7157,(R u90 Z491 90)⟩,⟨Z1195,(R Z4982 u102 102),Z7768,Z1195⟩,⟨Z2044,Z5637,Z2044,Z2044⟩,⟨Z2806,Z6660,Z2806,Z2806⟩⟩,⟨⟨Z682,Z3885,(R Z7293 u88 88),Z682⟩,⟨Z1394,Z5127,Z1394,Z1394⟩,⟨Z2189,Z5844,Z2189,Z2189⟩,⟨Z3008,Z6791,Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3257 127),(R Z6918 u88 88),(R u1 Z45 1)⟩,⟨(R Z888 u26 26),Z4358,(R Z7514 u88 88),(R Z888 u26 26)⟩,⟨Z1628,Z5295,Z1628,Z1628⟩,⟨(R Z2400 u102 102),Z6210,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3510,Z7052,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),Z4700,Z7646,(R Z1072 u86 86)⟩,⟨Z1925,(R Z5409 u86 86),Z1925,Z1925⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6458,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u15 Z530 15),Z3738,Z7189,(R u15 Z530 15)⟩,⟨Z1273,(R Z5021 u102 102),Z1273,Z1273⟩,⟨Z2110,Z5690,Z2110,Z2110⟩,⟨(R Z2880 u52 52),Z6721,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z711,Z4100,Z7333,Z711⟩,⟨(R u90 Z1431 90),(R Z5162 u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5974 u88 88),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6814,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩⟩,⟨⟨⟨Z113,(R u127 (R u124 Z3295 124) 127),(R Z6951 u88 88),Z113⟩,⟨Z949,Z4500,(R Z7539 u88 88),Z949⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5320 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2503 u108 108),Z6278,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u72 Z392 72),Z3557,Z7096,(R u72 Z392 72)⟩,⟨Z1090,Z4918,Z7690,Z1090⟩,⟨Z1941,Z5458,Z1941,Z1941⟩,⟨(R u49 Z2719 49),Z6536,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u44 Z580 44),Z3810,(R Z7214 u88 88),(R u44 Z580 44)⟩,⟨(R u90 Z1327 90),Z5044,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2140 44),Z5733,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u49 Z2921 49),Z6742,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z741 15),Z4172,(R Z7400 u88 88),(R u15 Z741 15)⟩,⟨Z1471,(R Z5196 u86 86),Z1471,Z1471⟩,⟨Z2328,Z6034,Z2328,Z2328⟩,⟨(R u127 Z3163 127),Z6835,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3213,Z6873,(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R Z4270 u86 86),Z7442,(R u15 Z764 15)⟩,⟨Z1514,(R Z5238 u102 102),Z1514,Z1514⟩,⟨Z2356,Z6106,Z2356,Z2356⟩⟩,⟨⟨Z194,Z3378,Z6990,Z194⟩,⟨Z987,(R Z4596 u102 102),Z7589,Z987⟩,⟨(R Z1813 u100 100),(R (R Z5364 u86 86) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2534 113),(R Z6355 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3620,Z7127,(R u65 Z450 65)⟩,⟨(R Z1176 u88 88),(R Z4946 u86 86),Z7742,(R Z1176 u88 88)⟩,⟨Z2027,Z5604,Z2027,Z2027⟩,⟨Z2776,Z6604,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z645 79),Z3866,Z7249,(R u79 Z645 79)⟩,⟨Z1364,(R Z5081 u86 86),Z1364,Z1364⟩,⟨Z2170,(R Z5804 u102 102),Z2170,Z2170⟩,⟨(R Z2990 u26 26),Z6768,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3238 63),Z6901,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4322,(R Z7500 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5277 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2380,Z6168,Z2380,Z2380⟩⟩,⟨⟨Z247,Z3465,Z7015,Z247⟩,⟨Z1031,Z4652,Z7617,Z1031⟩,⟨Z1894,(R Z5393 u86 86),Z1894,Z1894⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6410,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u90 Z497 90),Z3682,Z7169,(R u90 Z497 90)⟩,⟨(R Z1208 u8 8),Z4990,Z7780,(R Z1208 u8 8)⟩,⟨(R u72 Z2066 72),Z5651,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u127 Z2834 127),Z6694,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z691,Z4052,(R Z7309 u88 88),Z691⟩,⟨Z1411,Z5135,Z1411,Z1411⟩,⟨Z2215,Z5857,Z2215,Z2215⟩,⟨(R u63 Z3037 63),(R Z6795 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3261 127),Z6934,(R u65 Z65 65)⟩,⟨(R Z913 u86 86),Z4448,(R Z7520 u88 88),(R Z913 u86 86)⟩,⟨Z1644,Z5302,Z1644,Z1644⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6230,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3522,(R Z7068 u88 88),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1078,Z4712,Z7653,Z1078⟩,⟨Z1929,Z5432,Z1929,Z1929⟩,⟨(R u113 Z2635 113),Z6478,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3758,Z7193,(R u79 Z544 79)⟩,⟨(R u90 Z1315 90),(R Z5025 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2122,Z5699,Z2122,Z2122⟩,⟨(R Z2884 u52 52),Z6729,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z716,Z4110,Z7342,Z716⟩,⟨(R u124 (R u90 Z1435 90) 124),Z5174,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨(R u44 Z2255 44),Z5990,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 (R u116 Z3115 116) 124),Z6819,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3299 127),(R Z6958 u88 88),(R u65 Z118 65)⟩,⟨Z961,(R Z4520 u102 102),(R Z7548 u88 88),Z961⟩,⟨Z1712,(R Z5324 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2510 49),(R Z6294 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u72 Z401 72),Z3572,Z7100,(R u72 Z401 72)⟩,⟨Z1094,Z4925,Z7696,Z1094⟩,⟨Z1946,(R Z5473 u102 102),Z1946,Z1946⟩,⟨(R u113 Z2733 113),Z6544,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z593,Z3817,Z7220,Z593⟩,⟨(R u90 Z1331 90),Z5055,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2144,Z5739,Z2144,Z2144⟩,⟨(R u49 Z2930 49),Z6748,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z745 79),Z4186,(R Z7407 u88 88),(R u79 Z745 79)⟩,⟨Z1482,(R Z5201 u86 86),Z1482,Z1482⟩,⟨Z2338,Z6050,Z2338,Z2338⟩,⟨Z3175,Z6840,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3220,Z6884,(R u65 Z20 65)⟩,⟨(R u79 (R u72 Z786 72) 79),(R Z4282 u86 86),Z7454,(R u79 (R u72 Z786 72) 79)⟩,⟨(R Z1525 u26 26),Z5244,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2360,Z6122,Z2360,Z2360⟩⟩,⟨⟨(R u1 Z211 1),Z3415,Z6994,(R u1 Z211 1)⟩,⟨(R u116 Z1000 116),(R Z4606 u102 102),Z7595,(R u116 Z1000 116)⟩,⟨(R u36 Z1819 36),(R Z5368 u86 86),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2538 113),(R Z6364 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z472,Z3641,Z7131,Z472⟩,⟨Z1181,(R Z4951 u86 86),Z7750,Z1181⟩,⟨(R u36 Z2031 36),(R Z5621 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2781,Z6624,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z656 79),Z3875,Z7258,(R u79 Z656 79)⟩,⟨Z1375,(R Z5085 u86 86),Z1375,Z1375⟩,⟨Z2181,(R Z5813 u102 102),Z2181,Z2181⟩,⟨(R u124 (R u90 Z2995 90) 124),Z6778,(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3249 127),Z6906,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4336 u102 102),(R Z7504 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5282 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2387,Z6182,Z2387,Z2387⟩⟩,⟨⟨Z267,Z3491,Z7026,Z267⟩,⟨Z1046,Z4660,Z7633,Z1046⟩,⟨Z1912,(R Z5399 u86 86),Z1912,Z1912⟩,⟨(R u113 Z2575 113),Z6422,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z503,Z3697,Z7176,Z503⟩,⟨(R Z1256 u26 26),Z4998,Z7806,(R Z1256 u26 26)⟩,⟨Z2084,Z5660,Z2084,Z2084⟩,⟨(R u127 Z2846 127),Z6710,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z697,Z4064,(R Z7314 u88 88),Z697⟩,⟨(R u90 Z1421 90),Z5144,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2236 u108 108),Z5870,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6799 u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3268 63),Z6939,(R u65 Z69 65)⟩,⟨Z926,Z4472,(R Z7525 u88 88),Z926⟩,⟨Z1655,Z5307,Z1655,Z1655⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6246,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3531,(R Z7083 u88 88),(R u79 Z340 79)⟩,⟨Z1082,Z4904,Z7665,Z1082⟩,⟨Z1933,Z5442,Z1933,Z1933⟩,⟨(R u124 (R u116 Z2682 116) 124),Z6496,(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩⟩,⟨⟨(R u79 Z555 79),Z3762,(R Z7203 u88 88),(R u79 Z555 79)⟩,⟨(R u90 Z1319 90),Z5032,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2131,(R Z5718 u102 102),Z2131,Z2131⟩,⟨(R u116 Z2891 116),(R Z6734 u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z720,Z4130,Z7351,Z720⟩,⟨(R u124 Z1439 124),Z5179,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2300,Z5998,Z2300,Z2300⟩,⟨(R u63 Z3127 63),Z6825,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3324,Z6970,(R u65 Z129 65)⟩,⟨Z967,Z4528,(R Z7562 u88 88),Z967⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5343 u86 86) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2515 49),Z6306,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z3591,Z7109,(R (R u72 Z405 72) u88 88)⟩,⟨Z1102,Z4930,Z7704,Z1102⟩,⟨Z1978,Z5484,Z1978,Z1978⟩,⟨(R u113 Z2744 113),Z6556,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z612,Z3828,Z7228,Z612⟩,⟨(R u90 Z1335 90),(R Z5064 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u44 Z2148 44),Z5749,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2946 113),Z6752,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z749 79),Z4194,Z7413,(R u79 Z749 79)⟩,⟨Z1494,(R Z5205 u86 86),Z1494,Z1494⟩,⟨Z2343,Z6064,Z2343,Z2343⟩,⟨Z3195,Z6846,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3224,Z6889,(R u65 Z24 65)⟩,⟨(R u79 Z790 79),(R Z4294 u86 86),Z7484,(R u79 Z790 79)⟩,⟨(R u90 Z1533 90),(R Z5259 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2364,Z6134,Z2364,Z2364⟩⟩,⟨⟨(R u65 Z226 65),Z3433,Z7000,(R u65 Z226 65)⟩,⟨Z1010,(R Z4618 u102 102),Z7601,Z1010⟩,⟨(R u36 Z1825 36),(R (R Z5382 u86 86) u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2547 49),(R Z6374 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3661,Z7138,(R Z484 u26 26)⟩,⟨Z1187,Z4959,Z7757,Z1187⟩,⟨(R u36 Z2036 36),Z5628,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6640,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z660 79),Z3880,Z7274,(R u79 Z660 79)⟩,⟨Z1389,Z5099,Z1389,Z1389⟩,⟨(R Z2185 u108 108),Z5839,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 (R u90 Z3004 90) 124),Z6782,(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3253 127),Z6910,(R u1 Z41 1)⟩,⟨Z877,Z4348,(R Z7510 u88 88),Z877⟩,⟨Z1606,Z5289,Z1606,Z1606⟩,⟨(R Z2396 u102 102),Z6196,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z272,Z3498,(R Z7039 u88 88),Z272⟩,⟨Z1065,Z4680,Z7641,Z1065⟩,⟨(R Z1919 u102 102),(R Z5404 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2610 49),Z6442,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z512,Z3706,Z7184,Z512⟩,⟨(R u90 Z1264 90),Z5006,Z7828,(R u90 Z1264 90)⟩,⟨Z2105,(R Z5676 u102 102),Z2105,Z2105⟩,⟨(R u127 Z2852 127),(R Z6717 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z706,(R Z4088 u102 102),Z7321,Z706⟩,⟨(R u124 Z1427 124),(R Z5158 u102 102),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2241,Z5962,Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R Z6805 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨Z88,(R u127 (R u124 Z3291 124) 127),(R Z6947 u88 88),Z88⟩,⟨Z939,Z4488,(R Z7532 u88 88),Z939⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5315 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2494,Z6258,Z2494,Z2494⟩⟩,⟨⟨(R u72 Z380 72),Z3547,(R Z7088 u88 88),(R u72 Z380 72)⟩,⟨Z1086,(R Z4912 u102 102),Z7677,Z1086⟩,⟨Z1937,Z5453,Z1937,Z1937⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6520,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z565,Z3769,(R Z7208 u88 88),Z565⟩,⟨(R u90 Z1323 90),Z5038,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2136,(R Z5724 u102 102),Z2136,Z2136⟩,⟨(R u116 Z2902 116),Z6738,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4156 u102 102),Z7375,(R u15 Z726 15)⟩,⟨Z1454,Z5189,Z1454,Z1454⟩,⟨Z2318,Z6026,Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z6830,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3328,Z6974,(R u36 Z161 36)⟩,⟨Z972,Z4538,Z7568,Z972⟩,⟨(R u36 Z1770 36),(R Z5349 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2526 113),Z6322,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3602,Z7114,(R u1 Z426 1)⟩,⟨Z1141,Z4936,Z7716,Z1141⟩,⟨Z2004,Z5495,Z2004,Z2004⟩,⟨Z2755,Z6568,Z2755,Z2755⟩⟩,⟨⟨(R Z616 u108 108),Z3832,Z7236,(R Z616 u108 108)⟩,⟨(R u90 Z1339 90),Z5069,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u44 Z2152 44),(R Z5793 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2955 113),Z6756,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z753 79),Z4238,Z7425,(R u79 Z753 79)⟩,⟨Z1499,(R Z5213 u102 102),Z1499,Z1499⟩,⟨Z2348,Z6076,Z2348,Z2348⟩,⟨Z3200,Z6854,Z3200,Z3200⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3209,Z6867,(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z4256 u86 86),Z7436,(R u15 Z759 15)⟩,⟨Z1508,Z5219,Z1508,Z1508⟩,⟨Z2353,Z6096,Z2353,Z2353⟩⟩,⟨⟨(R u72 Z179 72),Z3372,Z6984,(R u72 Z179 72)⟩,⟨Z981,Z4552,Z7582,Z981⟩,⟨Z1791,(R Z5359 u86 86),Z1791,Z1791⟩,⟨(R u113 Z2531 113),Z6346,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3617,Z7121,(R u65 Z446 65)⟩,⟨Z1168,(R (R Z4943 u86 86) u102 102),Z7739,Z1168⟩,⟨Z2015,Z5597,Z2015,Z2015⟩,⟨Z2769,Z6588,Z2769,Z2769⟩⟩,⟨⟨(R u15 Z621 15),Z3849,Z7241,(R u15 Z621 15)⟩,⟨Z1355,(R Z5077 u86 86),Z1355,Z1355⟩,⟨Z2167,(R Z5801 u102 102),Z2167,Z2167⟩,⟨(R Z2986 u60 60),Z6764,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3229,Z6897,(R u65 Z29 65)⟩,⟨Z811,(R Z4304 u86 86),(R Z7494 u88 88),Z811⟩,⟨(R u90 Z1545 90),Z5264,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2375,Z6156,Z2375,Z2375⟩⟩,⟨⟨(R u65 Z238 65),Z3458,Z7010,(R u65 Z238 65)⟩,⟨Z1023,Z4640,Z7611,Z1023⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z5389 u86 86) u102 102),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6398 u88 88),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z492,Z3675,Z7159,Z492⟩,⟨Z1197,Z4984,Z7772,Z1197⟩,⟨(R u36 Z2047 36),Z5639,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z2814 63),Z6666,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z688,(R Z3911 u86 86),Z7296,Z688⟩,⟨Z1399,(R Z5129 u102 102),Z1399,Z1399⟩,⟨(R u44 Z2191 44),Z5847,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u90 Z3009 90),Z6792,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3258 127),Z6920,(R u65 Z62 65)⟩,⟨(R Z889 u26 26),Z4366,(R Z7515 u88 88),(R Z889 u26 26)⟩,⟨Z1629,Z5297,Z1629,Z1629⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6218,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z300,Z3517,(R Z7054 u88 88),Z300⟩,⟨(R Z1074 u86 86),Z4706,Z7648,(R Z1074 u86 86)⟩,⟨Z1926,(R Z5412 u86 86),Z1926,Z1926⟩,⟨(R u113 Z2632 113),Z6462,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3739,Z7190,(R u15 Z531 15)⟩,⟨Z1274,(R Z5022 u102 102),Z1274,Z1274⟩,⟨Z2112,Z5692,Z2112,Z2112⟩,⟨(R Z2881 u52 52),Z6723,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z712,Z4104,Z7336,Z712⟩,⟨(R u90 Z1432 90),(R Z5164 u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u44 Z2249 44),Z5978,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 (R u116 Z3108 116) 124),Z6816,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 (R u124 Z3296 124) 127),(R Z6952 u88 88),(R u65 Z115 65)⟩,⟨Z950,Z4502,(R Z7542 u88 88),Z950⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5321 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2504,Z6280,Z2504,Z2504⟩⟩,⟨⟨(R u72 Z394 72),Z3559,Z7097,(R u72 Z394 72)⟩,⟨Z1091,Z4920,Z7691,Z1091⟩,⟨Z1942,Z5460,Z1942,Z1942⟩,⟨(R u113 Z2727 113),Z6538,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u44 Z581 44),Z3813,Z7217,(R u44 Z581 44)⟩,⟨(R u90 Z1328 90),Z5046,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2141,Z5734,Z2141,Z2141⟩,⟨(R u49 Z2926 49),Z6744,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z742 79),Z4176,(R Z7401 u88 88),(R u79 Z742 79)⟩,⟨Z1478,(R Z5197 u86 86),Z1478,Z1478⟩,⟨Z2329,Z6038,Z2329,Z2329⟩,⟨(R u127 Z3164 127),Z6837,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3217,Z6879,(R u1 Z12 1)⟩,⟨(R u15 Z765 15),(R Z4272 u86 86),Z7445,(R u15 Z765 15)⟩,⟨Z1515,Z5239,Z1515,Z1515⟩,⟨Z2357,Z6110,Z2357,Z2357⟩⟩,⟨⟨(R u1 Z200 1),Z3380,Z6991,(R u1 Z200 1)⟩,⟨(R Z995 u52 52),(R Z4597 u102 102),Z7590,(R Z995 u52 52)⟩,⟨(R Z1814 u100 100),(R Z5365 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2535 113),(R Z6358 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3635,Z7128,(R u65 Z452 65)⟩,⟨(R Z1177 u88 88),(R Z4947 u86 86),Z7744,(R Z1177 u88 88)⟩,⟨Z2028,Z5605,Z2028,Z2028⟩,⟨Z2777,Z6614,Z2777,Z2777⟩⟩,⟨⟨(R u79 Z646 79),Z3868,Z7250,(R u79 Z646 79)⟩,⟨Z1366,(R Z5082 u86 86),Z1366,Z1366⟩,⟨Z2172,(R Z5807 u102 102),Z2172,Z2172⟩,⟨(R (R Z2991 u26 26) u60 60),Z6769,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3240 63),Z6902,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4326,(R Z7501 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5278 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2381,Z6170,Z2381,Z2381⟩⟩,⟨⟨Z255,Z3467,Z7018,Z255⟩,⟨Z1032,Z4654,Z7622,Z1032⟩,⟨Z1896,(R Z5394 u86 86),Z1896,Z1896⟩,⟨(R u113 Z2572 113),Z6412,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3684,Z7172,(R u90 Z499 90)⟩,⟨Z1235,Z4991,Z7792,Z1235⟩,⟨(R u72 Z2076 72),(R Z5654 u102 102),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u127 Z2837 127),Z6696,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z694,(R Z4058 u86 86),(R Z7310 u88 88),Z694⟩,⟨(R Z1415 u26 26),Z5137,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2229,Z5859,Z2229,Z2229⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6796 u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3263 127),Z6935,(R u65 Z66 65)⟩,⟨Z917,Z4458,(R Z7522 u88 88),Z917⟩,⟨Z1645,Z5303,Z1645,Z1645⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6234,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3524,Z7071,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1079,Z4718,Z7658,Z1079⟩,⟨Z1930,(R Z5434 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2636 113),Z6486,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3759,Z7195,(R u79 Z545 79)⟩,⟨(R u90 Z1316 90),(R Z5026 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2125,Z5702,Z2125,Z2125⟩,⟨(R Z2885 u52 52),Z6730,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z717,Z4112,Z7343,Z717⟩,⟨(R u124 (R u90 Z1436 90) 124),Z5175,(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z5992,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u124 (R Z3120 u108 108) 124),Z6820,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3300 127),Z6961,(R u65 Z126 65)⟩,⟨Z964,Z4522,(R Z7550 u88 88),Z964⟩,⟨(R u36 Z1723 36),(R Z5326 u86 86),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2511 49),(R Z6295 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3575,Z7101,(R (R u72 Z402 72) u88 88)⟩,⟨Z1095,Z4926,Z7697,Z1095⟩,⟨Z1948,(R Z5474 u102 102),Z1948,Z1948⟩,⟨(R u113 Z2738 113),Z6546,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z599,Z3823,Z7225,Z599⟩,⟨(R u90 Z1332 90),(R Z5057 u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2145,Z5740,Z2145,Z2145⟩,⟨(R u49 Z2932 49),Z6749,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z746 79),Z4188,(R Z7409 u88 88),(R u79 Z746 79)⟩,⟨Z1490,(R Z5202 u86 86),Z1490,Z1490⟩,⟨Z2339,Z6054,Z2339,Z2339⟩,⟨Z3177,Z6841,Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3221,Z6886,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R Z4286 u86 86),Z7459,(R u79 Z787 79)⟩,⟨(R u90 Z1527 90),Z5246,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2361,Z6126,Z2361,Z2361⟩⟩,⟨⟨(R u1 Z213 1),Z3417,Z6995,(R u1 Z213 1)⟩,⟨Z1004,(R Z4608 u102 102),Z7596,Z1004⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5369 u86 86),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2540 113),(R Z6366 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3647,Z7133,(R Z480 u26 26)⟩,⟨Z1183,Z4953,Z7752,Z1183⟩,⟨Z2032,(R Z5622 u102 102),Z2032,Z2032⟩,⟨Z2790,Z6626,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z657 79),Z3877,Z7263,(R u79 Z657 79)⟩,⟨Z1376,(R Z5087 u86 86),Z1376,Z1376⟩,⟨Z2182,Z5819,Z2182,Z2182⟩,⟨Z2997,(R Z6779 u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3250 127),Z6907,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4338,(R Z7505 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5284 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2390,Z6186,Z2390,Z2390⟩⟩,⟨⟨(R Z268 u8 8),Z3493,Z7032,(R Z268 u8 8)⟩,⟨Z1048,Z4664,Z7634,Z1048⟩,⟨Z1913,(R Z5400 u86 86),Z1913,Z1913⟩,⟨(R u113 Z2577 113),Z6426,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3701,Z7177,(R u90 Z504 90)⟩,⟨(R Z1259 u26 26),Z5001,Z7807,(R Z1259 u26 26)⟩,⟨Z2089,Z5662,Z2089,Z2089⟩,⟨(R u127 Z2847 127),Z6713,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z702,Z4078,(R Z7316 u88 88),Z702⟩,⟨(R u90 Z1422 90),Z5145,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2237 u108 108),Z5891,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3056 127),(R Z6800 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3272 63),Z6942,(R u65 Z70 65)⟩,⟨Z927,(R Z4478 u102 102),(R Z7527 u88 88),Z927⟩,⟨(R Z1656 u88 88),Z5309,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2454,Z6250,Z2454,Z2454⟩⟩,⟨⟨(R u79 Z341 79),Z3536,(R Z7084 u88 88),(R u79 Z341 79)⟩,⟨Z1083,(R Z4905 u86 86),Z7669,Z1083⟩,⟨Z1934,Z5443,Z1934,Z1934⟩,⟨(R u124 (R u116 Z2684 116) 124),Z6506,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩⟩,⟨⟨(R u79 Z556 79),Z3763,(R Z7204 u88 88),(R u79 Z556 79)⟩,⟨(R u90 Z1320 90),Z5033,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2133,(R Z5719 u102 102),Z2133,Z2133⟩,⟨(R u116 Z2896 116),Z6735,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z721,Z4142,Z7355,Z721⟩,⟨(R u124 Z1440 124),Z5183,(R u124 Z1440 124),(R u124 Z1440 124)⟩,⟨Z2312,Z6006,Z2312,Z2312⟩,⟨(R u63 Z3128 63),Z6827,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3325,Z6971,(R u65 Z130 65)⟩,⟨Z969,Z4532,(R Z7563 u88 88),Z969⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5344 u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2518 49),Z6310,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z406,Z3595,Z7110,Z406⟩,⟨Z1129,Z4931,Z7706,Z1129⟩,⟨Z1998,Z5490,Z1998,Z1998⟩,⟨(R u113 Z2745 113),Z6562,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z613 u108 108),Z3829,Z7229,(R Z613 u108 108)⟩,⟨(R u90 Z1336 90),Z5066,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u44 Z2149 44),Z5751,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2947 113),Z6753,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z750 79),Z4210,Z7422,(R u79 Z750 79)⟩,⟨Z1495,(R Z5207 u86 86),Z1495,Z1495⟩,⟨Z2344,Z6068,Z2344,Z2344⟩,⟨Z3196,Z6847,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3225,Z6890,(R u65 Z25 65)⟩,⟨(R u79 Z791 79),(R Z4298 u86 86),(R Z7489 u88 88),(R u79 Z791 79)⟩,⟨Z1536,Z5260,Z1536,Z1536⟩,⟨Z2365,Z6138,Z2365,Z2365⟩⟩,⟨⟨(R u65 Z227 65),Z3434,Z7001,(R u65 Z227 65)⟩,⟨(R u116 Z1011 116),(R Z4620 u102 102),Z7604,(R u116 Z1011 116)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5383 u86 86) u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2548 49),(R Z6378 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3665,Z7144,(R Z485 u26 26)⟩,⟨Z1189,Z4962,Z7758,Z1189⟩,⟨Z2038,Z5629,Z2038,Z2038⟩,⟨(R (R Z2803 u86 86) u102 102),Z6648,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z669,Z3881,Z7276,Z669⟩,⟨Z1390,Z5101,Z1390,Z1390⟩,⟨(R Z2186 u108 108),Z5840,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3005 124),Z6783,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3254 127),Z6913,(R u1 Z42 1)⟩,⟨(R Z885 u26 26),Z4350,(R Z7511 u88 88),(R Z885 u26 26)⟩,⟨Z1617,Z5292,Z1617,Z1617⟩,⟨Z2397,Z6198,Z2397,Z2397⟩⟩,⟨⟨(R Z273 u8 8),Z3500,Z7040,(R Z273 u8 8)⟩,⟨Z1069,Z4684,Z7643,Z1069⟩,⟨(R Z1920 u102 102),(R Z5405 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6446,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u15 Z517 15),Z3719,Z7186,(R u15 Z517 15)⟩,⟨(R u90 Z1265 90),Z5008,Z7839,(R u90 Z1265 90)⟩,⟨Z2107,(R Z5679 u102 102),Z2107,Z2107⟩,⟨Z2855,Z6718,Z2855,Z2855⟩⟩,⟨⟨Z707,Z4092,Z7322,Z707⟩,⟨Z1428,(R Z5159 u102 102),Z1428,Z1428⟩,⟨(R u44 Z2243 44),Z5964,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3063 127),Z6807,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3292 127),(R Z6948 u88 88),(R u1 Z91 1)⟩,⟨Z940,Z4492,(R Z7533 u88 88),Z940⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5316 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2495,Z6262,Z2495,Z2495⟩⟩,⟨⟨(R u72 Z383 72),Z3551,(R Z7091 u88 88),(R u72 Z383 72)⟩,⟨Z1087,Z4914,Z7683,Z1087⟩,⟨Z1938,(R Z5455 u102 102),Z1938,Z1938⟩,⟨Z2700,Z6526,Z2700,Z2700⟩⟩,⟨⟨Z567,Z3771,(R Z7209 u88 88),Z567⟩,⟨(R u90 Z1324 90),Z5039,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2137 44),Z5728,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2909 u88 88),Z6739,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z728 15),Z4160,Z7381,(R u15 Z728 15)⟩,⟨Z1464,Z5191,Z1464,Z1464⟩,⟨Z2319,Z6027,Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z6831,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3340,Z6978,(R Z162 u8 8)⟩,⟨Z973,Z4540,Z7569,Z973⟩,⟨(R u36 Z1771 36),(R Z5351 u86 86),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2527 113),Z6326,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3613,Z7116,(R u65 Z434 65)⟩,⟨Z1142,(R Z4937 u86 86),Z7722,Z1142⟩,⟨Z2006,Z5496,Z2006,Z2006⟩,⟨Z2756,Z6572,Z2756,Z2756⟩⟩,⟨⟨(R Z617 u108 108),Z3842,Z7237,(R Z617 u108 108)⟩,⟨(R u90 Z1340 90),Z5070,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2153,(R Z5796 u102 102),Z2153,Z2153⟩,⟨(R u113 Z2956 113),Z6757,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z754 79),Z4242,Z7427,(R u79 Z754 79)⟩,⟨Z1500,Z5214,Z1500,Z1500⟩,⟨Z2349,Z6078,Z2349,Z2349⟩,⟨Z3201,Z6855,Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3211,Z6868,(R u1 Z6 1)⟩,⟨(R u15 Z761 15),(R Z4262 u86 86),Z7437,(R u15 Z761 15)⟩,⟨Z1509,Z5221,Z1509,Z1509⟩,⟨Z2354,Z6098,Z2354,Z2354⟩⟩,⟨⟨(R u72 Z184 72),Z3375,Z6985,(R u72 Z184 72)⟩,⟨Z982,(R Z4592 u102 102),Z7587,Z982⟩,⟨Z1808,(R Z5360 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2532 113),(R Z6350 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3618,Z7122,(R u65 Z447 65)⟩,⟨Z1171,(R Z4944 u86 86),Z7740,Z1171⟩,⟨Z2024,(R Z5599 u102 102),Z2024,Z2024⟩,⟨Z2773,Z6596,Z2773,Z2773⟩⟩,⟨⟨(R u15 Z622 15),Z3854,Z7246,(R u15 Z622 15)⟩,⟨Z1356,(R (R Z5079 u86 86) u102 102),Z1356,Z1356⟩,⟨Z2168,(R Z5802 u102 102),Z2168,Z2168⟩,⟨(R (R Z2988 u26 26) u60 60),(R Z6765 u88 88),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3232 63),Z6899,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4310 u86 86),(R Z7495 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1550 u86 86),Z5265,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2377,Z6162,Z2377,Z2377⟩⟩,⟨⟨(R u65 Z239 65),Z3460,Z7012,(R u65 Z239 65)⟩,⟨Z1025,Z4646,Z7612,Z1025⟩,⟨Z1871,(R Z5390 u86 86),Z1871,Z1871⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6402,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u90 Z495 90),Z3677,Z7161,(R u90 Z495 90)⟩,⟨Z1200,Z4985,Z7774,Z1200⟩,⟨Z2064,Z5647,Z2064,Z2064⟩,⟨(R u63 Z2815 63),Z6670,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z689,Z3915,(R Z7307 u88 88),Z689⟩,⟨Z1400,Z5131,Z1400,Z1400⟩,⟨(R u44 Z2193 44),Z5849,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u90 Z3010 90),(R Z6793 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3259 127),Z6930,(R u65 Z63 65)⟩,⟨(R u90 Z904 90),(R Z4436 u102 102),(R Z7516 u88 88),(R u90 Z904 90)⟩,⟨Z1630,Z5299,Z1630,Z1630⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6220,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3519,Z7056,(R u15 Z317 15)⟩,⟨Z1075,Z4708,Z7650,Z1075⟩,⟨Z1927,(R Z5414 u86 86),Z1927,Z1927⟩,⟨(R u113 Z2633 113),Z6466,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3741,Z7191,(R u79 Z539 79)⟩,⟨Z1280,(R Z5023 u102 102),Z1280,Z1280⟩,⟨Z2113,Z5694,Z2113,Z2113⟩,⟨(R Z2882 u52 52),Z6725,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z714,Z4106,Z7339,Z714⟩,⟨(R u124 (R u90 Z1433 90) 124),Z5172,(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5982,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u124 Z3110 124),Z6817,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 (R u124 Z3297 124) 127),(R Z6955 u88 88),(R u65 Z116 65)⟩,⟨Z951,Z4510,(R Z7544 u88 88),Z951⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5322 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2505 u108 108),Z6286,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u72 Z397 72),Z3560,Z7098,(R u72 Z397 72)⟩,⟨Z1092,(R Z4921 u86 86),Z7693,Z1092⟩,⟨Z1943,Z5461,Z1943,Z1943⟩,⟨(R u113 Z2731 113),Z6540,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u44 Z585 44),Z3814,Z7218,(R u44 Z585 44)⟩,⟨(R u90 Z1329 90),Z5051,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2142,Z5735,Z2142,Z2142⟩,⟨(R u49 Z2927 49),Z6746,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z743 79),Z4178,(R Z7402 u88 88),(R u79 Z743 79)⟩,⟨Z1479,(R (R Z5199 u86 86) u102 102),Z1479,Z1479⟩,⟨Z2330,Z6042,Z2330,Z2330⟩,⟨(R u127 Z3165 127),Z6838,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3218,Z6880,(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R (R Z4278 u86 86) u102 102),Z7446,(R u15 Z768 15)⟩,⟨Z1516,Z5240,Z1516,Z1516⟩,⟨Z2358,(R Z6114 u88 88),Z2358,Z2358⟩⟩,⟨⟨(R u1 Z201 1),Z3412,Z6992,(R u1 Z201 1)⟩,⟨Z998,(R Z4600 u102 102),Z7591,Z998⟩,⟨(R Z1815 u100 100),(R Z5366 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2536 113),(R Z6359 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z455,Z3637,Z7129,Z455⟩,⟨(R Z1179 u88 88),(R Z4948 u86 86),Z7746,(R Z1179 u88 88)⟩,⟨Z2029,Z5607,Z2029,Z2029⟩,⟨Z2778,Z6616,Z2778,Z2778⟩⟩,⟨⟨(R u79 Z647 79),Z3873,Z7255,(R u79 Z647 79)⟩,⟨Z1369,(R Z5083 u86 86),Z1369,Z1369⟩,⟨Z2179,(R Z5810 u102 102),Z2179,Z2179⟩,⟨(R u124 Z2992 124),Z6775,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3247 63),(R Z6903 u88 88),Z35⟩,⟨(R u113 (R u65 Z847 65) 113),Z4328,(R Z7502 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5279 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2384,Z6174,Z2384,Z2384⟩⟩,⟨⟨Z256,Z3488,Z7020,Z256⟩,⟨Z1037,Z4656,Z7629,Z1037⟩,⟨Z1897,(R Z5397 u86 86),Z1897,Z1897⟩,⟨(R u113 Z2573 113),Z6414,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3686,Z7173,(R u90 Z501 90)⟩,⟨Z1247,(R Z4993 u102 102),Z7799,Z1247⟩,⟨(R (R Z2077 u100 100) u102 102),Z5656,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2840 127),Z6698,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z695,(R Z4060 u86 86),(R Z7312 u88 88),Z695⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z5139 u102 102),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2230,Z5863,Z2230,Z2230⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6797 u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z3266 63),Z6936,(R u65 Z67 65)⟩,⟨Z922,Z4466,(R Z7523 u88 88),Z922⟩,⟨(R Z1653 u88 88),Z5304,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6238 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3525,Z7072,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1080,Z4720,Z7660,Z1080⟩,⟨Z1931,Z5436,Z1931,Z1931⟩,⟨(R u124 (R u116 Z2678 116) 124),Z6490,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩⟩,⟨⟨(R u79 Z550 79),Z3760,Z7200,(R u79 Z550 79)⟩,⟨(R u90 Z1317 90),(R Z5028 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2128,Z5704,Z2128,Z2128⟩,⟨(R u116 Z2886 116),Z6731,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z718,Z4120,Z7344,Z718⟩,⟨Z1437,Z5177,Z1437,Z1437⟩,⟨(R u44 (R u36 Z2260 36) 44),Z5994,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3124,Z6821,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3317,Z6962,(R u65 Z127 65)⟩,⟨Z965,Z4524,(R Z7551 u88 88),Z965⟩,⟨Z1737,(R Z5340 u86 86),Z1737,Z1737⟩,⟨(R u49 Z2512 49),Z6298,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z3585,Z7106,(R (R u72 Z403 72) u88 88)⟩,⟨Z1096,(R Z4928 u102 102),Z7699,Z1096⟩,⟨Z1950,(R Z5478 u102 102),Z1950,Z1950⟩,⟨(R u113 Z2739 113),Z6548,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z602,Z3826,Z7226,Z602⟩,⟨(R u90 Z1333 90),Z5058,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2146,Z5743,Z2146,Z2146⟩,⟨(R u113 Z2940 113),(R Z6750 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4190 u86 86),(R Z7410 u88 88),(R u79 Z747 79)⟩,⟨Z1491,(R Z5203 u86 86),Z1491,Z1491⟩,⟨Z2340,Z6058,Z2340,Z2340⟩,⟨Z3186,Z6842,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3222,(R Z6887 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z788 79),(R Z4288 u86 86),Z7470,(R u79 Z788 79)⟩,⟨Z1529,Z5254,Z1529,Z1529⟩,⟨Z2362,Z6130,Z2362,Z2362⟩⟩,⟨⟨(R u65 Z221 65),Z3418,Z6997,(R u65 Z221 65)⟩,⟨(R u116 Z1005 116),(R Z4610 u102 102),Z7597,(R u116 Z1005 116)⟩,⟨(R u36 Z1822 36),(R Z5370 u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2541,(R Z6368 u88 88),Z2541,Z2541⟩⟩,⟨⟨(R Z482 u26 26),Z3649,Z7135,(R Z482 u26 26)⟩,⟨Z1184,Z4955,Z7753,Z1184⟩,⟨Z2033,(R Z5624 u102 102),Z2033,Z2033⟩,⟨(R Z2800 u102 102),Z6630,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z658 79),Z3878,Z7266,(R u79 Z658 79)⟩,⟨Z1381,Z5091,Z1381,Z1381⟩,⟨(R Z2183 u108 108),Z5820,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3002 124),Z6780,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3251 127),Z6908,(R u1 Z39 1)⟩,⟨Z864,Z4342,(R Z7506 u88 88),Z864⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5285,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2393,Z6190,Z2393,Z2393⟩⟩,⟨⟨(R Z270 u8 8),Z3495,Z7036,(R Z270 u8 8)⟩,⟨Z1063,Z4672,Z7635,Z1063⟩,⟨Z1917,(R Z5402 u86 86),Z1917,Z1917⟩,⟨Z2594,Z6434,Z2594,Z2594⟩⟩,⟨⟨(R u90 Z505 90),Z3703,Z7178,(R u90 Z505 90)⟩,⟨(R Z1260 u26 26),(R Z5003 u102 102),Z7813,(R Z1260 u26 26)⟩,⟨Z2090,(R Z5672 u102 102),Z2090,Z2090⟩,⟨(R u127 Z2849 127),Z6714,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z704,Z4080,(R Z7318 u88 88),Z704⟩,⟨(R u90 Z1423 90),Z5147,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2238 u108 108),Z5951,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3057 127),(R Z6802 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3273 63),Z6944,(R u65 Z71 65)⟩,⟨Z934,Z4482,(R Z7529 u88 88),Z934⟩,⟨(R Z1657 u88 88),Z5311,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u44 Z2465 44),Z6254,(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R u79 Z343 79),Z3540,(R Z7085 u88 88),(R u79 Z343 79)⟩,⟨Z1084,Z4909,Z7671,Z1084⟩,⟨Z1935,Z5447,Z1935,Z1935⟩,⟨(R u124 (R u116 Z2688 116) 124),Z6510,(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩⟩,⟨⟨(R u79 Z557 79),Z3764,(R Z7205 u88 88),(R u79 Z557 79)⟩,⟨(R u90 Z1321 90),Z5036,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2134,(R Z5721 u102 102),Z2134,Z2134⟩,⟨(R u116 Z2897 116),Z6736,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z722,Z4146,Z7360,Z722⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨Z2316,Z6016,Z2316,Z2316⟩,⟨(R u63 Z3140 63),Z6828,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨Z139,Z3326,Z6972,Z139⟩,⟨Z970,Z4534,(R Z7566 u88 88),Z970⟩,⟨(R Z1763 u102 102),(R Z5345 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2524 49),Z6316,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3596,Z7111,(R u1 Z414 1)⟩,⟨Z1130,Z4933,Z7708,Z1130⟩,⟨Z2001,Z5491,Z2001,Z2001⟩,⟨Z2750,Z6564,Z2750,Z2750⟩⟩,⟨⟨(R Z614 u108 108),Z3830,Z7230,(R Z614 u108 108)⟩,⟨(R u90 Z1337 90),Z5067,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 Z2150 44),(R Z5789 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2952 113),Z6754,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4218 u102 102),Z7423,(R u79 Z751 79)⟩,⟨Z1496,Z5209,Z1496,Z1496⟩,⟨Z2345,Z6070,Z2345,Z2345⟩,⟨Z3197,Z6848,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3226,Z6891,(R u65 Z26 65)⟩,⟨(R u79 (R u72 Z792 72) 79),(R Z4300 u86 86),(R Z7490 u88 88),(R u79 (R u72 Z792 72) 79)⟩,⟨(R u90 Z1538 90),Z5261,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2366,Z6142,Z2366,Z2366⟩⟩,⟨⟨(R u65 Z232 65),Z3451,Z7003,(R u65 Z232 65)⟩,⟨(R u116 Z1012 116),Z4624,Z7605,(R u116 Z1012 116)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R (R Z5384 u86 86) u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2549 49),(R Z6386 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z486,Z3668,Z7150,Z486⟩,⟨Z1191,Z4963,Z7764,Z1191⟩,⟨(R u36 Z2041 36),Z5634,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6650,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z671,Z3883,Z7288,Z671⟩,⟨Z1392,Z5120,Z1392,Z1392⟩,⟨Z2187,Z5842,Z2187,Z2187⟩,⟨(R u124 (R u90 Z3006 90) 124),Z6785,(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3255 127),Z6915,(R u1 Z43 1)⟩,⟨(R Z886 u26 26),Z4354,(R Z7512 u88 88),(R Z886 u26 26)⟩,⟨Z1618,Z5293,Z1618,Z1618⟩,⟨(R Z2398 u102 102),Z6202,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u72 Z275 72),Z3506,Z7041,(R u72 Z275 72)⟩,⟨(R Z1070 u86 86),Z4692,Z7644,(R Z1070 u86 86)⟩,⟨(R Z1922 u102 102),(R Z5407 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6450,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u15 Z518 15),Z3733,Z7187,(R u15 Z518 15)⟩,⟨(R u90 Z1267 90),Z5009,Z7842,(R u90 Z1267 90)⟩,⟨Z2108,Z5683,Z2108,Z2108⟩,⟨Z2859,Z6719,Z2859,Z2859⟩⟩,⟨⟨Z708,Z4096,Z7331,Z708⟩,⟨(R u124 Z1429 124),(R Z5160 u102 102),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5966,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u124 (R u116 Z3099 116) 124),Z6808,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3293 127),(R Z6949 u88 88),(R u1 Z92 1)⟩,⟨Z941,Z4494,(R Z7537 u88 88),Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5318 u86 86) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2501 u108 108),Z6266,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u72 Z386 72),Z3553,(R Z7093 u88 88),(R u72 Z386 72)⟩,⟨Z1088,Z4915,Z7688,Z1088⟩,⟨Z1939,Z5456,Z1939,Z1939⟩,⟨(R u49 Z2706 49),Z6530,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u44 Z569 44),Z3773,(R Z7211 u88 88),(R u44 Z569 44)⟩,⟨(R u90 Z1325 90),Z5041,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u44 Z2138 44),Z5729,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2912,Z6740,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z731 15),Z4164,Z7382,(R u15 Z731 15)⟩,⟨Z1465,(R Z5193 u86 86),Z1465,Z1465⟩,⟨Z2326,Z6028,Z2326,Z2326⟩,⟨(R u127 Z3154 127),Z6832,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3342,Z6980,(R u72 Z172 72)⟩,⟨Z975,Z4542,Z7577,Z975⟩,⟨(R u36 Z1772 36),(R Z5352 u86 86),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2528 113),Z6334,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3614,Z7118,(R u65 Z437 65)⟩,⟨Z1153,(R Z4939 u86 86),Z7728,Z1153⟩,⟨Z2007,Z5503,Z2007,Z2007⟩,⟨Z2765,Z6574,Z2765,Z2765⟩⟩,⟨⟨Z618,Z3845,Z7238,Z618⟩,⟨Z1341,Z5072,Z1341,Z1341⟩,⟨Z2154,(R Z5797 u102 102),Z2154,Z2154⟩,⟨(R u113 Z2958 113),Z6760,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z755 79),Z4243,Z7432,(R u79 Z755 79)⟩,⟨Z1502,Z5215,Z1502,Z1502⟩,⟨Z2350,Z6086,Z2350,Z2350⟩,⟨Z3202,Z6859,Z3202,Z3202⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39217 ok39217)
