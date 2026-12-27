import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s37818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260685) (lf 9002956938666584981512) (lf 57349)) (node (lf 1319057) (lf 1597524) (lf 8560172056890246201400) (lf 1319057)) (node (lf 1035941177349128326) (lf 123159127523406) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803301) (lf 1062972119015325738) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1138699) (lf 3227975) (lf 1044916484390125588) (lf 1138699)) (node (lf 15906201741) (lf 9664364560) (lf 7748569370736682729546) (lf 15906201741)) (node (lf 132505178595473) (lf 860278797419986952) (lf 132505178595473) (lf 132505178595473)) (node (lf 111225898279995991999184976) (lf 882808887433527356) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1204243) (lf 3260781) (lf 1098981670956531748) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 8043744272225569259548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 1004418175020449804) (lf 138003542139091) (lf 138003542139091)) (node (lf 9150697582724241866934) (lf 1044950575089516626) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111123) (lf 1134996726765027356) (lf 7305793452179133595690) (lf 14698111123)) (node (lf 12953559197) (lf 117660227125306) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 107758515421220) (lf 942181) (lf 942181)) (node (lf 139104127525053) (lf 6789149491433807593480) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335431) (lf 3490079) (lf 1098955282677268492) (lf 1335431)) (node (lf 30239724199943) (lf 1008919577168183374) (lf 9003002001051137835064) (lf 30239724199943)) (node (lf 58829979639883) (lf 131956025983066) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 114362027737136) (lf 15906726091) (lf 15906726091))) (node (node (lf 1206980094371930122) (lf 3490127) (lf 9002893894868871446548) (lf 1206980094371930122)) (node (lf 1071961176664260774) (lf 7084333436405832597532) (lf 9003056064037875679324) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 891787499385962504) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837136) (lf 990899676537126980) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182981046450943836164) (lf 3375481) (lf 945870276460675108) (lf 10182981046450943836164)) (node (lf 8120705081) (lf 864786790799114286) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057755) (lf 747678908379611156) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283625) (lf 1062977068226936936) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506572230805) (lf 107214598111286) (lf 1062950674377408560) (lf 121506572230805)) (node (lf 35738222010417) (lf 1080969471201968192) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 127550328922148) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 891787497708060680) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 8560199054298754662412) (lf 2483200005)) (node (lf 3288653833) (lf 1080987066810892384) (lf 7674737355146901635140) (lf 3288653833)) (node (lf 100949364644900102929432590) (lf 1080983764853276756) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484331) (lf 1004403883919212594) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745239183) (lf 3424599) (lf 9003056024455457079316) (lf 11745239183)) (node (lf 63225610002451) (lf 8855274910680699322396) (lf 63225610002451) (lf 63225610002451)) (node (lf 46734814781461) (lf 1098953083654234120) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 1004418178912763974) (lf 16846315699) (lf 16846315699))) (node (node (lf 1761431) (lf 3383707) (lf 7453250308979743342630) (lf 1761431)) (node (lf 103916399648923) (lf 1135002771931168814) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218653) (lf 1004411578487455764) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599019) (lf 8117197971152999383048) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615890572) (lf 1008908582051905594) (lf 1044942872669356080) (lf 8117414157133615890572)) (node (lf 680003) (lf 8043744292016778559552) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1004410480183771174) (lf 6778560549) (lf 6778560549)) (node (lf 8658067577) (lf 8707691939896383438856) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 990873288056274964) (lf 9597689991)) (node (lf 10920940896786848202760) (lf 783705505637187600) (lf 8707908145663846449220) (lf 10920940896786848202760)) (node (lf 62127843434569) (lf 105015709261880) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 1062954527366152242) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429036952849072140) (lf 3440993) (lf 111055640854564) (lf 82209907429036952849072140)) (node (lf 16443220147) (lf 1080949679992668188) (lf 16443220147) (lf 16443220147)) (node (lf 14430036119) (lf 860285394758287372) (lf 14430036119) (lf 14430036119)) (node (lf 16980549861) (lf 1044957722653294666) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220745) (lf 1008913528579162128) (lf 8560118003799113007142) (lf 1220745)) (node (lf 68723570860061) (lf 123157516910646) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 1099000914557960212) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 9002677715489687502856) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237135) (lf 1335368) (lf 1098993765584617520) (lf 1237135)) (node (lf 125357547602052) (lf 113255335444552) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257831) (lf 1098969576328912934) (lf 15638257831) (lf 15638257831)) (node (lf 17249018049) (lf 7674737322161552801800) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 548869) (lf 3490065) (lf 9003056017858387312648) (lf 548869)) (node (lf 15100813457) (lf 14630469667) (lf 7748524324844804292664) (lf 15100813457)) (node (lf 57729259987013) (lf 14362001492) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093924) (lf 122607894986800) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9597722763) (lf 3375433) (lf 7231952420594004721684) (lf 9597722763)) (node (lf 15839084684) (lf 131951059927056) (lf 9003002010946742485066) (lf 15839084684)) (node (lf 131955422773392) (lf 105012487651336) (lf 131955422773392) (lf 131955422773392)) (node (lf 111225898279995991730552880) (lf 1004423675799896124) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10134659219) (lf 3375473) (lf 990899676335603748) (lf 10134659219)) (node (lf 135802102669479) (lf 9150666010240467468316) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139035) (lf 1044940126306500620) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528306077753) (lf 1062972121699680338) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8043618171440365453450) (lf 107214061240366) (lf 882803388063301680) (lf 8043618171440365453450)) (node (lf 2072765) (lf 138550948364346) (lf 2072765) (lf 2072765)) (node (lf 942187) (lf 122608834625572) (lf 942187) (lf 942187)) (node (lf 9445872513899808129212) (lf 7674593206973476683784) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597579) (lf 3227941) (lf 891789696731316236) (lf 1597579)) (node (lf 127005338427527) (lf 1135020368882270286) (lf 7748515319844572790844) (lf 127005338427527)) (node (lf 12175328519691862294538) (lf 138553498501216) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250187) (lf 122609640030256) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731940491) (lf 3260753) (lf 8560181044298291658772) (lf 9731940491)) (node (lf 4362477615) (lf 8264925057125391384604) (lf 4362477615) (lf 4362477615)) (node (lf 120410953375891) (lf 936823495659749384) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 1044957722250641476) (lf 7852679251) (lf 7852679251))) (node (node (lf 1243039678521843716) (lf 3473785) (lf 990907372917112868) (lf 1243039678521843716)) (node (lf 136902151184567) (lf 8265006131814288850990) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605853) (lf 81370236190740) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641238713) (lf 1099005860212703327) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88521223348365) (lf 107214598209590) (lf 909830483788398640) (lf 88521223348365)) (node (lf 96718788228421268288241712) (lf 12885590080) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1597603) (lf 129757338239012) (lf 1597603) (lf 1597603)) (node (lf 2105535) (lf 990866690986606600) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 8560280119092047478796) (lf 10000343173)) (node (lf 7046750217) (lf 1135030264486920288) (lf 8707755023276515573828) (lf 7046750217)) (node (lf 131405666967751) (lf 1135043453861691476) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 1004411580500721714) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745222791) (lf 3440987) (lf 882796790993436708) (lf 11745222791)) (node (lf 11289920815357025861650) (lf 7600923335263932383260) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045589) (lf 860268902083624972) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 1044957722384859206) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642887) (lf 3539327) (lf 882796790993518630) (lf 14429642887)) (node (lf 102816351084699) (lf 9150422830154240180278) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 1004417076045676564) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846315707) (lf 666607514862911496) (lf 16846315707) (lf 16846315707))) (node (node (lf 778267) (lf 1135014320964337722) (lf 945864778902454320) (lf 778267)) (node (lf 1728707) (lf 9298167925027583557696) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 936839988334166054) (lf 16443613413) (lf 16443613413)) (node (lf 8658034801) (lf 7674692286165279014920) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 747678905225494548) (lf 11208351879)) (node (lf 10994736881380318601250) (lf 102264245534736) (lf 8117477228414757322822) (lf 10994736881380318601250)) (node (lf 62127843434513) (lf 122610311200831) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 882806688410271800) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059469) (lf 3539297) (lf 127550328537124) (lf 114908697059469)) (node (lf 16443187349) (lf 10469670940) (lf 16443187349) (lf 16443187349)) (node (lf 16711950551) (lf 846753702135431180) (lf 16711950551) (lf 16711950551)) (node (lf 8121147447) (lf 945870277333106768) (lf 8121147447) (lf 8121147447))) (node (node (lf 1515681) (lf 837759151358033948) (lf 7748515307749944885286) (lf 1515681)) (node (lf 12953559227) (lf 8265105215404137693238) (lf 12953559227) (lf 12953559227)) (node (lf 106390194929471084095471648) (lf 93464864047140) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139105067245789) (lf 828737101985251336) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826959) (lf 13086916680) (lf 1062977062656868400) (lf 1826959)) (node (lf 47833655336967) (lf 123151745450056) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577781927) (lf 882798991828877354) (lf 16577781927) (lf 16577781927)) (node (lf 9482761497348356702400) (lf 8707754990291166740488) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 6789068428839538032652) (lf 77978150488493595035746308)) (node (lf 352291) (lf 15033983072) (lf 8560199078488010473528) (lf 352291)) (node (lf 57729259986953) (lf 16643981396) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 107764957872176) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 3539273) (lf 9002839851673342902292) (lf 11476787339)) (node (lf 1433647) (lf 1008885487811330064) (lf 9002956978249003581520) (lf 1433647)) (node (lf 1728595) (lf 860288693024784392) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 891820484734795844) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 3506545) (lf 936857579513495588) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 819750794525327406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 1062926485121916940) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872528070710259417144) (lf 1044956066809110620) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 33537319477269) (lf 963877534318641198) (lf 846777889042399280) (lf 33537319477269)) (node (lf 516155) (lf 8265123232001670463546) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 114355585286180) (lf 1990885) (lf 1990885)) (node (lf 1056879) (lf 9002758780282980319240) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1089541) (lf 3424553) (lf 6936804511016068513804) (lf 1089541)) (node (lf 1035923583015338118) (lf 981902379597906006) (lf 7674737350748855124028) (lf 1035923583015338118)) (node (lf 1053962173398212802) (lf 963883575726997582) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788193594314408036) (lf 127556167467056) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 3195219) (lf 8560226080294565445652) (lf 10537246853)) (node (lf 62126769446959) (lf 819740898920677404) (lf 62126769446959) (lf 62126769446959)) (node (lf 981902380672499858) (lf 990896930509520904) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7718199347) (lf 1098986069003329604) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312389) (lf 3219847) (lf 1044956066809085988) (lf 10537312389)) (node (lf 2039993) (lf 1008901980485648430) (lf 2039993) (lf 2039993)) (node (lf 68725718556701) (lf 1004400583371014164) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018041) (lf 5460866824533992112136) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572181645) (lf 1080971125167358006) (lf 1044938474622779440) (lf 121506572181645)) (node (lf 869299194305118368) (lf 131954281152576) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852597349) (lf 860280998456541222) (lf 7852597349) (lf 7852597349)) (node (lf 2056383) (lf 6789203534629336137736) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 747678904554389524) (lf 13221666949)) (node (lf 3825508361) (lf 7084252365015470014480) (lf 9002920942854914785348) (lf 3825508361)) (node (lf 113813078204559) (lf 9298167937122211463254) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211047) (lf 945860937054306354) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 3178845) (lf 1044926379994693668) (lf 1187857)) (node (lf 12550824083) (lf 8855301932278463594524) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 76972189581324) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798484) (lf 1098987168514957382) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1237141) (lf 864780748316999696) (lf 990883183661023270) (lf 1237141)) (node (lf 7010609527555859234970) (lf 8265006136212335362102) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 1004423673115541524) (lf 794719) (lf 794719)) (node (lf 9298289549712696230074) (lf 7231790284410349322248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319063) (lf 12885450816) (lf 1044946171204288560) (lf 1319063)) (node (lf 11953868501719538221060) (lf 13825065032) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 990896932522786854) (lf 1892455) (lf 1892455)) (node (lf 8657969217) (lf 7453367386077380771848) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 9002758786880050085908) (lf 13356032135)) (node (lf 11745452171) (lf 864770298930003984) (lf 9002947965552190685254) (lf 11745452171)) (node (lf 62128917192721) (lf 134153237332063) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 936849883938816056) (lf 1974385) (lf 1974385))) (node (node (lf 114909770817677) (lf 3260771) (lf 891813885987192868) (lf 114909770817677)) (node (lf 1098981675520901268) (lf 131951865233436) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 16644833494) (lf 891789698409218060) (lf 16644833494) (lf 16644833494)) (node (lf 16712130791) (lf 1044949469739343952) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959660571) (lf 10940022812) (lf 7748542329347709157414) (lf 3959660571)) (node (lf 12685107357) (lf 864793388674187322) (lf 12685107357) (lf 12685107357)) (node (lf 15101304993) (lf 14965669924) (lf 15101304993) (lf 15101304993)) (node (lf 141304224719085) (lf 909801896485879816) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509830173) (lf 123158389325896) (lf 8560172053591711318066) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 1008923970718318664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 945860936517435434) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260675) (lf 9002920909869565952008) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 882782497342259212) (lf 1335429)) (node (lf 1466531) (lf 16912769148) (lf 8117513249515194957880) (lf 1466531)) (node (lf 57729796874249) (lf 131955757547606) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960523) (lf 108858027065392) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624500363) (lf 3260747) (lf 7674728321559367811092) (lf 13624500363)) (node (lf 96218744414351) (lf 8855401004873196158992) (lf 8560280157574954451026) (lf 96218744414351)) (node (lf 63228026216531) (lf 882810539452432392) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303419314385) (lf 936856481008582724) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161436819) (lf 3277173) (lf 945866977925742628) (lf 14161436819)) (node (lf 1515577) (lf 837765193034842158) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 105013292859412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554745) (lf 1062972122370768988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51131384569869) (lf 1135014320159031342) (lf 936849882931986480) (lf 51131384569869)) (node (lf 1564859) (lf 12885491776) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 120959097602084) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 801715503818473480) (lf 974959) (lf 974959)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 7305793435686459179020) (lf 4630585349)) (node (lf 3825524773) (lf 1135024766928781398) (lf 9002956967253887303740) (lf 3825524773)) (node (lf 8634058124478159274122) (lf 981902372551442516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441399517284) (lf 129757338239024) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5301739535) (lf 3342675) (lf 9002956945263654748180) (lf 5301739535)) (node (lf 7583703057) (lf 837755297430192156) (lf 7583703057) (lf 7583703057)) (node (lf 51132995625029) (lf 1044909887320743944) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 936857580520210502) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 3441021) (lf 1099005860212703268) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 123156980039726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12839492374438441861148) (lf 846758100181942292) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389615707) (lf 6936606350433440595976) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117288054694580748428) (lf 107214866546746) (lf 909834881834975280) (lf 8117288054694580748428)) (node (lf 1153027620231119008) (lf 1008911876090396736) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693637) (lf 1004403883113906214) (lf 7315693637) (lf 7315693637)) (node (lf 1958111) (lf 7674674271766769500168) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 891794094777729044) (lf 4764803079)) (node (lf 7046897713) (lf 8855139796094808195088) (lf 8560235113882099269700) (lf 7046897713)) (node (lf 8781650092566125265038) (lf 122605479125012) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927727) (lf 1004423675128807474) (lf 7449927727) (lf 7449927727))) (node (node (lf 44533509398537) (lf 3342685) (lf 101158828245028) (lf 44533509398537)) (node (lf 12685090995) (lf 927827290380369948) (lf 12685090995) (lf 12685090995)) (node (lf 14430134471) (lf 860280996711710732) (lf 14430134471) (lf 14430134471)) (node (lf 16980549875) (lf 1004418179181199434) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805747849) (lf 927831143100301328) (lf 7231952430489609371686) (lf 10805747849)) (node (lf 9224227823600260169882) (lf 1008906378532159542) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 1062954525352886292) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 7748299118475156291592) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269911) (lf 1080969474624847936) (lf 1062963868517138480) (lf 1269911)) (node (lf 15302435010) (lf 15033172040) (lf 15302435010) (lf 15302435010)) (node (lf 6912794663) (lf 1062954526560845862) (lf 6912794663) (lf 6912794663)) (node (lf 17249050849) (lf 8560172030501967134728) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740205138888510980100) (lf 3293509) (lf 909808493555744788) (lf 9740205138888510980100)) (node (lf 129205167055019) (lf 9664266256) (lf 8560280150977884684358) (lf 129205167055019)) (node (lf 12396716473473078771728) (lf 1004384089891045384) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695761) (lf 1044936275599810616) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936828446616682632) (lf 3211625) (lf 1044936275599491108) (lf 936828446616682632)) (node (lf 1499191) (lf 8855364982673246896156) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 1004413776973873164) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880247) (lf 1098992666072973375) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361547) (lf 981874339434151964) (lf 8560280133385698639910) (lf 10537361547)) (node (lf 139100906021021) (lf 12482838586) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821409) (lf 101161445556260) (lf 17248821409) (lf 17248821409)) (node (lf 141304224522429) (lf 1044909887320260616) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319069) (lf 13825761358) (lf 7305793459875714990136) (lf 1319069)) (node (lf 118211393151111) (lf 1135030259721961544) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584161865) (lf 1044940128319766570) (lf 7584161865) (lf 7584161865)) (node (lf 3211529) (lf 9002947931467330224136) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 8560280116893024223240) (lf 90117)) (node (lf 1581217) (lf 14362001443) (lf 8707746009480191049784) (lf 1581217)) (node (lf 1035945575395639430) (lf 131955220676686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465828) (lf 1099000916034355242) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2885787659) (lf 3260743) (lf 1062930883168043028) (lf 2885787659)) (node (lf 15906349197) (lf 117657408552976) (lf 9002947967751213940810) (lf 15906349197)) (node (lf 132506252353681) (lf 747672311309844488) (lf 132506252353681) (lf 132506252353681)) (node (lf 111225898279995991999184944) (lf 1004410481660166204) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3422724115) (lf 3309933) (lf 891820483057057828) (lf 3422724115)) (node (lf 101717107957927) (lf 8265105201110486532124) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 990896930777956364) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 1044950569250971730) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 1135014318951071772) (lf 7453367404769078444074) (lf 12550627467)) (node (lf 16980123837) (lf 123157785346106) (lf 16980123837) (lf 16980123837)) (node (lf 827459) (lf 122608700391460) (lf 827459) (lf 827459)) (node (lf 9445872513900345131228) (lf 6936723444023752441864) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597575) (lf 3522847) (lf 828739301008605196) (lf 1597575)) (node (lf 56628540203047) (lf 1008919579315667022) (lf 8707908139066776682552) (lf 56628540203047)) (node (lf 12175328519692063694914) (lf 138553095848026) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906726059) (lf 114355585286192) (lf 15906726059) (lf 15906726059))) (node (node (lf 1206980094170578948) (lf 3178833) (lf 7674737328758622568468) (lf 1206980094170578948)) (node (lf 1071961176664260750) (lf 783712101901647900) (lf 9003074085033454960744) (lf 1071961176664260750)) (node (lf 102158438020455122562727954) (lf 1004411577682149384) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731804368) (lf 1004423676336767044) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1243039678521843730) (lf 3408249) (lf 990906273405468708) (lf 1243039678521843730)) (node (lf 1515703) (lf 105564793733166) (lf 1515703) (lf 1515703)) (node (lf 53332555816989) (lf 1004393986301149204) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018101) (lf 1062977062656868447) (lf 17249018101) (lf 17249018101))) (node (node (lf 103914386186381) (lf 12215148598) (lf 1098979471933243440) (lf 103914386186381)) (node (lf 35737953509409) (lf 1116998268757803072) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925283) (lf 127558314950692) (lf 1925283) (lf 1925283)) (node (lf 2105591) (lf 909801896485978120) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630683653) (lf 3440943) (lf 7748569336651822268428) (lf 4630683653)) (node (lf 7046832167) (lf 1080987068958376032) (lf 7748524331441874059332) (lf 7046832167)) (node (lf 114912858300615) (lf 1135026961187029076) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091621) (lf 1004406082942500914) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892722831) (lf 3490135) (lf 91262686642212) (lf 13892722831)) (node (lf 63225878437907) (lf 9150422815860589019164) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135158293) (lf 1098983321566609416) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 990900776048754758) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 3408255) (lf 801731996492890150) (lf 12282159251)) (node (lf 138001394393267) (lf 8855401021365870575662) (lf 138001394393267) (lf 138001394393267)) (node (lf 138553499295962) (lf 909808494965243924) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980599003) (lf 8559919828922833928200) (lf 16980599003) (lf 16980599003))) (node (node (lf 270359) (lf 1008913531397734458) (lf 1062957271447273520) (lf 270359)) (node (lf 1614019) (lf 8855401031261475225664) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 891817740720455718) (lf 15906709733) (lf 15906709733)) (node (lf 8658067569) (lf 9002839845076273135624) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 1044916484390027284) (lf 10134560903)) (node (lf 10920940896786848186376) (lf 7895990169053459496976) (lf 9003056050843736145988) (lf 10920940896786848186376)) (node (lf 44535523123217) (lf 105015977697340) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194287) (lf 1062972119552196658) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907429036952849072136) (lf 3473761) (lf 114354578391076) (lf 82209907429036952849072136)) (node (lf 16443138197) (lf 1116978477548503068) (lf 16443138197) (lf 16443138197)) (node (lf 135804116164807) (lf 801717705861644300) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863588) (lf 1062960569982378058) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1515669) (lf 1080953530431176720) (lf 8560136018197622521894) (lf 1515669)) (node (lf 68723839311901) (lf 136351656640566) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695248) (lf 105014500835364) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 114852675792889672121417788) (lf 747672307484622856) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564823) (lf 1597512) (lf 1044956066809086000) (lf 1564823)) (node (lf 1630279) (lf 963883575726948424) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1099000915765919782) (lf 16040911047) (lf 16040911047)) (node (lf 17248952545) (lf 7748524298456525225992) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 90119) (lf 3522833) (lf 9003074032256896827400) (lf 90119)) (node (lf 15101075617) (lf 14631067738) (lf 8560181064089500958776) (lf 15101075617)) (node (lf 40136939708425) (lf 14630469716) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549880550) (lf 105015977410608) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10403029131) (lf 3424585) (lf 7748461254658811691028) (lf 10403029131)) (node (lf 129754989936780) (lf 136349106503696) (lf 8707908148962381332554) (lf 129754989936780)) (node (lf 1080987069898670224) (lf 74773166424072) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279994892218925104) (lf 1062952873400983612) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10403094675) (lf 3441009) (lf 1044942872669356068) (lf 10403094675)) (node (lf 100617327796375) (lf 9298239962830412316700) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 1044912086343999500) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515496) (lf 1098993770618060882) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1286173) (lf 11678277678) (lf 936846584397054000) (lf 1286173)) (node (lf 16980091037) (lf 1135009369000935482) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 111063492804644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 8117315064743311228936) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3260709) (lf 945832893065068556) (lf 1335443)) (node (lf 127005875298439) (lf 117660831105108) (lf 8117450201319434911804) (lf 127005875298439)) (node (lf 99740291233317385788735498) (lf 136355548954736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 120959097602096) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246859) (lf 3293521) (lf 9002902902068126203924) (lf 10537246859)) (node (lf 3288719377) (lf 8855220867485170778140) (lf 3288719377) (lf 3288719377)) (node (lf 133605092909203) (lf 1004417075240370184) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679219) (lf 1062957271447494724) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312403) (lf 3506553) (lf 1044950569250865188) (lf 10537312403)) (node (lf 16711622839) (lf 8855301942174068244526) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057749) (lf 122605479002132) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114361) (lf 1099005867393450088) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914654638221) (lf 981884785264377910) (lf 936852081955274800) (lf 103914654638221)) (node (lf 96718788228421268288241696) (lf 117660629778496) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8929278100447367282850) (lf 134153237332004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056439) (lf 1044909887320358920) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221568645) (lf 3309875) (lf 9003001976861882023948) (lf 13221568645)) (node (lf 3825606693) (lf 1117024659922944112) (lf 9002902928456405270596) (lf 3825606693)) (node (lf 114912858267791) (lf 9150566962934502342742) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063399416036) (lf 1004413779524010034) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892706439) (lf 3473755) (lf 909818389160312868) (lf 13892706439)) (node (lf 12550856883) (lf 864776895999770652) (lf 12550856883) (lf 12550856883)) (node (lf 64327135043605) (lf 666609717040283660) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389332) (lf 1062958376529264710) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429905047) (lf 102265520676922) (lf 891803990382477350) (lf 14429905047)) (node (lf 138001260109995) (lf 864791188845625398) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297944732) (lf 945837291984273428) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846250203) (lf 6567707497755597504520) (lf 16846250203) (lf 16846250203))) (node (node (lf 188431) (lf 105564055601216) (lf 990900775847247920) (lf 188431)) (node (lf 1613893) (lf 9150666030031676768320) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1004417077253636134) (lf 15906676933) (lf 15906676933)) (node (lf 8658034785) (lf 8117414143935113560072) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 6936723450620822208532) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 8855274904083629555728) (lf 9002920943954426413126) (lf 10994736874783047434250)) (node (lf 62128917192777) (lf 120959097626716) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 1004410481391730744) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697059465) (lf 3162467) (lf 129749620228132) (lf 114908697059465)) (node (lf 16443220117) (lf 117658213859356) (lf 16443220117) (lf 16443220117)) (node (lf 1843415) (lf 882810539720867852) (lf 1843415) (lf 1843415)) (node (lf 7986798647) (lf 1004418179583852624) (lf 7986798647) (lf 7986798647))) (node (node (lf 1515657) (lf 864780749122306076) (lf 8560172046994641551398) (lf 1515657)) (node (lf 12953559227) (lf 9150666024534118629430) (lf 12953559227) (lf 12953559227)) (node (lf 12987084341976450596896) (lf 122606955348004) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139105067245757) (lf 846751500763168776) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8191210140627507527822) (lf 117660831105096) (lf 1099005860212703280) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 131948912214088) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 891817740988891178) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 9002902895471056437256) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 7231790286609372577804) (lf 1106053)) (node (lf 417827) (lf 16107462768) (lf 8117504242315940200504) (lf 417827)) (node (lf 57729796874309) (lf 16912449620) (lf 57729796874309) (lf 57729796874309)) (node (lf 8255283307) (lf 107758515421232) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624270987) (lf 3162443) (lf 8560136008302017871892) (lf 13624270987)) (node (lf 26941189349415) (lf 1080943082922999824) (lf 8560280156475442823248) (lf 26941189349415)) (node (lf 50033618231379) (lf 828737104602660872) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419347177) (lf 1004411581708681284) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161207443) (lf 3539313) (lf 990900775847247908) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 100067235512366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 1062972117002059788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710125199416) (lf 1044957723861254236) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 33537050976269) (lf 1008913530592428078) (lf 882806686598234160) (lf 33537050976269)) (node (lf 516151) (lf 9298167921729048674362) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 115461539381284) (lf 1876163) (lf 1876163)) (node (lf 1056863) (lf 7231889363602151653384) (lf 1056863) (lf 1056863)))) (node (node (node (lf 872488965) (lf 3506473) (lf 7231952416195958210572) (lf 872488965)) (node (lf 1035927981061849222) (lf 1008923975214694486) (lf 8560181066288524214332) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 981897974504915022) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314408036) (lf 127550328922160) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 702640716170477700) (lf 3227987) (lf 9002947938064399990804) (lf 702640716170477700)) (node (lf 62125695688721) (lf 100066027552796) (lf 62125695688721) (lf 62125695688721)) (node (lf 1089988771729391762) (lf 990866691188293640) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 1099000917779185732) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286293) (lf 3375485) (lf 1062970465587003428) (lf 1286293)) (node (lf 16711688377) (lf 1080959575597318190) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861204) (lf 860288693830090772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712016057) (lf 630578717038575624) (lf 16712016057) (lf 16712016057))) (node (node (lf 121508719730837) (lf 1135014320695902262) (lf 1062952873400696880) (lf 121508719730837)) (node (lf 1153027620231151800) (lf 136352327729216) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 105014500917286) (lf 7047258181) (lf 7047258181)) (node (lf 2023663) (lf 7231952413996934955016) (lf 2023663) (lf 2023663)))) (node (node (node (lf 882786900221427845) (lf 3522871) (lf 81367081975828) (lf 882786900221427845)) (node (lf 7046897701) (lf 85771570872336) (lf 8560226106682844512324) (lf 7046897701)) (node (lf 8781650092566125297862) (lf 8855446081551400173658) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 1004418177570586674) (lf 7584211023) (lf 7584211023))) (node (node (lf 26939175837705) (lf 3244381) (lf 1062940778772611108) (lf 26939175837705)) (node (lf 16308986035) (lf 9150449837458353291292) (lf 16308986035) (lf 16308986035)) (node (lf 12618104422856248672326) (lf 122604942032908) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13724936103172250566740) (lf 1099000917913403462) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12416376969) (lf 107212047974416) (lf 1044926379994775590) (lf 12416376969)) (node (lf 9224227824150620029098) (lf 9298023804341949300790) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 1044940126843371540) (lf 778331) (lf 778331)) (node (lf 2072701) (lf 7305577260705321746440) (lf 2072701) (lf 2072701))) (node (node (lf 1319055) (lf 13087801408) (lf 945870276460675120) (lf 1319055)) (node (lf 11953940559313576148996) (lf 688200) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 990883183862710310) (lf 7986815079) (lf 7986815079)) (node (lf 8657838145) (lf 7674728314962298044424) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 828743699055116308) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 7896071233846752313360) (lf 8117513257211776352326) (lf 15772016811)) (node (lf 12396716473473078771784) (lf 630578720997998600) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856946281) (lf 1004417078461595704) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114909770817673) (lf 3309923) (lf 936849882931986468) (lf 114909770817673)) (node (lf 134152768077972) (lf 136349911810076) (lf 134152768077972) (lf 134152768077972)) (node (lf 1794139) (lf 1004411577950584844) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 1044957723055947856) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107144219) (lf 13087506460) (lf 8707773021182350671910) (lf 6107144219)) (node (lf 16980091067) (lf 8265006138411358617658) (lf 16980091067) (lf 16980091067)) (node (lf 141302345474257) (lf 105015306240036) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224719069) (lf 936823494652755976) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4362346513) (lf 131952334995528) (lf 7231970454783723536440) (lf 4362346513)) (node (lf 98531217821732469624815622) (lf 1008926169741606984) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 1004418177033715754) (lf 66527500755017) (lf 66527500755017)) (node (lf 3285391) (lf 7748569334452799012872) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 945832893064970252) (lf 1597573)) (node (lf 1315106069256880132) (lf 16913031292) (lf 8560235107285029503032) (lf 1315106069256880132)) (node (lf 12101532530700077023240) (lf 136353804124246) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7181262891) (lf 122608834625584) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3293515) (lf 7748515297854340235284) (lf 1155085)) (node (lf 131403384971431) (lf 8265123208911926280208) (lf 9003002015344788996178) (lf 131403384971431)) (node (lf 50033618214931) (lf 882780300131205128) (lf 50033618214931) (lf 50033618214931)) (node (lf 9445818464107210014928) (lf 1004417079266902084) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7748434236364146507923) (lf 3309941) (lf 990902974870536228) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 837765193840148526) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956382669815962) (lf 81370236092436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130793) (lf 1098999263142838335) (lf 16712130793) (lf 16712130793))) (node (node (lf 85837127663781805736280084) (lf 837769597188259894) (lf 945857082320945200) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 105558754000960) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 120952655151140) (lf 1892547) (lf 1892547)) (node (lf 974943) (lf 828737101985349640) (lf 974943) (lf 974943)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 8117450174931155845132) (lf 1409392645)) (node (lf 2617548809) (lf 1008926176385433690) (lf 8560280145480326545468) (lf 2617548809)) (node (lf 1695823) (lf 1008923970718318676) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868452) (lf 134153237332016) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5301985295) (lf 3424597) (lf 8560280123490093989908) (lf 5301985295)) (node (lf 62126769446929) (lf 102265050841116) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045651) (lf 1044957718224109576) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 1004417079401119814) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237139) (lf 3506557) (lf 1099008059235991588) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 131953073193006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 882786897200971796) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 7231754255613330292744) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939732) (lf 12483584058) (lf 936856480001851440) (lf 8117414157133615939732)) (node (lf 565315) (lf 1080969471202066496) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 860290894061338662) (lf 7315693605) (lf 7315693605)) (node (lf 1958079) (lf 7748461248061741924360) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 909808493555646484) (lf 4764852231)) (node (lf 7046832137) (lf 7084333429808762830864) (lf 9002956971651933814852) (lf 7046832137)) (node (lf 8781650092016033906830) (lf 105013293342740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 1044940128856637490) (lf 7449731119) (lf 7449731119))) (node (node (lf 82208726765350394861289480) (lf 3318163) (lf 103358119936036) (lf 82208726765350394861289480)) (node (lf 12416606357) (lf 85767544700956) (lf 12416606357) (lf 12416606357)) (node (lf 16577650899) (lf 765688908842614796) (lf 16577650899) (lf 16577650899)) (node (lf 139104933028069) (lf 990902975072010314) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416458901) (lf 107212048072720) (lf 7305739406784581795878) (lf 12416458901)) (node (lf 1548349) (lf 1116992771199664182) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 1062930883168428052) (lf 1827035) (lf 1827035)) (node (lf 68727329235005) (lf 8117233999950018412552) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269903) (lf 1080971125838446656) (lf 1098992666072973360) (lf 1269903)) (node (lf 13222035588) (lf 16107044936) (lf 13222035588) (lf 13222035588)) (node (lf 16040927463) (lf 1062940778773078054) (lf 16040927463) (lf 16040927463)) (node (lf 17249050817) (lf 8707745983091911983112) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9731907719) (lf 3342661) (lf 936830091722620948) (lf 9731907719)) (node (lf 8633913991695749628042) (lf 79170474934288) (lf 9003002008747719229510) (lf 8633913991695749628042)) (node (lf 12396716473473078722576) (lf 105012487553032) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722695729) (lf 1062950674377728056) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 936836693155233932) (lf 3178861) (lf 1062950674377408548) (lf 936836693155233932)) (node (lf 31339772796967) (lf 981870486714220572) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 936825694683004940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 1099000918584492112) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550643867) (lf 981891931620196380) (lf 8707908129171172032550) (lf 12550643867)) (node (lf 1581245) (lf 1008908577555415098) (lf 1581245) (lf 1581245)) (node (lf 9445746397716005126304) (lf 122607894986788) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 139104664527069) (lf 1062924286098178056) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805813393) (lf 13826023502) (lf 7674728341350577111096) (lf 10805813393)) (node (lf 127007486173319) (lf 13825114190) (lf 127007486173319) (lf 127007486173319)) (node (lf 8121032777) (lf 1044928579018416170) (lf 8121032777) (lf 8121032777)) (node (lf 3326217) (lf 8117513223126915891208) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 9003001974662858768392) (lf 155653)) (node (lf 1843361) (lf 14362632278) (lf 9002893914660080746552) (lf 1843361)) (node (lf 8486466157489704943750) (lf 136353267253326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 105015306240048) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033271307) (lf 3293511) (lf 1098959680723877908) (lf 5033271307)) (node (lf 12617859212) (lf 119856431841296) (lf 8560235117180634153034) (lf 12617859212)) (node (lf 131956429430990) (lf 1004393985495842824) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225344864161882050265136) (lf 1004418178241675324) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5570207763) (lf 3342701) (lf 936856480001851428) (lf 5570207763)) (node (lf 135802102669491) (lf 9150593952646429409308) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 990868890211549196) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440393833) (lf 1044957723190165586) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698111115) (lf 878301994572759086) (lf 8560172049193664806954) (lf 14698111115)) (node (lf 139101174472861) (lf 131953878499386) (lf 139101174472861) (lf 139101174472861)) (node (lf 876647) (lf 108864469516324) (lf 876647) (lf 876647)) (node (lf 9445872513900345131196) (lf 7231871349203642138632) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1204363) (lf 3178789) (lf 846753699786522636) (lf 1204363)) (node (lf 100617059360903) (lf 1080977171206242382) (lf 7305793462074738245692) (lf 100617059360903)) (node (lf 12175256455500754599946) (lf 131956428636256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943819) (lf 115461539381296) (lf 16040943819) (lf 16040943819))) (node (node (lf 1206980094371930116) (lf 3211601) (lf 7748524305053594992660) (lf 1206980094371930116)) (node (lf 1071961176664227982) (lf 95667980976156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020456222074355730) (lf 909832137216704520) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011597586640) (lf 1044942878508122180) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1243039678052057092) (lf 3424633) (lf 1044949469739221028) (lf 1243039678052057092)) (node (lf 16711622839) (lf 864786791604420654) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605909) (lf 860280997248581652) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956283577) (lf 1062977070374420584) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572230797) (lf 13087719478) (lf 882808885621522480) (lf 121506572230797)) (node (lf 70922862534705) (lf 1135012667535720512) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990851) (lf 129755190755364) (lf 1990851) (lf 1990851)) (node (lf 2105583) (lf 936823494652854280) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 8560226075896518934540) (lf 4630814725)) (node (lf 3825524745) (lf 1117015865977405536) (lf 8117459212916736180292) (lf 3825524745)) (node (lf 131405666967755) (lf 1117015860944044116) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177957) (lf 882803389875388466) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222795) (lf 3359067) (lf 828753594659684388) (lf 11745222795)) (node (lf 11289668611578869858322) (lf 864776895194464284) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327672045637) (lf 1098953083654496264) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 1004423676470984774) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642899) (lf 3441023) (lf 828753594659766310) (lf 14429642899)) (node (lf 103916399583387) (lf 7084387493895012302902) (lf 103916399583387) (lf 103916399583387)) (node (lf 123160135155868) (lf 1004413777510744084) (lf 123160135155868) (lf 123160135155868)) (node (lf 16980598971) (lf 9002641686692668473352) (lf 16980598971) (lf 16980598971))) (node (node (lf 270351) (lf 1080971125435793466) (lf 1098986069003108400) (lf 270351)) (node (lf 1630403) (lf 8265123235300205346880) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 909832139229970470) (lf 16443580645) (lf 16443580645)) (node (lf 8658067553) (lf 7231970428395444469768) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 1062930883167944724) (lf 11208302727)) (node (lf 1400875) (lf 8855220860888101011472) (lf 9003074065242245660740) (lf 1400875)) (node (lf 62128917192783) (lf 107764958093380) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 1099000916571226162) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907429036952849055752) (lf 3490145) (lf 115454224236580) (lf 82209907429036952849055752)) (node (lf 12685090965) (lf 1134992876326420508) (lf 12685090965) (lf 12685090965)) (node (lf 118211661586583) (lf 1004400582834143244) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1062972121162809418) (lf 2023543) (lf 2023543))) (node (node (lf 12416458889) (lf 1080971122617221136) (lf 9002857875967457067046) (lf 12416458889)) (node (lf 1423205656064114716) (lf 1116992771199762486) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 12986944728738600452128) (lf 122606686879780) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 114852675792886373586534460) (lf 74770012209160) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826967) (lf 113262784528456) (lf 1062970465587003440) (lf 1826967)) (node (lf 47834058006599) (lf 117653516222536) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 93464864096298) (lf 16040911015) (lf 16040911015)) (node (lf 17248952513) (lf 8117459179931387346952) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 155655) (lf 3178773) (lf 666609713080860684) (lf 155655)) (node (lf 303139) (lf 14631329882) (lf 8707755016679445807160) (lf 303139)) (node (lf 57729796874311) (lf 15033172052) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355549880548) (lf 122608163455024) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 11476770955) (lf 3457353) (lf 8117396136133673811988) (lf 11476770955)) (node (lf 129754989936780) (lf 138548129792016) (lf 8117513262709334491216) (lf 129754989936780)) (node (lf 1080987069898670224) (lf 860285394489851912) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192107241) (lf 1098981670956818492) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 3457393) (lf 1062957271447273508) (lf 12013707411)) (node (lf 135801968418983) (lf 9298275991627431346204) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 1044957718492545036) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259515448) (lf 1098993765584724050) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15944730714125) (lf 13087653934) (lf 1044932977064558640) (lf 15944730714125)) (node (lf 16980091037) (lf 8043744288718243676218) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 111057050353700) (lf 1892581) (lf 1892581)) (node (lf 9445872510601273245884) (lf 8560036922513145774088) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1597587) (lf 3309861) (lf 990868890009862156) (lf 1597587)) (node (lf 819750800901554310) (lf 123158389325908) (lf 8560172059089269456956) (lf 819750800901554310)) (node (lf 129207314800843) (lf 138554572243056) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 120952655151152) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940485) (lf 3342673) (lf 7748569341049868779540) (lf 9731940485)) (node (lf 7583703087) (lf 6863008536317934354460) (lf 7583703087) (lf 7583703087)) (node (lf 133605361344659) (lf 945830694914506760) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896979) (lf 1062972120760156228) (lf 7986896979) (lf 7986896979))) (node (node (lf 1220755) (lf 3539321) (lf 1062964968028782628) (lf 1220755)) (node (lf 1581241) (lf 9298023799943902789678) (lf 1581241) (lf 1581241)) (node (lf 53332555767837) (lf 860285395295158292) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018089) (lf 1099008059235991647) (lf 17249018089) (lf 17249018089))) (node (node (lf 121506840682637) (lf 1008906383028650038) (lf 945859281344233520) (lf 121506840682637)) (node (lf 96718788228421268288176160) (lf 119859653066816) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876069) (lf 134148203995172) (lf 1876069) (lf 1876069)) (node (lf 2056431) (lf 1062924286098276360) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000375941) (lf 3326259) (lf 8707908114877520871436) (lf 10000375941)) (node (lf 3288637449) (lf 1117024662070427760) (lf 8117477227315245695044) (lf 3288637449)) (node (lf 131405666967695) (lf 9298140915524447191126) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 936853737799548978) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3490139) (lf 936839987327189028) (lf 13892968591)) (node (lf 12282388627) (lf 7896071240443822080028) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879364) (lf 1004384090159480844) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724936103172250681444) (lf 1062958370959122502) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659209) (lf 878287698908119056) (lf 909818389160394790) (lf 10134659209)) (node (lf 138001260109979) (lf 105565330604086) (lf 138001260109979) (lf 138001260109979)) (node (lf 138553499295900) (lf 1004418175557320724) (lf 138553499295900) (lf 138553499295900)) (node (lf 16846250171) (lf 6789068426640514777096) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 12885426211) (lf 1044943972181000240) (lf 86441664369572614215221262)) (node (lf 46734143692805) (lf 9298239982621621616704) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443547845) (lf 945860936248999974) (lf 16443547845) (lf 16443547845)) (node (lf 8658034753) (lf 8560136001704948105224) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 7231871355800711905300) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 864770298124697616) (lf 7748569368537659473990) (lf 10994736881380117200906)) (node (lf 53331750363153) (lf 127556167467103) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040714415) (lf 891813887665029176) (lf 16040714415) (lf 16040714415))) (node (node (lf 88520417976457) (lf 3195235) (lf 134148203610148) (lf 88520417976457)) (node (lf 103366442500244) (lf 119857237147676) (lf 103366442500244) (lf 103366442500244)) (node (lf 2040023) (lf 882782499154460684) (lf 2040023) (lf 2040023)) (node (lf 7986667575) (lf 990906273606893648) (lf 7986667575) (lf 7986667575))) (node (node (lf 828750302433935496) (lf 89620667236380) (lf 9002893904764476096550) (lf 828750302433935496)) (node (lf 106115557187741) (lf 864793387868880954) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101305041) (lf 12818186276) (lf 15101305041) (lf 15101305041)) (node (lf 139105067180253) (lf 882780298319003656) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214830097) (lf 119859854393416) (lf 1099008059235991600) (lf 2214830097)) (node (lf 98531217821735768226848834) (lf 136347495596104) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 1004411579963850794) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 7748542312855034740744) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 8559955859918876213260) (lf 1138821)) (node (lf 1368227) (lf 16107724912) (lf 8560226100085774745656) (lf 1368227)) (node (lf 44535120437257) (lf 119861129461846) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742795) (lf 122608700391472) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476885643) (lf 3195211) (lf 9002857866071852417044) (lf 11476885643)) (node (lf 61026184060971) (lf 1134986279256752144) (lf 9003002014245277368400) (lf 61026184060971)) (node (lf 63227757764691) (lf 1004403881100640264) (lf 63227757764691) (lf 63227757764691)) (node (lf 132507057856721) (lf 909834883244310596) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013756563) (lf 3178869) (lf 1044943972181000228) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 7896026214343152943150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 1098955282677751820) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 1062970471157170268) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237020685) (lf 1080971124630487086) (lf 891813885987192880) (lf 51129237020685)) (node (lf 516143) (lf 9298239979323086733370) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 115455096930340) (lf 1876131) (lf 1876131)) (node (lf 1007727) (lf 7305676339897124077576) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409359877) (lf 3522857) (lf 8117396131735627300876) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 8560226102284798001212) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 8265105228598277226574) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1639371844329750628) (lf 127558314950704) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1171471) (lf 3277139) (lf 8117513229723985657876) (lf 1171471)) (node (lf 4362477585) (lf 8264961085922410414108) (lf 4362477585) (lf 4362477585)) (node (lf 1089990970752647314) (lf 1004423672310235144) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846332147) (lf 909835982755938374) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220741) (lf 3391869) (lf 1098999263142838308) (lf 1220741)) (node (lf 1531963) (lf 1116988373153153070) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669852) (lf 828743701672427540) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445854497302812360888) (lf 630578717843881992) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121508719730829) (lf 864793393975787578) (lf 1098981670956531760) (lf 121508719730829)) (node (lf 9445602264933595545760) (lf 138551351017536) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258149) (lf 860285396503117862) (lf 7047258149) (lf 7047258149)) (node (lf 2023647) (lf 7305739390291907379208) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1105927) (lf 3359035) (lf 846758097832935444) (lf 1105927)) (node (lf 7046733833) (lf 702640712344371216) (lf 9002947964452679057476) (lf 7046733833)) (node (lf 8191291231262545068174) (lf 9298167939321234718810) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210991) (lf 990896933328093234) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361882121) (lf 3277149) (lf 93461709930532) (lf 44531361882121)) (node (lf 16308920467) (lf 9298023790048298139676) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248672278) (lf 860278797688422412) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028083) (lf 936859779543466058) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237129) (lf 10939924496) (lf 1098969576328527910) (lf 1237129)) (node (lf 9224227824150620029082) (lf 12214403126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 1044916484390510612) (lf 778327) (lf 778327)) (node (lf 68727731888189) (lf 7453151213295266594824) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1564833) (lf 105564055699520) (lf 990906273405468720) (lf 1564833)) (node (lf 97926681115941660810297348) (lf 14362001480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1044940128051331110) (lf 7047274567) (lf 7047274567)) (node (lf 17249050873) (lf 7748515291257270468616) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1122313) (lf 3227973) (lf 846758097833033748) (lf 1122313)) (node (lf 12550758539) (lf 8265006115321614434320) (lf 8560235114981610897478) (lf 12550758539)) (node (lf 12396644407632502259728) (lf 860268901815189512) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 62129856913489) (lf 1004418177973239864) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 720655664502898824) (lf 3342691) (lf 945857082320945188) (lf 720655664502898824)) (node (lf 134153036513428) (lf 138548935098396) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398278219) (lf 909832137485139980) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 1062963874087403600) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107389979) (lf 89620667334684) (lf 8560226090190170095654) (lf 6107389979)) (node (lf 12685107357) (lf 8855301948771138011194) (lf 12685107357) (lf 12685107357)) (node (lf 17248821457) (lf 122607492284452) (lf 17248821457) (lf 17248821457)) (node (lf 141304224719037) (lf 945830694041714696) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6509830161) (lf 131954482479176) (lf 7748479288848530505784) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 1080987063388209224) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 990896932791222314) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293443) (lf 8117504215927661133832) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 990868890009763852) (lf 1138823)) (node (lf 1368103) (lf 113262784577614) (lf 9002956965054864048184) (lf 1368103)) (node (lf 12101532530700077006856) (lf 138552827412566) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040960235) (lf 111057050353712) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887580933094851559428) (lf 3342667) (lf 8117450179329202356244) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 9298239956233342550032) (lf 8707908153360427843666) (lf 131403384938639)) (node (lf 102158438020456222141603906) (lf 1004410478170505224) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731837160) (lf 945863680263340100) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220629) (lf 3342709) (lf 1044946171204288548) (lf 1220629)) (node (lf 66524816023607) (lf 9150422825756193669166) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 122605478903828) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 1098999263142862940) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736280076) (lf 878304194132918326) (lf 990893079265738800) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 963875879145504832) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 122610311200804) (lf 1892515) (lf 1892515)) (node (lf 909407) (lf 846751500763267080) (lf 909407) (lf 909407)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 8560172032700990390284) (lf 2483134469)) (node (lf 7046750245) (lf 1080983770423492698) (lf 9003056046445689634876) (lf 7046750245)) (node (lf 44535523139655) (lf 1080981565829988436) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091627) (lf 134148203995184) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956875) (lf 3490133) (lf 9003001981259928535060) (lf 9731956875)) (node (lf 1466419) (lf 837755298235498524) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 1062954524547579912) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 945864778902454335) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237127) (lf 3539325) (lf 765703199339659302) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 136351119769646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977949) (lf 1004410478975811604) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255135803) (lf 7305541231908302716936) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615939724) (lf 13087752250) (lf 945863679390810160) (lf 8117414157133615939724)) (node (lf 581699) (lf 1116998268757901376) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 882810541465698342) (lf 7852564549) (lf 7852564549)) (node (lf 9445859000902036996286) (lf 8117396129536604045320) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764917767) (lf 3244349) (lf 936830091722522644) (lf 4764917767)) (node (lf 7046897673) (lf 783705504831881232) (lf 8560280149878373056580) (lf 7046897673)) (node (lf 1712209) (lf 14965792804) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 1044932977064927282) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907356971112272592904) (lf 3375457) (lf 107756703318052) (lf 82209907356971112272592904)) (node (lf 16443187379) (lf 981870486714122268) (lf 16443187379) (lf 16443187379)) (node (lf 14430134423) (lf 1004396184787566604) (lf 14430134423) (lf 14430134423)) (node (lf 16980582645) (lf 1004423676739420234) (lf 16980582645) (lf 16980582645))) (node (node (lf 1319061) (lf 981891930814890000) (lf 7674674288259443916838) (lf 1319061)) (node (lf 35738222026781) (lf 113261912113206) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 1062972117538930708) (lf 1827031) (lf 1827031)) (node (lf 68726792364093) (lf 8559955857719852957704) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564827) (lf 1116998271643877440) (lf 990907372917112880) (lf 1564827)) (node (lf 125357547602052) (lf 16643981384) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577798375) (lf 1062972118746890278) (lf 16577798375) (lf 16577798375)) (node (lf 17249018097) (lf 9002893888271801679880) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9731907717) (lf 3162439) (lf 945837291111579668) (lf 9731907717)) (node (lf 12684976269) (lf 1080943082922901520) (lf 8707908146763358076998) (lf 12684976269)) (node (lf 132506252353743) (lf 74773166325768) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722499121) (lf 1098979471933562936) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936836693155233928) (lf 3195245) (lf 990895278289027108) (lf 936836693155233928)) (node (lf 65424633258023) (lf 1116978477548601372) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 945860934504169484) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781943) (lf 990907373118521426) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 1008913529384468508) (lf 846770192460939306) (lf 14698127515)) (node (lf 12953559197) (lf 1135009369000837178) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 105015977410596) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 1098953083654012936) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12953329821) (lf 688163) (lf 7748515317645549535288) (lf 12953329821)) (node (lf 1035945575865442498) (lf 117661569302606) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 108807751488355205487820872) (lf 1044957720505810986) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178765) (lf 8560235080896750436360) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3457297) (lf 8707908112678497615880) (lf 286725)) (node (lf 12953329809) (lf 14362894422) (lf 7674737348549831868472) (lf 12953329809)) (node (lf 44535120453701) (lf 138552290541646) (lf 44535120453701) (lf 44535120453701)) (node (lf 131957033582820) (lf 105015708942384) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5033517067) (lf 3342663) (lf 6936804515414115024916) (lf 5033517067)) (node (lf 15839232170) (lf 123154966773776) (lf 8560280153176907939914) (lf 15839232170)) (node (lf 123159329751184) (lf 860280996443275272) (lf 123159329751184) (lf 123159329751184)) (node (lf 111225898279995991998988336) (lf 990895278490615868) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5570453523) (lf 3285391) (lf 945863679390810148) (lf 5570453523)) (node (lf 101717107859607) (lf 9298167905236374257692) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 1004423672578670604) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926621122665) (lf 1062964968028889170) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698373275) (lf 878307492130979886) (lf 8560181056392919564330) (lf 14698373275)) (node (lf 1548445) (lf 136351925076026) (lf 1548445) (lf 1548445)) (node (lf 942183) (lf 108858027065380) (lf 942183) (lf 942183)) (node (lf 9445872513900345000124) (lf 7305658325498614562824) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335435) (lf 3195173) (lf 882782497342357516) (lf 1335435)) (node (lf 127005875364007) (lf 1080977173353726030) (lf 7674728343549600366652) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 136354475212896) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 115455096930352) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720907) (lf 3244369) (lf 8117459186528457113620) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 783712102706954268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 909801897895477256) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 1044942872669577284) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046450943836164) (lf 3449251) (lf 1098992666072973348) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 7896071250339426730030) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294557) (lf 105013292957716) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712114409) (lf 1099005865245966440) (lf 16712114409) (lf 16712114409))) (node (node (lf 121508719730843) (lf 927848737836482614) (lf 891816085010481200) (lf 121508719730843)) (node (lf 96716463925156082222497824) (lf 113262583201856) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990819) (lf 129749620613156) (lf 1990819) (lf 1990819)) (node (lf 2105567) (lf 945830694041813000) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9463472261) (lf 3227955) (lf 8560235083095773691916) (lf 9463472261)) (node (lf 7046897703) (lf 1135030262339436640) (lf 8560181070686570725444) (lf 7046897703)) (node (lf 114912858300559) (lf 1135030259721961556) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 891810589130145842) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892706443) (lf 3391835) (lf 846767993437601828) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 105563585773596) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995510293) (lf 1099000913752653832) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 1044943972181205062) (lf 2007157) (lf 2007157))) (node (node (lf 12282159239) (lf 3506559) (lf 846767993437683750) (lf 12282159239)) (node (lf 138001394393259) (lf 102266795671606) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520860) (lf 936830092729516052) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846315739) (lf 666607514057605128) (lf 16846315739) (lf 16846315739))) (node (node (lf 778273) (lf 1135009371618508858) (lf 936857579513495600) (lf 778273)) (node (lf 1663171) (lf 9150593972437638709312) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 936853736994242598) (lf 15638241477) (lf 15638241477)) (node (lf 8658067521) (lf 7305757404690416893960) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 1098959680723779604) (lf 13355786375)) (node (lf 10994520702000933650442) (lf 100065222246416) (lf 7748542346939895201862) (lf 10994520702000933650442)) (node (lf 53331750412305) (lf 115461539487826) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943791) (lf 882810542673657912) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724190736521) (lf 3514795) (lf 120952453464100) (lf 79724190736521)) (node (lf 16443220153) (lf 113260167282716) (lf 16443220153) (lf 16443220153)) (node (lf 9076798001593970114710) (lf 828739303625916428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 1099000918181838922) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319049) (lf 819744752848519196) (lf 7305793449980110340134) (lf 1319049)) (node (lf 1423205656265465884) (lf 8043744286519220420662) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 12987084341976450695200) (lf 105014769303588) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245805) (lf 801715503818375176) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564815) (lf 10939433032) (lf 1098999263142838320) (lf 1564815)) (node (lf 56630687899719) (lf 119852807913544) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 1004400584847409194) (lf 16577781959) (lf 16577781959)) (node (lf 17248821441) (lf 8560181037701221892104) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 666609713886167052) (lf 155659)) (node (lf 319523) (lf 15033720928) (lf 9002902921859335503928) (lf 319523)) (node (lf 44535120453641) (lf 16107044948) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 107756703440944) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3490121) (lf 8560117993903508357140) (lf 13624254603)) (node (lf 15839232140) (lf 981863889644453904) (lf 8560235120479169036368) (lf 15839232140)) (node (lf 131956429430928) (lf 801715506838388744) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507192107217) (lf 891820491177246788) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161191059) (lf 3482023) (lf 1098986069003108388) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 6863008546213539004462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855771) (lf 1062954524816015372) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872496543863466164280) (lf 1099000918718709842) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18143888187405) (lf 927848737299611694) (lf 1062947375842476080) (lf 18143888187405)) (node (lf 532543) (lf 8265105217603160948794) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 122609103093796) (lf 1925349) (lf 1925349)) (node (lf 1056887) (lf 8707610875103090622472) (lf 1056887) (lf 1056887)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 1044912086343614476) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 131954482479188) (lf 9002893916859104002108) (lf 1035927981531652258)) (node (lf 120410416439435) (lf 138555109113976) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 122610311200816) (lf 1941613) (lf 1941613))) (node (node (lf 10537279629) (lf 3162451) (lf 8117504222524730900500) (lf 10537279629)) (node (lf 35737416622097) (lf 7084369465202851627036) (lf 35737416622097) (lf 35737416622097)) (node (lf 1089990970954113218) (lf 1004418174752014344) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332435) (lf 1098986074036666436) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537312403) (lf 3187075) (lf 1098993765584617508) (lf 10537312403)) (node (lf 16711688377) (lf 11677532206) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 801722103908155412) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956185273) (lf 1099008066416705644) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719763613) (lf 1008913531129298998) (lf 990895278289027120) (lf 121508719763613)) (node (lf 96718788228421268019740704) (lf 123158187999296) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315726437) (lf 134155384815652) (lf 7315726437) (lf 7315726437)) (node (lf 2056415) (lf 1098953083654111240) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 9003056020057410568204) (lf 13221601413)) (node (lf 7046832165) (lf 1135039060579942512) (lf 8560199085085080240196) (lf 7046832165)) (node (lf 131405532717255) (lf 8855446079352376918102) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211051) (lf 1004417078058942514) (lf 7584211051) (lf 7584211051))) (node (node (lf 7600842263877932630150) (lf 3539291) (lf 990883183660941348) (lf 7600842263877932630150)) (node (lf 16308953267) (lf 8265006121918684200988) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509879316) (lf 105012755988492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724918087124272316500) (lf 1062972120894373958) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12416376981) (lf 878297594512916496) (lf 936839987327270950) (lf 12416376981)) (node (lf 138001260044443) (lf 864791189650931766) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 990873288258060308) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 6936642379230459625480) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 12886237248) (lf 936859778536783920) (lf 1319067)) (node (lf 11953940565910847266882) (lf 9298276011418640646208) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1099008067021611204) (lf 1004418176765280294) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657969249) (lf 7305793433487435923464) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 7748380189865518874644) (lf 13355901063)) (node (lf 12550791339) (lf 105562780467216) (lf 8560226107782356140102) (lf 12550791339)) (node (lf 62127843385361) (lf 129755190755423) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855513644349823500462) (lf 1004411580903374904) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114908697043081) (lf 3228003) (lf 882806686598234148) (lf 114908697043081)) (node (lf 134153036562610) (lf 123155772080156) (lf 134153036562610) (lf 134153036562610)) (node (lf 2040033) (lf 1004410478438940684) (lf 2040033) (lf 2040033)) (node (lf 16712130803) (lf 1004423677142073424) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 107212853280796) (lf 8560181054193896308774) (lf 1269787)) (node (lf 1548475) (lf 105565599039546) (lf 1548475) (lf 1548475)) (node (lf 17248821469) (lf 6375735332) (lf 17248821469) (lf 17248821469)) (node (lf 139105067049149) (lf 891787497707962376) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 4362346525) (lf 123156241842248) (lf 7305793456577180106802) (lf 4362346525)) (node (lf 98530627489893313900199942) (lf 138546787287112) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 909832139498405930) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 8560199052099731406856) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 76969035464716) (lf 1204357)) (node (lf 1400995) (lf 16644595832) (lf 9002947957855609290808) (lf 1400995)) (node (lf 57729259970569) (lf 123159664394326) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 108864469516336) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624369291) (lf 3244363) (lf 7305793440084505690132) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 8265105194513416765456) (lf 9003056057440805912656) (lf 91277957943850287122137102)) (node (lf 63228026200147) (lf 846751503112175624) (lf 63228026200147) (lf 63228026200147)) (node (lf 141303419347153) (lf 1004413780731969604) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14161240211) (lf 3228021) (lf 1098987168514752548) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 7084387489496965791790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 1099000914021089292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130805) (lf 1062970465587028060) (lf 16712130805) (lf 16712130805))) (node (node (lf 51131384569877) (lf 1116988376039227438) (lf 909828284765110320) (lf 51131384569877)) (node (lf 1581247) (lf 9298276008120105762874) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 122609640030244) (lf 1925351) (lf 1925351)) (node (lf 1007711) (lf 8560054936911655288840) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 8560117989505461846028) (lf 2483101701)) (node (lf 3288653861) (lf 1080981571400237142) (lf 8560235109484052758588) (lf 3288653861)) (node (lf 1053962173196812426) (lf 9298167932724164952142) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1639378441600868458) (lf 129749620613168) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 3154255887) (lf 3293523) (lf 8560235087493820203028) (lf 3154255887)) (node (lf 7583834161) (lf 9150404801462079504412) (lf 7583834161) (lf 7583834161)) (node (lf 8929206034056095482002) (lf 1044940126038065160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 1004413780866187334) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312389) (lf 3416479) (lf 1062977062656868388) (lf 10537312389)) (node (lf 33539064487979) (lf 11677630510) (lf 33539064487979) (lf 33539064487979)) (node (lf 105181121531399715726983196) (lf 1004403881905946644) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2056315) (lf 6789032397843495747592) (lf 2056315) (lf 2056315))) (node (node (lf 6936696433977169445004) (lf 102265520717882) (lf 891820483057057840) (lf 6936696433977169445004)) (node (lf 1153027620231151776) (lf 8265069192104676802624) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852630117) (lf 860288695038050342) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 7453313342881852227592) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 882786895388770324) (lf 2617319431)) (node (lf 3825606665) (lf 8264843985735028801552) (lf 8117513256112264724548) (lf 3825606665)) (node (lf 8781650092566125297806) (lf 9150666047623862812768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449960495) (lf 990889780932476978) (lf 7449960495) (lf 7449960495))) (node (node (lf 44533509398541) (lf 3293533) (lf 97859890708516) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 10469572636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248573974) (lf 1004393985764278284) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114419) (lf 945866978798223434) (lf 16712114419) (lf 16712114419))) (node (node (lf 1515671) (lf 13087408144) (lf 7453286337776762372134) (lf 1515671)) (node (lf 9224227824150619963546) (lf 100061195862070) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 1044957719029415956) (lf 778319) (lf 778319)) (node (lf 68727329366109) (lf 7674512142180183867400) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826977) (lf 1008911880586788928) (lf 1044949469739221040) (lf 1826977)) (node (lf 11953940565910645915652) (lf 14630469704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 1044926379995160614) (lf 7047274535) (lf 7047274535)) (node (lf 17249050865) (lf 8117450172732132589576) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4899086345) (lf 3260741) (lf 882786895388868628) (lf 4899086345)) (node (lf 15772115115) (lf 8855301925681393827856) (lf 9002956972751445442630) (lf 15772115115)) (node (lf 12396716465226540187664) (lf 666607518017028104) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 70926084186217) (lf 990893079467360312) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7674566190327676371080) (lf 3178857) (lf 990893079265738788) (lf 7674566190327676371080)) (node (lf 134153036562580) (lf 7896134290838605381660) (lf 134153036562580) (lf 134153036562580)) (node (lf 67626206978123) (lf 909804096918732812) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577880279) (lf 1062963868517261392) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361555) (lf 107212853379100) (lf 9002956955159259398182) (lf 10537361555)) (node (lf 16980091067) (lf 9150449853951027707962) (lf 16980091067) (lf 16980091067)) (node (lf 15101206689) (lf 105015708942372) (lf 15101206689) (lf 15101206689)) (node (lf 141304224653533) (lf 990866690986508296) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6510092321) (lf 138551552344136) (lf 8117414170323392626744) (lf 6510092321)) (node (lf 127008023109831) (lf 1117015860944044104) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121098345) (lf 1004423674591936554) (lf 8121098345) (lf 8121098345)) (node (lf 3318163) (lf 8560226073697495678984) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1044912086343516172) (lf 1204359)) (node (lf 3691372583) (lf 963883583041880142) (lf 8560280143281303289912) (lf 3691372583)) (node (lf 1663051) (lf 123159932829786) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 122609103093808) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206973497100812292) (lf 3440975) (lf 8560172037099036901396) (lf 1206973497100812292)) (node (lf 855780147877691534) (lf 6862972507520915324956) (lf 9003056058540317540434) (lf 855780147877691534)) (node (lf 102157552558725185994768402) (lf 891817738707189768) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1085498367919587536) (lf 1004418178778546244) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1243008891726479364) (lf 3252619) (lf 1098989367538040868) (lf 1243008891726479364)) (node (lf 8120639543) (lf 9297996778346138517550) (lf 8120639543) (lf 8120639543)) (node (lf 53332555817045) (lf 860278798225293332) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130745) (lf 1099000919389798492) (lf 16712130745) (lf 16712130745))) (node (node (lf 86322065875085) (lf 864791194952532022) (lf 1044936275599491120) (lf 86322065875085)) (node (lf 1581121) (lf 1008911876090298432) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 127556167467044) (lf 1990891) (lf 1990891)) (node (lf 115457138689183988937637950) (lf 882780298319101960) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 8560181039900245147660) (lf 4630618117)) (node (lf 3825606695) (lf 1135026965952036954) (lf 7453376426261984362564) (lf 3825606695)) (node (lf 61028197556295) (lf 1008926169741606996) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177963) (lf 134155384815664) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956871) (lf 3408215) (lf 8707908119275567382548) (lf 9731956871)) (node (lf 63225878470707) (lf 8264979100320919928860) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158341) (lf 1062924286098661384) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 945864779774967878) (lf 16846315731) (lf 16846315731))) (node (node (lf 1499287) (lf 3359103) (lf 6936741474914936373286) (lf 1499287)) (node (lf 103916399648939) (lf 1080959575597416494) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766813) (lf 891794096455729172) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599027) (lf 7748263089678137262088) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414155484147122316) (lf 107214866645050) (lf 990899676335603760) (lf 8117414155484147122316)) (node (lf 614467) (lf 1135012667535818816) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 882796792805621798) (lf 7852564517) (lf 7852564517)) (node (lf 2105473) (lf 8560117987306438590472) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3277117) (lf 945837291111481364) (lf 4765048839)) (node (lf 10920940896786848202788) (lf 95667175669776) (lf 9003002007648207601732) (lf 10920940896786848202788)) (node (lf 53331750412361) (lf 105015306608690) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 1044957721042681906) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429028706310520840) (lf 3408225) (lf 108856349163556) (lf 82209907429028706310520840)) (node (lf 12685041813) (lf 1008892084880998428) (lf 12685041813) (lf 12685041813)) (node (lf 16577650887) (lf 76972189679628) (lf 16577650887) (lf 16577650887)) (node (lf 16712114405) (lf 1044946171204460618) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416360585) (lf 1008895936393117712) (lf 8117396146029278461990) (lf 12416360585)) (node (lf 68723839311931) (lf 117659958689846) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 1098959680724262932) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419804) (lf 8707529810309797806088) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826971) (lf 1135012670153392192) (lf 1044950569250865200) (lf 1826971)) (node (lf 125357547602052) (lf 16912449608) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257863) (lf 1098983323579875366) (lf 15638257863) (lf 15638257863)) (node (lf 17249018081) (lf 7453376393276635529224) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 79174032212100) (lf 3211591) (lf 990873288056373268) (lf 79174032212100)) (node (lf 15906349227) (lf 113259361976336) (lf 9003056051943247773766) (lf 15906349227)) (node (lf 123709085573265) (lf 122604673597448) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129454063665) (lf 1099000916973879352) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936836693155217544) (lf 3244397) (lf 1044938474622779428) (lf 936836693155217544)) (node (lf 93696104730989123407855654) (lf 1134992876326518812) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 945832893937762316) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577650871) (lf 1004423677276291154) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 1080971123422527516) (lf 882798990016774186) (lf 12550627475)) (node (lf 16980123837) (lf 12482936890) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 107764957872164) (lf 876645) (lf 876645)) (node (lf 139104664395965) (lf 747672308155727880) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15100813469) (lf 1335380) (lf 8117450199120411656248) (lf 15100813469)) (node (lf 963883583311200390) (lf 119860592590926) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803303) (lf 1062954526829281322) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195149) (lf 8707809033486695284744) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p37818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd749f8506f8e8614fc3c344b3879212ca836d06d20de132c8b4506d898612fc83653f18a5a4f1a9f7c39d01824bea9f6c17103354fae2619256a7d3132c2619258a7cf06149f2c0bd03d54f8e3e5855527be124c46288c7128224dc46e88bf27c6159a40bc1710aaa4f7c24988c5118e250449b8817117e066c9f1c1c309a94f862e18608903b21bc40e53c783ee4f1a9efc1750e7a124c27d53dd840205b29edc74506a54eae9d5910720ae12f4884456b8aa215aa1efc04b07bd4f662ae855909e14f5e2f08608a7ab197c32e85aaa7a70e6c09f830ea7a307c429685510f96159c9e7c70b279b2384492c92712494f2e2a881f10a5a159a7a0c0af037d3ce679c8f41032e06647984f419eb6064c7a04f399e9e3ce40ca8fcaa47342f492f84c1253548be1dd8043024a4e141ea44b38d8612ca8bbc179015606da8b6c7d70c8e1e12838d07122ee13048b64eb39ac23c3c2608eb2a12b425491c84c1245d4f268e2908509824782259c11909654f1e2a887d30ace4cdc1d653c58b36008c119435587320d529e1c1cf03b205b241fc861107d4f060eb81e502d94efe0fc81d903754ef608784b4a7774ed49dcc06504654ede2ad855d095d4ed62f485e50f794ece1378352858f084c16353b183f205b29d7c3c9021e12ca9d6c74506a94eae9d5905f097241829d5c4c7098244a29d4cbb315e60d745c343b58fb60ed29d3c3c909654e9609f8314a7470f142ef8400a743492c928843d24a94e7e10a85e1045d24261cb820306fe0ed2420c90910814e7605b829686af0e641ab539b87321d141ab539983f602bc07d42a5873a0a929cbc39703fa0ec29cac2a1272719ac33385aa87a30eec1e843b98fce0ee29c8c4170b660f5296dc3bf0c364b6c9c6538f807e4e2a9c6c211010e09b29c5c5b907ad21e646d8878a713041402084c325fe204640881249027236c409538787760654982932b270b21ec40ac86110293fee7fd9005097e3f5a9c1d383099212f480053839ff6130c80253818b2e16643a8537f8b1e16443a852bf8bd64afa9bec5c30bc24d229bdc3970fce082c1da53798fce082c1db5377818203ea9bac38526e71f6c1db53718f8e0eaa9b7c5510f9e11c42b4536d840e0eda3c6c0af01561e34034802ea6d70eec2dc83d2a6d3035454353678b6e00dc98a53658b6e1d6431c5363906e20929b0d3490faa1ef29afc3c50abe1574202472f84124d1a38ec71d0e5e1ef2422c08704d503fe497884481f303fc0e980f894b70ab415b8a5a81ef030c07b5265a6be16fc2dd9264a6bf44342db910ea193093412090c8a6bb437411d9148a6b716ac36a864aa6b3046425b5331871e4cc29abc03907a54d5618192bea6a7023c219535182fa05e4219534f928221029a6d053047641a29a5c8df103324dc40c53498e821cfc2d55347818203f29a2d0e3229e08ec7d24231842a08c29a1c08f08694afe10a92bea6830e5c1dc533f8e8614fc3c444578abe033422b533d811e10da99dc38d0f154ce62a881f7266215a499bc86b11cb239c472533587260c6c998533387061e12998c1f7075d4cbe1c9821f0caa0a5c0e58300a65b0e643a6865d0f790f762ad83990e9e1ef20e0c05107b906fe0df81cf03814cae2658103024d209e2ec805f07e51fe641389310ff14ca633186a0a64f1d143de532591fe20a2991c7570c714c8601980d5013d4c7e3f68870a63b164c2c68400a6371d5c26486d0a633083401e821aa62f185431a5315841a086a989c6170c694c461e98639261f21d447fc91f11fd4c363ac86d08fe71fcc48c86d0a6171bfc0a583129127224c4978870a61319c4244530782b205340f553058b7a010c26583d6a6071a4c34687bca603130c0828126a5ff16fc10d481f83e207342b3881f12822372408c82b0e43241c40847158e2a1c843de52fd8cc21a8297dc66305494be638892f7909e250449052f58e86145a979c60325e31c6c976c72d0f791a961e392ec8c771784183806d046518de31d857f0c6d1a7e34f87a50d494bbe30a8638a5db18b404c8434821716ac33786b50f790426085810903d5115e3368456a5d70e7415152a78abe19b422d478d833e06a405581eb02124a9a3c5c78b0f421e32953c215016600bc0cf81a9254d4ba609f832302d94b9e2af8456910b236c44252e58f3e1a2449f89099282242243ec92f11251fb63f6887ca5bf001c00292dea5a70f0c9694837925e20da971c87f11294b860a081eaa307185c30a9182916b1fcc45a48f98baa0fc23f7c7ef11f14b7e19b86ab059121263f9884890ff1fbc43f43db87860f6a96ec897123e22ca96dc4270fee20f296cc63925af224c49788faa5ab18e431a87c30d114b4e2e683de91370f0c2e383dc853f0e7414f47f78fee226a80cd0190b8e407a968c3c307b94b3e4238839923e20e2966c8e3100f243c40352cb828a052401752c9828e050c01752c7827a04ec01743b7872e0eda962c74302fa145a961c0b7055e038a960c6a10b861a8a95fc07104650db61b681fd076d4af642a894112650eb61c783aca57707440ec81bca57305e40be8436a56f074c0ed81bca56b131425c921ca56728342498a06a5631ea43d0817b06a94aae95592ad255f2f642388a78a55b11ac2308c00a5573094544846d17b54aa603492a780da07aa952c1f70755) (ReplayFast.packedGroup 6 0x9ec144547980ca08c2a19d4330ad151de2f08230a8eb172c1ec547383fe15042bd54718cc2030c35192c1287a1162a37c17d0a3151b62f58402a8d71ce427e5469911e24ea3c8c5bb26324c9431c468b830e1d3c28c46858d161e44342546783de5182a32d45b28c721ac472856aa8c31f441d6545f901221aaa2ec0c125d5516e3e983aca8b34d2c0ce54578182510aa2ac7d3075a514e99b8568a8a31714304544f921a1a22a26c7430a31244e4368912a8970f9420d5449a85201faa23c1730e72124c27d5445818209bca21c66325d5510633692eaa87f196c14b543d8bbe1822a1dcf9f1f5e132c7a454398b8e0f629f1c0e327c61a22a1bc8b510ed50d639c84faa8671d8ca18c91911bd50be96680e2a85b092487443b9872e0ee2a15c86b11ca4fcaa14c06100c607aaa08c011104150362e18604a80b080c9a053e7823a05b2070c0e10d0e4f8e4058912a7bf198422c53bb8b7a50329d9c6610d354e9605c80e2a73b1f142978566a72b12fc83b53919e8e130c7be538b8cc60a829c4c85b11d14e1e3b085b70ec51e36026878c853b0e7414e48178a4e205a9adc5c926b5207e2a8881ea6230eec98842a3842a0a8a9bec6e727c54dc61cd93a4a6bb0e749ca5357842a4eea997c2ad265d4ce610a9404a19343249ae531b8b6e4c6a99ac5bf26194c8e2db9322a6570e3c99c52ff8732504296dc55b27cd4b0e2a993dea54b00e49c84a5b810e4b6a4a4c3952739251e1ce93b2928b0ae452d4943842a4df24a0c38f26e124de1069388926b0eec9c5493187764d5a497c043270d211630d8844924f1f9435048f9877a23e248fc04125fd243e2df931491cf1f4c99a48db80864caa162c21305890ebe1c783ae84d30844134426d842209b2135c21104d510ae1df842a919b07cc96145698aa215a21f6c3bd07d90fce1de83f286030e4c1804297872a0a5a213c3bf084d0bfe1c982fe86730e4419c42678422099a164c213059121be1c792a487570e3c1d543a9871e0ea21d3c38f074d0f4e1dd83d2879f0eec1e743d787760f5a250c3c109410fbe1de83ee87e30ef41f843f5877a0fd224ec3c1093912961e084a4893f0f0424f44fd8aa613f23fac86f0fe921b6437886c90b721bc42d485390de214a41ac86f1069202e437880a839b239c0e648bd91ce22f240dc8e71035228647388a0911f239c466480991ce2022430c8e7111d20be430882e900b218440247fb90c21fea426c8611099004646d801091af236c46b48ab91b622aa401c8db100522de46d88b6921b243c486488d921e223245dc9271175230649388c09117249c4454919926e24d2463c937118d215e49b885691e3250447848c59282231242ac94110a9213e4a0884e920f241c48c48d5920e235242fc90710bd234e48f88d2914f247c4534897923e225a42ec91f10b9229649888a491d724bc47547eb925e1faa457c92f115d1e7e4a4879e927f250c3cf48f5928e1e7a479c9450f3d23c649f879e8b1723c42c548ef91de162a476c8ed0b1523ae475858a904723d42c5482191e6162a0e6c82103991fd641181cc80231fd400847f18fe200423f5c7eb0021086e10685b704350cee1c8833a867b0e4419e44fb8aa613ea269c55509a513562aa84d489af155426b44418aae1102212c3bf084910a61df842888470efc21144a38782128a2b3c5510acd158e2a885628acb15442b243e187860f829ffc55b27fd4fce0fb93f2a7b70e649ed43df87860f7a97ac55b25e90ed61cb83b48773082c1dc53b9842a4ee29d6c39927594ef61e493bc92130cb448453558bd64d529b7c1f526dd4cc63e99330a71b186c9c65351878e4d429a9c3c726a54d663619358a67b0f1c99e530587764c1298cc5bb2631509e033931ca6870f1c9a14827877a209a0e0c3c303814bee1ce92faa84b013c96852c58a7e4b129fec05107b50a861ce82a0854f0e74153445b8abe116a289c55b0a250f661e183d888730f1c21c4433878e10ca218c3c7086111562af845488a7157c22944598abe1162188c39b06210c561cd8314862f0e6c18b44af879212ba1acc39906b10d4e1cc835286a30e641a84233842a08ca117c215045d08d610a8234896f0f2425b44b1879212c2116c2150459100e1e2840289cf1574273430f87360c3a189c39b06250db61cc836c85af086416b427b842e09ea202c3c5080910061e2840087fb0f141fe43ff878a0ffa21ac3c7086910de1e38436896b0f2425a43b3872e0eca1d8c3970761146e2ad851a8a2f156c28b45158ab6145228cc55b0a314ae61e392b88af715642bd53f5878a4ff29e2c32b27e94ede1e493b68b5316a49e2537583fa4dd2985c39b2615508e027889a8c77085431d542180a24b4aa0fc6630d45507607e941b80d208c2151c22d04661794151541980860f52a0bd38507a95056082922e9063249c41848c391ce230a428c92710a1504e331869ca82309bc1a8540f840203f2a06c6cf28170f5443c891aa0e3040c917506da0da41c2a04c203076d501e409891aa80b01a49fc8230a80717a42f0873487c3172c1f054018c7a190c2d553ff830a4bd214ec7bd053a07aa9fec0710bd610129fdc2190e8a1cfc16b53f98192031401743d587760f529fbc59b004608c29fac39b0dea04fc18953f38aa21f4c2b3502da0fe46bc0c9902ca2d3)) (q (ReplayFast.packedGroup 6 0x47c6ec95bd05ce0b743958dbb1b6a0d741b182c90b021a9c6d886e29bb356dc2c685c50b9a17246ea8dbd1bb213046e695cb082e572464055cb86ce20b443c8d6300824daaae4c4091b86571e26c95c580ce100aadecdb72b6e04746b183d91b7a13046e695ad05da1dfcade82531ba9570e04280a2ab7f17341ec55b7ab6a358c020881106cf358c02083672629568e1ef95a29b67204498a415f9ac6057c6ea824f1b6556c641589070d9956be1298db6ab03078c0ea816c82bf358c0af83678b8236f42d683d882bf358c0af8041262a20b4415885f2b5e377cadb95b12b0236c41b383891b7536c66b18041262a20a447f95bf1b76065c6e8877b1b6157062b68544ab7f1df46d8cdd91b6218e2ad8c8132b6156de3a995b72b03057cad795811bbd56f62e284c11b9a56ee39395b98d6e1b8aac0c5c50e4e1b8c35b8dcd09825602adbcd6302be010498a882d102656d409255b1ab6256d608281031b9a56b46da55af9ac6057c0209315105a204cad78db5020656c4ad9c4cb287236f2ad8cd6300820492ad7cd6302be56b449b8dccab5b0e641cd95ab82321b0c16b55a98c42192a0afc15f1a3d5696028889aab2705846404db18c2e564c6d8415fab46057cad255a791fe18caad2cdb31ac6092c6db52cf8006001413692cf0591568e6d98d63049a3202ad0c48101f9567e6dd83a11b655676163884b10260492acdc125280e1b3aaccc2a9153d565e33d8634ab2b15b42a6559387320e74307861504f602646e2559189a213646e183f38822175402c83f2ab1f13649d7558d89b2562e2ef8402ab131ac408384a0ab0f17341ef558580924b4aac1c4cb2b030f646de557f8d561b3aabec5c707bd55ee35b93bcaaf34b34aa6557787360e74abac065045950c632a9430aae712049ef557187221cec478556f8b321004255556d842e085415044ab8956139aa64c6c1299155ae39d8762aad315b424342d585aa046c35b82f2aa0700bc9fc9502aacf1734a1255658fc60824241857aaac71b9c38555618f461ecc34e555f84060ec2aaec1870e9e145a429c7c510a5556e05e80bf005d55660bc81772aaf01f403d802eaa1b517c1d7433b82e21cec19d539b86ee4e6a105c20b2a19555637e8316aaa71f142908568aaa31f4caa6554f87020edaaa6c1f508da15aaaa5c6ed02720c020cec52f03395526196952eaa8f473420591c0aa8b1b1c17a5543a3d2401c1269136aa5f081ca97554184a243a2a9fc5c107a951f61b0947caa7b54f412c824b226d54f6875825323d154eea9d953d21f209348cf553d84b6095486c553b9f363efc1278f68aa730deca6f5537aa5200baa9ad2c9005e0b34189553385a20d5257cc46b08be2be2a98c46515c15166a2c8566aa5f0dec1d8552d8296139aa95c6e70e1954a608b811303d5535e1bf94d6aa4f05ec1b881b6aa4b0e640bd81eaaa4714f42bd552182f60d5aa69c66d019a1162a2dc33d10af215c432437986f2534a306c1f728b513f639e84fc8c17182c2c6860ca9b705eca6d551f81920894152549b83ea526c07155118cda5442a8ec27f28821222a8dc29f03c20c5aa8cc4890af5545e39c8762a8630acc343485990b2066a429c56728621d823cfc8530f3d50ce3e29432aa2b4fe4152551387920f1c28a5511819a0a92a50c17b0375227ea50889eaa1f06040f5550d8fce15eaa85c7a10f4a1464a84c1db25cd541e49e819c90b3206c42c5505843a2522a3ec1710e7651f40ce550384e24baa27dc17309f552be0ed8518a5ab0a94481c1e10629194643f87fe86d70daca5745d38ffa200c47589030ca24b542e988f0a8830334a205501900a21eaa7fc281265153f63d88788a9f707fca5554f9809e0f82a7bc049285200baa7ac1db01f953ce02583daa8ab07dca2a54f1817a03eaa77c18706a953b67fb8f73047a3e22a75c8c711bd53a61d6819d29cf206c43554e5a93a0f52a39c7d928e5538e3eb8647265152bea58826f076e073c0e994aea9c304ac0db54df8fca4db2a6ec56d0f11536e137939a8fe321243f854ad82e252b2a6cc17702f200baa56c3612959535e1039372912305f40de480b90162242a6ac5f900ee4f8aa69c17b273553463d187ab0f11533e0518639100a2412a66c7d90e8a1e22a65c6f70f79532635e87bca98f07f4a62c7e5076d530e95c845aa98318ac13d54bf8e8614ec3c454bd904a4c52070c0b70caa0382a5dc26f2902076c9cd54b982e20d740ce54b786c61f1c1d654b583da52cc375c3610dd552ce29787c50ad152c613787a10f4a0d5c0ed9480a95f52043d68356a95b1cec19e54ab8fc615eaa54c1f70fa615aa970c55d25c152963e394a4a94f1f9435154a5875a1d8c48c8864911b223447154a3826204ac01754a19182135aa4fc04f07b55276417887aa9374b342b5549983c205b2a4bd2c9062952563a7851aa9271a7c14180f8a92319142d5548f815a02a4017548d8a9a14629c3c3e50dda04e426b46eb8e7605c41c8852f0f8a07c42a888dd11be215440c8919067a0cec0cd819d0ec61d849c380830c2e1aac081863511f620dc07f88eb04d60b1c375865911e1522e10080f4a91311c415d9454a90f04fc1895485809a02caa41c0bf01f951fe32a82b128fd520613792eaa8ff519c4898686a8fb1d8c49ec81d127913f60ba84fca8f7) (q (ReplayFast.packedGroup 6 0x8e47574cb7820232da757ce112b6e3abaaecc8792609575e3bd87270dc53abe0af82371a4e057c11b8eaf1c760b747034eaf82be08dc02295ad262a389426181051021399e75782dd1ccd38460af82371c214c3626186a92619399e11c8e66ab6f0584adb55cd82be0e741cb83a105262c92addc399073a5742adbc2db02be08e411d8c90ab5f1c24367559f87320e7431195d0a647185c99152e3a64a18d2967c0a30a524bba785c337259d33d666c959f19e93a9697184269d1f1adc9d34e178b8a4b42160c6a10c05057e0af839b073a4e7c1604dd18b3e09ea65bc10507320e6cad682d70d723c2a658c5c50efe56ea442c103020a35ccad68d9285870a3c142862304f50b066e882c1058616d42d98d7e85873a942e08d9e858337440af8e17058255dcae68cb68583057c6e88e1705820b0c44248f98b2e192a442c25304aa55dc64842c382be3744161957704aa1cac66142c3aaee23e416142c182be374470b82c111f2221264cc4171261321e1c4864a91f301141dd820d07320e6c1ce8255045a08bcabb8db32b5e00742cb8c8d04f61aac6439315104a1fb4475861b11f10b060af8dd11ac60b0464c8e8f082256da64fc105024932666b18409082e55dc64f48859ba222140af42c182be374470b82c107360e741298255045e55dc6d98c91198616342cc8c99191a0ba43718c750ef6040c65884c7245d57562e486e30b3e192aae4c399073641c608682d690830acca18884112913b2e0b18d769c2f35fc6cf8d631b0a102470b8d191d96366426390709d970b04765839b073a57546d585c92b91575670b8d191afe367c6b18d850812132c838c39b073a08bc2cc90709c2f367c0b18e1696cb0c6c5b255cf8c424d0aae4c77b2baa1b8aadac5c90ef61b8a838c399073648bc080810305ae35ca793c9070d9d3b2e6cf83311c2f35dcabb825d18f537ae27f84ae994b132c83848ed8d6e4eba160c2c11d4a35fc442d5770587095464c42c18586358c79386ab2b9e0b046c282551ac63b2c70b88ed194a185cacf8dea8583573c1608da504aa56d2160d5cf08121754355821307760e641cd839d2bae55dc63d8059007208b4117801d0b2e09ec6b38617058220846c588852b9210d2aebc6ab07320e6c1ce8255045a08bcabb88ed003a165c30b827b190d3c9e7938db31cb5574e43c89349e4f3c9c6d9c39907360e74aeb822c85870e641cd839d058636cc79395d32baf007c16b95d58b3208baae9c39b073a08b2793c39b073a35cc116806504aa3232780c27b050d36ce1cc839b1d4a367c7938e5b008a56b435c82d705c63c040808d53098236ca161c2c32b9f55dcae78cb6aba3023413d55cf9b3e57361268e30ab9706d414355c988760fc2adec083013d56ce07795a38ada123a161c2c32b4656ccadbd577193156cead995b5aaee32f2ad9ce172b653296abb8ca4ab6701146b1957711f2327c3f6840910e20f4a476ce17077656bc10988ed10fe23e66b1839b073a08b4117957700aa00742cb8c9f194a10d4204843b11f156be6b1839b073a17442ea823500ca327a70bc615008a358c98a882d105221e447f83d30c6a102470b55a3858655dc63d42c39ac60e641cd839d04aa08b41178d7f1b0a369402a801d0b2e174401c841704f6359c1608d8b086a10ec47c87ed10e224c2160c6170776084c1cc839b010e0f4c43888eb0fd60b0c1608b469c2f19ec70b559f87320e74ac9c62d013209ea6e8c15f1ba20e741cd858d045d56464098126a613186c2134ddf802e4b426eac597086937460af839b073a4b44009822c9b7b13d45764db1887603449844d6387360e7468fc5eb00e208d266ac62126791b362dd9315264a4bba0afc15f19aa36f21b3c01d0165057e3668dd106ce347c0af8d63098a36c26b1cd631b9b01142e08dc787ae371643d8dc3905e4c52366c3671a3e358c3668dc719aa36f42e08045262a20b443c83d3082a564a66ac36727fa347a640c825105a20a443e880311fe109c04f84690c691b361b38d1f19023754ad28dbd0d9a358c02285c1262a20b443c8dc307a6102cac946cd86ce347c66a8c811baa358cad28dbd008a170498a882b120e15b4ac784d90d4e1adc2788ddf0e0604cc3668db78ea615326dac4d9080536c66ef82e905d6567c6db4cd5990237543d881dd1b624e8c2218dc50a3633526d8c3671a3e32046ea95a51b7a177c2b68dcd1ac601142e09315104a22bc3d881dd003a36d428d84432b0636c424284bf0d2a377c17582869b6b33546e28443086536c61cc839b088610041fe801d003e1344219843509e6167c24f82d7020e36d266ac3671a3e358c2b693fd0a8a36f40c581b10b82011466a9315010a20b440180a299030d9c68f8d630b6a32046e683c127fa36f40229315105a21e46d884bf1bbe0ba4ad7558388861a926d8c3671a3e4a94ac94c819ac616d41b38d1f1b6207046de8045262a20b443c8c8107a536ee2ea83ec99030d9c68f8409082e370c640958f0b3257226d8c3671a3e358c2da859127fa36f40229315105a21e4ac78dc308120f4a1b3d5b71b62377c26584c31b7a37341b388250fda56cc6ea8dbb0b220f6ca798017190256449d34dd989fe4cf26ddd5b71b62560c6ef4db1ab6e36c46e884c71b7a1734ad14db1ab6a358c020815f06ce209441680ff1026) (ReplayFast.packedGroup 6 0x20ac48386d10d9e2c6c3ab870309a242ec20190a909e215b48588b1d881e2f4a58dc6a926322094416882b115e200c48384a1093a1b4400784f30ea61d5c99090bb216215b42a1481190224c6258bc6e10f092c3e37f952c954f163c2c684430802217e00e843490bb021430a92d9084d0b1608382c9058a4c52136c041066e040c136883b106e212441282c90b024c52411c4ff277908861d581910e19004600882211c210b1607f8824844308840088dcd058a31d2407c3890dc50b1626582c486cb136422c42c582be08dc11c8e3b05ce381a15fc1ef29d10a4e0b582f28447041c11142678b82011498a42238d62128a110c0110442057c11b8e0a844300442c181d503ba099c6758ce1199206dc02285c102064c54412882d105620a441780ff102621e442f88ff05da0bd411182c90d4e0884687872b0b9256d43718d030ea6065c1b2422181fe040c16486a70b120b1441b83bb02be083c1cc839d0526336467a92ef07a618d43a9872b0dc6163c2e2827b1a1202042fa87eb04422c72111c10307760e6c1ce8397066e336467a82bf024e13042638cfd1a061adc39595b51a1e4bbc1af8aa104462aba15fc33719ea336408183bb07360e741cb819706c20d7468192ef1a1e1dec5a98b2d04470afc0af820f07320e74111822110461fac307808104f5099e008858304ce3842149c10302be0cdc30b8b170589099e02285c105da0bd498a882d1052204c43c88ff04ce34b442e82930982131c7288e550d6e1cac40786e30ea61decad68e60901f17142e48e5b1cc2185c1e986350826105c40742939a5a057c1cc839d0e562c3c73085c9154e1dec37186b71ca238140828293024e2c6c1b08b40954f34b40af81d503ba0e7472a81bb032e2a9c1498e04961f0994af0485d808a170498a882d10f22c3c1eb4267808a170498a882911fe209407f88371b9a2d141338d252b3e56ec6ac860f0b1e167c69386392b2e1d4c6a987290dc5099e19b885d04d2099c2c4800f0591217642e815e968b01142e09315104a03fc41b815f02062c3c19b82c50592162458bc21f04d12c3e26380450b824c5441488ff105a21e4587959f2b76183c2c7859f162e1cac78a959f2b76163c2cb85c1008a0f4c5a286091e412d163dd87a90bde105c209869d197a56cc77a4b178c721d4c54f4b0f898e13042e08df11bea1adc3958b0f0dc61d4c3bd8dff0c72183c30a8dd91bdd2c3e0af85c5047a37e254fc72b0dc521761498d26907b01146e3480f991a19c4ad98e4c85fb1f3438683af032321b449640118b0635fc6678eaf1b5600447658d18802335f46bb8d7303aa077408e810300860bd40c8818b03760cc408f880f002223fc42e87530ef63694ace8d67066e0d92008d5d7153e36942dc804302060eec0af820f066e185c17e86e30b1a163c2e28d9f0bae2ab43588d931bb2362c043938d14b620f421d801100aa017c2008d84955b0b24426882285fb010c08182fc953f010c081959f0b92359c371833705fb1a9c35b82c91b26212c260959083231b1c0218d7d1aee57642608d930d6e1cac0c88d672b3e56ec6d2860f0b2e163c2dc86e30ea64c440b5860918f6105c6cf419182be0e641cd839d066e064454f821f1559064619b8d7702be0e641cd839d072e06445a28b0f162e2c7417e87cd02d61c3463d892d048221b41d74b459aee057c1cc839b072e0a4caf18b4516921f340b583af18f6219c12489250e25578e10f815eabb3040c6be815f07320e74aec8d67066e35b41498b1aabc318bc14355d9ab3e56ec6d2860f0b7257626d5c5831afe3abc6bb8ccf1ae636ac1728d1900860a0c6d295ddabba21ec49a55df8b7a010caee887b07ad577608189169b570b941738d19099636aaaebcd672b7657362c7859f0dc556b630b8638ab3b16e4add860f0c712d1e5598b4d06ba2d1a733c1030086567265bc5df2b8d221611f8d6c8b0756b473385831afe333c6c988851b560b8c16e82e11a3235dc6be8cb70982575cae68d66abb3010c1cc839707ae21ec43a881511fe049c31c836316e1575e0218399072e567cadd8da51ada183c1d083d710f621d440a88ff024e18e45b8c36116e15726aec891a9b3322e448bc8150249221673395ad1b26160c6678d7f097e2214ae48d1907320e6c16b81010086245c3908124922f21dc9824885ab5a364c25f86a90b3e56ec6b389171b4a2214aeb86d1122a22bc25184f3267a362c043861b1b31575ead68d93097e167cadd8d6702be0e641ce8d6d05060a4c6be95d706be2c6aaebc39d072e2c92442d5ad110a346416d82df1aee35f42cf95bb1ace364c25f95cdab9a35b26ccc8372b76359c0af8d9904d5245e2cf95bb1ace185cad68d93097e1aa4aeb8d1905be35f43ac86d1122e23fc9b255d7ab5a364c25f86a92bb2246c36887591afa0b646bb8eaf9ada08fc0af4d99852635b22c1ce670b0616f46bf45839cce56b41cc839b1afe36ac35c82d705c604046c98d190982010c2d985b90b5a16042c1815f041e0e641cd86b905ae007c1708d7d1b3e333c6d2959f1ace366440688af0942128c26884f319aa362c04387eb00be562c6c24d99824e065caeb8d989ccf057c75785c10b7e399aaedc38705ed56de00b8025016534ce1eb930f0c6931d6adb8d3302be05ac11d8c74ab6f08e40af4eaf82be)))) (q (q (ReplayFast.packedGroup 6 0x3b84789809b0aba075c0ef855b25a2508400b8d57037212c40ca8dbd1e091ff63bd87fc90033c9479588011e263bcc6be8f051dea3aa425f8da30b7e00f46e283d69deb172c0e04dc5807a16fc6e24ef381363b2e2ac81d703be156c2a28d0f036d3abe2ae855b0996130c7548f0507c2395600b84b090033cac1e08ee1010a3b2c7578d57032a028c40087211ca93b2e01d8d571d5f0f047958d7d1e0a398625d8ee10f5e19da72ac03b032a132409443c187823c1471ac55d0ab6157c2198431004a37f62cf84b6922f245c43d43c18ab6157c1e093531a190f066ff8d250136368c1e0828c9b871d4c792818b299d1ff62ac855b0a850f066e18d570266349479285bb1bfe37f4041861707821ff44028837120a09ac31a82ad1c6937fe2ad855f013218b421c43c1807a370c6ab8d251e4a56f41e093fd1d510f061e085590ab637fc25c84bf1cc23c4a6ffc0830c2e4e3c438883704d60aac71a4dc39b8634947924dc39caa370c6ff8ea89b8700ec08283c10982370c9c74e619e56396e3bf85489cab0654789818b1ca315642ad85449c9b15642ad8e058ea615226ffc55b0abe10cc21880150b1e4b426fcc9250e21369615d8da49beb15742ad8d329be3501c3684dc3a70a04826cccd990ab6157460a8559182e370c3238c1d0a42150c7894def8d3a07a40eb85cb07be509407a4dc38f721e9c34e4db1a8423aa26ccc5590aba305c6e1855d0abe36642ac855f1b61371e26584c11e5635cc7824dc38aba30626d8c4851de536ae1c687889b4b1f4432981f308d2364e6c983ae9b3311942358be29b27513c4344d8b87fe0ff46c2c0130b1a4b42672c55d0ab6040408281031a02339436184b69afb15742ad8d589ae71adc9db4d67836e15126acc10f0961354e6808ce51a670f249ac4d2d8366151a692c55b0abe346631084309a1f15642ad87810a85342603383fe8ecb1f143b24d038e9e061c1ab4cfd8c2a16e46994cc984060ccc9a04cc380e251b257cc37327592b6657c953115b133063eb9326990354a49d34b459b8622e241fc5e116592046042861519011c7e30d80830852227441f880504d60aac04f46778922147433b46af831a0f62356c7430a2519de28984f5181519ce06b8a8087cf188421a42238b2e08c20e6c62d086d0636027804b00a200c400a8013079612442c685ad0b1e17342e585c7044620442618105168a33248059383272233147a28cc12632209441688290fda21f4409880311fe1c7c2c485870d5a125435783e71ff215b433b8ff1086a110c21d8feb07ea017402d811f0316063c0c6854d039a1d4c339471fa63220a447f8825115e041438f8ff907d23fc421b843509e61294268840329a608f41188f908e3f4c6441488ff105a200c4098825115e21f46618cc7020a15b433b8ff1086e10d4282844509e6129426884f1023e062c2a687d50f7a1c7c1298fc299eb0e341474cc99022130c5a28cc919d7096c8764ce181aa03e453c4cd98ce2333e2b68484999320442618255168932f6338848e8cef185463a8b491b6218d2339c6330cee19cc47a4b5385120a3c1b7827a968b44e45a290089693021404f47318e621ef25a2c24d23d5204640890631eba0934840481190223d1c1278f48963b05a40ab81ea9023095412d9052901b150c0be854c8d97150c2a685f382fa146a1f4c61507cf19e431a42238062005400983e707d2088c2f98255201917ce2f9825520c917ce2d6858d0782203412a906720ba1aa45a290590802100c553843b09a2416c30a8c7517a627f444c87f7120e22d4410849d0be613cc27a86cb182241843a984e90a8512863ab85328447163c2d68f5f1e8e3d8479886a926322094416882b115e200c48386d10d9e4cd43a987570e123d3c7ad8f4d05b23d2c11184f3086e152c7aa818b2b850fa62c785ad0b1a00c400a8013020a20443548b1d126e3dec79983e9117222bc40a89151ef61aa498086d12636062c3a98f770a9a15b42b78f730cf22f4c607840d0d363dbc330840087d30f0425084a309a213cc20184371ede3dc42ea80850c2a2f4c4fe83e928212c7658e82550d5204142d6858d101a2d4c40988b72602062c0ca8b45169132362ea841100b20fc263ac0850c2a109a5a9c91b0d521b3c2fd8bd29693128425184d109e6100c88895c122252d162088bd2965b0c0c1194b1d84b6095480b481190223d1412a902096370b641474811902244ec12a900a902300c458d8f7d020a204258dc58d0062004c12a880d224e04145e98411222e1004221843b223e021430a8427122e2272406c41917a50f9e2d6858d00262c6c1f392a32272413c082803110210f9e2c7858d0062005400983e7226e401c826820d165a1aa40828031002a004c25084a309a213cc201843724fa4a2c02c808510190f9e35481050b1e16b42c683c1163a40647a1820d1682128425184d109e6100c21b903f208213d48248bd3081e0f9c822856d09e21c0c30a8f270b152d061068b2d917220bc48f480d841a04141e087eb101a049258ec9371ef21aa40828b2d094222e44578815122a4c04368931b03161d4c898854d0ada15c489280d5163a2a0488a80f708012cb649b86a9020a0f042688403222a01645e989fd07ce366425184f3086e4474042861528212c6e85f90c120c63d7480a86a92632) (q (ReplayFast.packedGroup 6 0x34746958120806735346998d30801306c47284007800e34940038dff01360a22003c121000e093c1f5809d000e200401e81210b6a387c71c93190c2a02144fe4007813a18e401f8033000e3bd40b08c9c800f36a46be803302421ee43d3869d1b2e001c63f95850929001e2d7803f0012000c003855d1d2e385433b86150cf6565c47d887d11d610a424c84971879280e3c08548920b10f46ab463987d6027431c8da910031ff424a4639813a0fac31c862f013636bc400828e8c730fac04e8d8f024216bc2ac855b0c2a280c40289050c724d94acb87531a5a3832501c0850ab2156c051818b0a8906ce0d9854493fb15642ad882d1052200c47f80a30c7220860c58e048fd716cc3f54801836615642ad8e5a8fef1ba447847eb87a61c1e20b840908263aec7308caa8c33175c2ea849b9aca4fd46c4442183ee1f4ca1583ae813b0fac6a284210c321c1c69e803f024216cc20483d310ea23fc43d8805010a026c2ac855b0abe15142a18ecb03161d4c6ae809d0c2a126c318470790021862382c5590ab636c46b346198242352421e840d0abe2f42210c1210abe157430c43eb82420fac3f58d511a8a1fdc21046199a824fd47308d23049231e2210cd611aa234f404d81d703be06e42108d611aa234f42628da28843208426285b1007e0f5c43b890710e21fb41df8c590aba153c2ad84f509ee35341e493591a62084c355957f0e0a1c1c4758619084223d446189fd09a61354204805d07e127f62ac855d0abe30d42918af6904315742af85d70baa348c9fa8d408fef15742ad855f1de6353427a87f71a8230545ff83e517ad1fde2ae855f1b151fae1f584948e3f119c05c949a8cef15742af85d70baa37049fa8e928be3360c2e9c24f1c2913e66be8efe89370344338848a892b1e9c3da8f1487d7048457d94211d5e19dc751803f024216cc6b98eff010a0efc2ae855b0abe12546048c0b17f627f41eb84990936108443887eb11d601541f58dee892b00fc09085b31ae63bfc04287b90f4e15642ae871f1e32125427c8493092e305c50185d30d3a30622e9c61518d20efc2ac854f0abe19c433c87cf0cf63bbc2b1848b11ba238c068890d0ba62d2224ac6150b660efc2ae855b14123054214849510fa1fdc43888fb10420f4c2f886348e3f35cc77f86c7013618bc6108dc70e3e36726e3c5590aba075c0ef84f90926305c60e87c50ebe24ec47293cb27e62bac5d5838103791c7e04d855d0ab6305461184951b8e09fc6fb871f1c5d371e0eb81df0ab606f47448aed06c20b141718e58984335cc77f81e90ab2075c2ad855f0c8e397c2498c1f17fe371c6104e5f83d215642ae81d70abe305c5fe8c191b8f1194777816101ea122a33bceaf0f5e3a7c2d986771cbe371a6f8c5590ab6149c6f84e5f9ae600fc2d980850ab2156c0b08caf082e0f4c43d88051dba37c40514dc79ae6026c6e38e5f1e1119de25c86769d3f35cc04d87af0ab2075c0ef855b1d3e13d433b8c1f0a5614b46118aed071a06f276ec0851ae613d42938e9f0b6600fc051880510f60f4c20b8161195d3abe6b9809b1db23b7474b84b91d5e3b9472fc55903ae077c2ad8c0b181a14842918c131cbe2ba2757cd731db23b7474b84b90f5e1e9c2ac855b0c5e302c60685210a46304c6d58ae89cbf1df40de4afb9ae6026c0eb81df0ab635446a281b91a9a13d472f8afb097234f4754d5871d5d397e6a28d511ae6353427a87af0cee15642ad8df18a5a307a695c24f1a55371e01f83d710e221ec43a887d100a23fc6e34def8ba24d7c7624dc7810a18542148085259d370e2ad855f26a523ce49288f29acf559c2ac81d703be156ca108d669b631dfc2a14d5780be17641f84d0d8d5237c49804cbb81de121a621c04f07c23c82400c7b90f4e15642af84871bde12121e0d3cd0e2104861e08ee1100218546218ea902423c4c65d8f0509ea12e46868d571e561aa4251800f000a10a46ccc8931269355e65d8f05024236c2686c615116622d444b88770852000c49a4cbb82423c4c4008c431d5215742ad83c926b2397c6be8d570086131caee41219002310c754862f1b321ebc3d385590ab6150c2a2818b197634340d881b51aae1e140218dc71ae624d46058f0510f6126c40a81209977156c2ac85450a8620046218ea90b720f0477086150c5e021401f8dc298870f0477088010c2a18bc2ac855b1d923cac2db8c431e42343404294f30a86151465d80331b853c863d787a70ab2156c2a18545036a1e1278ac1630e6a4f62621cef31e0a3b2479588010c5e0f0477087af0f4e156c7898783097613d43ab8c429de7156c2ae84b1276e16446ef4ec98b9a0f7ca108eafa7821cac9ec4e618aba157c6844dc58fe621da400c8011a1a3c942ae855b1b8a3c141e493591afa12c49db8d731cbe355c00b8101003e166435385911e564d7c7648e611e2613246cc855f25a23aa42de922f07ca2fea730c5590ab653e475785430a8a3aa43a9818b0b7a1b44a0388da9b8b20046868f250ab2156c6e28f2b0d52398478994f90a8615147548753031606c42de84bf1aae010c6f881289cc3371479583c11cc1371679287fd1b633c4c1e08ee109ea368c25e84b91b62355a6d1c55b1815200679283c11dc2156c40087fd1e26368c7548d731e0a36f627a84b91815368e3fe85c90782) (ReplayFast.packedGroup 6 0x10248fd4d8b9b16498c206924aa96f52dca5c441d8bf61072a5cd125046e45d2a0ed479283952de1278243219952ce12d8241049a4342a4dc53f28dd52263308486a8ff1f2c2b5546d804a007c067545382960c5aa27c37d298d50161969404a88f04e426a534ba696159a3cfc2d705e50e4e1c986ed0f3e552a44fc7c50a56159a220c89f088150ae2978363203150860b58734a80f0c7405253f59b1649529e0d10b049a3f629c1d38304b6093c7b9539183b20c5a9c7c5190a2606049d35383a24a09347fb486f8fa6514c43749239232248a9b1c7cf0ac51a063e48680a6bf14ec28c53598ada1e1a9abc1cb08814cae20b841122054c9e22f900ca64301141eb5311869207aa980c11503d54be62ec83f4a5df061c0bf84b4a5b3052c18a527da00e4984205927ca59f569c41452c58b8a0bda952d2f92a954a8e197900aa51707bc1b18940a4df54a425a4b178f5a1e9458b524989963732920c40101920a7a893d11300e219b46e3511f84b208fc868511d80da08ca88bc257047e3d8a889c071046144167b182431ef10c1e036830692433dcc4909104a2233fac80484091fb942fe03784e10805419684f8d672181417624280fca0b70b842e7463b8c7607aa031c06500c60c5a82cc4ef09092236877888d1ed1413ea80891e860f0c1c119504d889201c4200492188164442446c40b21e1213e446856a860300d47b641c3924224b4427886d0602070c1d55045875637e66fc8866a01b07dc806504183c203d2810c411082e492280cd3f3266e21ba806c7d328c621ba805c20726813ff60b082f687830f042b540a58dd21c42050c0a5000602827f8c06727453f9e3368cce8d031a043888fe1924a242a7e9c0c1053d3f3e471890d0d013e46399860a9ee3073c0ed80f49ebf07ec0db4f5b888a4d0a7aac06708013c9630a8f249e9b049c00780a29e9707ec07a4f45820623aa596c5910b1a0c0c596801f05ad1e3610a878c9a1b130c68642c58d620b12795cd7319013c9eab6950281c30acc0704f258b724c42790c5b12b5d159628f85648baf010c2eb48418caa21020cec1f103393c663e8947e9e2b55dc9ab47058b661c12660c39919813c4e01f83d69e0b16e497743e98b5e0fa277ac1f529113bce293944687d717041f54c43aace310a255c6f709550cee1b0833a9dc30ddca6d4edd83fe548a75dc1ef296d3abe0f894b2923f0eec9c7484587764a92108c21110890836106891e90df1f4c4374ea9818655ca484c7db12113a7e2ad92c493bf073c0ed80fa9303277c74f89c706ba260274fc35f06c625a24efc9b513be0d844b54c998b66326241ec5c1098e20f2744d53b049609647bc4e5f89fe10da72dc5c50e4e4f5a72cc5db0bba1ef2728c1fd2a9d38e61378d029c3714f4a7d4e0d811a02249754e09804a005c07881ad016538160be85169c07166c2c986029bef37dc20c840d1fc537de93a840f1ff937be03783fe9bdb07640e881b89bbf007c0a2956e9b8f178c2004dc180d607aa6dccdb9150e118c6004db988da117c53f4db19b6211b42358a889b632a1c2378c249b13095c12e95409acf131426590ba9acb36c46b28d890822359a6b2cdb11aca3f4c2068fd89b6336e46c48db11acd36e66b28fce9b63362420c92409b470c941174d679ace494a6c4c4151b11362e6c58409080e4a5a6c5d27f082649c26c4c417081649ba6b3c419081e491a6b2cd651fee10247f04d658826101c7f34d3d882e102c8b74d3182be08ec11b8c889a5b157c06181ea9a57234c4594d0f8cca16aa664c57b039e074c28c87ad25cd32ae3e9932a99471ae43714c85812e141c21b4c6984024b6caab8c598ab6543a61ec7e119913086104848301f52ffe3a282cb06e60d540ec830e8acb4b0ca758564969307c40cd4afb83de52e257bc7cb2a55282621e8c0293fb3b9c6ff8e0291d71aac1634705881250622f8c5590abe32ea2e9c70511d6174c08e8ea90be1174e2f7809d02c6174a475c25304ba360cac38c7e8e0b35cc38288eb04b238a2475c7051ae639d4475825b02d632ba475cd731c511c162f7870502c6027408285ef02c602740218497081216cc1de891707a91c162e9825304b235c22e9ce09049e35ea24dc20d123e4d8c42243bd877a1c1424d85d311d6095464e48eb9ae6130412a8cae8ba70ef46b987050ba613040b582531ce9174e382849b02d6094c73543bd8e0a126c2e987050b6a083424d811d092e0ef424a855d0ab6157c26584c71d663c7c6f183c926b212c49db8e650202009400f85990d4e167c21c8ee711d60b1c17c823291d721242c586151e5e343c17a470589361c146c184cb1b5d1c163828d731b2d1c1624d84c11b05126e24d8591276e17344fe94f30e09126e1ef855d0ab623ac24d8705941232bc2618705198d282608e82551b2e130c7548dae91d723ac08e8ea913fb27f478f84c31dfd27f626484bd1e1d23ae2ae855b0937377c2584499836e1e142a34497892e15742af849a892f125c12a8498900356f46f6467ba62a20b4409811e892f398424b46778bf61b3a2ebc4c107ad125e6c4824f1c3512562ea85d7092e05ac24c8255092918e60b1809c8c3306c42a244978bae175424b8253092912662ae855f19464fd464244978aba157c73793f51b7112562ae855f0c310fae02283d2813b))) (q (ReplayFast.packedGroup 6 0x442c84f924f23e24614b41c61b2d05551eaa38fab1f4210247cf5547aa8e104420b91b6ac7b0cc4b3155f58f5a1e943c3856d2be941362f1904d1fa619baafac7ad0f4a1e1c29d94f9041218743dd87b929ea567c39780fd2bea34b4b0b95b32c3e02fc3378dc7276a5774056948f2c7a575c096832329d158f6087963d05e95a9e278814109cd5a9633083c51b8e0084b5056a386422e62b50c7ad0f4a1e1458b86d927a959eeb3d84f09427283c2358a12ad3f0d7499956978cca4cf4b0a54edad2e53b2b4ed1fb1f72105c90a4b0795ae2f6c5ee8b9903de17dc5835537a59654dab4dc5fb0bf230aaa74cb5517a653a45975699a13e10547ae5697ad2e092412a90ccad2f449411d9174a46b48d47e68fc508263f2291ad2350832105c9135235a45a105491a530184324c02b4ac04309964eea02bc05900ae452ab49c6c32c795a460208f50accf0854b33568f8b724992b46c40b238d5a2e8c9919508163e6ab44c35d13855a1e33c8bdaad0b5a14b3491c1080e4732b42d1bb238e10248eb5683810e09b2b40cbb1175e11ac5cc567f8a46302ab3ec1ef266559ee3dd92e10a06533ab3cd207082610348fc470f8f9a1c3c1d756778f761ee4b3ad529096159ce2fa8688a4df1eec3dc926ea16b42d425f909cace30f948ca566f8fa20ebab36c46517a11a1e3e88686acd71eb43d29358a72b4e5483e5669881a104c8db5463a8c64cc281fc40b207d599e2f285aaaccb07dca32c7d328c91a0e3e88682acc71e943d98b938dba1cd2583c7d10d06244ca3044d38dce134a55fcb0706be0d8c55f4b0797260d74583566184de05ec1ba835685a70e2413782d327b5597e04d8284acbb0b5c17a565b84de0dbc14356598cd6595c36c9646ac830e243d687a50f12595c1e49640acaf0e249c4c7ad0f4a1e1497c86d927252e5e757938929592c360c0948c95872c341af836315852c36586835d172d58c6b1882f6a67f0e3499f56558c4a111421840918f761ee4313827b109e02440f548538d9214ac42956538c8e58a2387c1910e1d594610b8284a8df14f4a3756278f9a589ab27c047016554ae0c8952aac9b1874325564b86de0d5aa3fc1f528fd59260fb856aac8f1874b22c6490b55590e48c875ea6034c0401756418a361512b1fc7ad2c12191c97c93d4ac7b046425a563b8a761e0a7e1cfc308164812b1cd25524e2102c7fc56379b7229e2b1ac133276158ceb178286ac630dbc3cf54e7870e04cc17b43ab95f6539c1d553338dd20c7482252f987122c5a5e1c47117612d0e02f92f8878307d43e5846d07812cce0e7857a964f1eec3d687b90f4a1ecc1c482870f0a085c36c8d0f0217189c0854a9987f201ca539c7ad0f4a4cca531d631166529765368a5d14f90abe1578a7314c50abe54c82b3055e2f0a54ccb2705762d0a539ca7305622a6252ec2b114b958c615d82b3164158be04680b2ac5b006401380b286cf004c1b34b3396660abc5d054e1870e5382affca112bfe27eaa67c7ad0f66533ab15c0e72602523ab14c389051d589e3e08bc896330d7458c56258ef65752b11c5c90c95588636c82cf05dd4c063dd87b902224c026d5c7ad0f4a36aa9f2c387051d292e3dd87b92c1e4f94427c0952c1d106e427841a932f292c4ee82b1132d587e2ce85a30cdd0eae3e683aaac2f0f14b0b561d959e2dcc1b08bc8ac33586457a961b86be2aeab0cd42b06ba2e2255cc35f15715816b028b98a5ef178c20242ff8dd2029497b82feac2f0f1cacb961581861152822c7cd20892c563738b14ac2702fc03956118f5a09f41aa960eaa671eb414395332c1f189c13d560d9a5a1212abfc5c52afd582e0fd80af01e958062f183fca08307448204bcd8b1a58025bacbcd15a20d845ba560987121b648b6559f83a2567ab03c217051158165ed82b1165d580e2e1957eac03163c33755ff88be278aa9bc7bb0f721ecc03984e7079254daacbc59b2b2d57f63d687a5199e1e1aafdc6250869497e92f92a1081249eaafcc5f5200649e4205925cabef030c24255f58f761ee4af9c08b011207aa9abc06b0801135e37383e526ae135aaf8c2431ec557be35b8512abdb14b480c55d7a58e575c01755eb8dce55c2af4c16703d556ee2ab95baa9eb073ca7a55e785962be40ec8312abcb2ebc5d3845f173156760e8959c903f148c0b9881ea69714bc9a5819caa37085c10a82192a35578e7c4824d21994fd62ed86069b17362c9fa55dd81f253e46b255d9865a0ee2aebc12d02d954b6191952cab8707d4233856aab8307bc1b18941032255baaddc6e90f821b24ab855b38b32167c33755af86fa4de2a77c2d329dd569e1898311028e08c2acfc1e101f956760f080fa927b14c449e55978b4219baac8c21504320c429e6d3cd0e1d55c6ab8873b06c25616499876090b314c419d836102e22162abfc5db0c05343e3348d0eaae70b4c1aa556f8f821b243864dab8a8236aaaa7c17b15f155061678312aa630c8ca43552d859e521a3c7d1150816442a389c217042a3f4a387c7130f1e1c3a744ce8904ae54eaa91c17d0371543e3648760aa07522434f54eb819e07aa528c1f114a153a610f906ca9b72f7c22f8c06a99f146c0ec84e6888302ec09c8440927b1d8449e819a86731cec19c444187ca1bb422054c79a7a45aaa5cc24f046e3e32903d215240e) (q (ReplayFast.packedGroup 6 0x8f48795597841215ea8afd15f243e08f487b553781de1a7aa99c16b00ad52de130883110cd2e165d88b8506ba2bc251eca37147a124c51753c98c4a10c27f9d4b71fe54ab69e492ad08be300aa72c11503110b4e1699392a967019c6e3540ba1c650548dd53c9a55a309259dc2a916754e562e583dea2cb178c2278f54a26f01948f850c18a66234e4698874949756745258284a0f34a7c26090c0a0bf417c83c9066a0bf12fc265905ea20348f48b2823d22011b4e2de80430996502c3694f839f064e549e440f781ee46c2869d0d3210a131483b50d38992131c8e24b3f85520adc59f4ff3a1c6475c11e914e81ef436c11e914680af015c07b8bcd2c5137de6fb928f24da10447f94f638d2203e25e6c68f01f123f61c4916c8217229447e863681ef015c89b820925f203dcad9961f2b2e434c0858bcd27ea3d8a9ffd38f07ce00949d393fe82171794b23810a8d032ac45718ae10dd217dc34050d380ae44dc07b838929ca57f416e838900ae434c14240f7841211fc07b513780ae08043dd9136a5f3030407a517986ba2e0a799cf332966095411d917882171eb43d283890f0a1b6497c938923e25184036810aa7130e249c454618bca08ba085c7bb0f721e943d99591062a343c2f2810b051944164e2835d12fd2c1e8828b06a2f73f4c2d49392a26f03e47b890412c191a1e343966e9f9f1f3c7e78568a1a7015c8208f7115f2080407a80c1149540ceaa190079f5a09548754f8f9f1e45ec89b823b200d3e3e8198f7b047a3e3a819c25521a53d0e34394609e6f3cdc20b90329e7b3cf42048f42925f24bc7bb54ed882e102c93f4913acda2f6a343c9130d0d4c260439308a93b52741334f67898a12e48004f339f163ddc11e9002925f3df47b68f331e8e24bc7b34c818f761ee464054e580ae03e2a6ec20706fe0ed2a5cc4c51b99504602f9410a96744c412490cea85b4b1c9ee5105a96652e4882541584ce170402294e4a73716f4a0a50d3a1a6092489b508ba112424425f908a9eff09447bf522f820a1304917526f84ce52741f54b278bca0e24143829b27ee2c9a8b1c2f706060bd23fcc4bf277501e601b80790ff24c52868c5bf23d93d8e8688f8d1ef23d8c1238f689f1b458c12982391f19458e8b18fbea1a349bc12e824504a243429c4c713271149be93090c5049243e2930c2550476458291fc5b90b6644da90ec5b50b76170493051f18bca08c28f7d1ed0996420a8b1c23d1f01445632492f8a18f431c26584c12439431e90284c323f93d668638f511eb212fc7b050c7a18e132c2609000a18f3f742618fd4a0f31304897504d8cf23eb2583d04d1f562c1c7b2504da09a50b4861504d84aa08ec8a94fe79f56094c7b24f839f064f227ecd07920fe41dc6de907c9f07130c26591bc960f095411e8f7e93b71aa43684997932e3f347b5823d1f05265e4cb90ff0492431a4cbc23b04aa458a4b6d10720ae130c887405780ae25b44cb85db0f5a0e2497c916d13971b7430449b7939646ec4db8f9e9397272c4db84071f41272eb468fa4936f103c20a91b6932f015c4b685db25f2181a4b6c96d0cba015c34f8f5b01e203a424187ad0f4a0e24057916d0f125a9436e8b0692db015c4b689db0f5a1e94a6b83890f123f9c3d687a507121e2497c8987199e19a4593496d80ae276c07889cb01d2265ca6b87ad0f4a0e2497c80af0f0a1b6436e89b712da12124dbc05713b61eb43d289b693e717dc38749dba9ea015c4ed80a9015e57ec4f987130e5e59024f9c9f313b6587cb0b80a900ae4be41c4959f29ea1eec3d687b90f4a2c9ca9993b52c26523a4edc0570cda19a4b0b89da93e7015c1e285e313e6371c01092f92cae2c9a4f9c5e3078a015c33689dba5f22c9a4cbc057132e272ca4f954693971eb43d28449090a26de1c494dc932f527c56c40578c8e26541c48056932b176c337c5c30c0d015e30e94d70f5a1e9402b866f01d203c42428f5b0cda112432480af284a26dc4c3904d0f0e1b6436e8d0f132e26544f982b71395265610a85fb1d1252cc1748fd8930f26544ed82ad130d265615b82a9132926de32494d70f5a1e94aa3904d0f0e1b6436e896d8f761ecc27896a725c20f2493781871a1e26dc4f389ef139645a44b6504dac7a2c1eb3d854495b32b647d291d7082e46ea56ccad9082610647cf4ad99f5610548e0466fa9ea015c14080ad015202bc9cd82012b3e53d430e862f29ae1eec3d687b90f4a193407e8d2d017e03041f38dc72c2e587c33795dd005e4ed482687870dba5814a76968117b22de456c835d160d41363bd85450a36043c08c82f49fc7567ca7a80fd1a5a4d5a02bc61d0f5a1e9410495f50dc21dec36c857b050202b405480e91eb611fc8268057271e144c1e496671fa6587ca9b405785021ecc93780570e263f4c9c985a9064604fca4382e327b9015e05480ad050253e430e80d10f761eb43dc87a52b2e587c33793b5258e01cca47930102123f8c02b94b31fb2093caf84057a22a015c3fdcfa91eca3e7c41e8f4880af015c86480390b6601e43fd887b07aa09549d55115a3a247048f18dbd23bd3f8eaa391151fb23f8c7f2c24f1ed93f8e2048fdf1fc636f47f24fd99ef2400c7ec883d1eb9445688a8411082e48fc8f79097244a440cb419180a22b47c42059279222a20f485451f1a45a) (ReplayFast.packedGroup 6 0x153c2aa855117ae2f645ea85010a7615bc26d964d0f795ca60428424ae4f5c246af97212e4a3c340218c7126d60f4c79685b31e52154c2a785550aa22f5c5ec8bd50a0215bc27484db2606298ab92c04309820f44b91d4372e395c86b848d5f2e423ac402184150826101c6628f291da2177cae284d91e1a1304b8e88b510ee0f5c2e08dacae4353cc662841928723ca2b8fc1950a695c762a98555020a127ab8dc4252e3321f4468571788e619fc71e5709ae124ff47585715821e00bab89c67d1c795c465ed8bd117b21f8c9d9570f80b20fbab84cdad02c23314b84970b2e1b155c2a883eb2dc211d2b74c5570aa25ba2b85c0d91c795c2620c84151e52569475857078fb60ecab82c61508515c0e3e7856890df07dc4375637ac6e2f642338bd0ae03564c97356ff87361bd43de54918c7e52420e6c09903995bf60a08c69281d5bee24080c125f64cae03896faa55318042ff85aaa3031f8c330857b03a611627c9d2a904693de68c0918508223e4a3c7cf7926561e3ab7dc5eb08013de67bc8f6d08123dbab7cc5970b1e182231dc63b25f55bde00e80c504664beab7ac6a52dd610d2b79c6bf0d761ef2b78c6f70f7a1afc27351078976441ab77c4c52ddb12fc8945061898a132c83056eb818a4baab74c3eb2dc211cab73cbd317f60f9460456e5a746177c9ab807125f55b8e2f08232a57b1f0439d94ad257a1d8223dc47b2dc3229c43a56df8d6a1acc3de56dda8ea0f642e39412aa5707cc3e6952b075d5b0e3ee9328a87f02eca1f54ffa8ae1f8c24194ff2d855b6e323869ea8c71f440fb846b28c51bbe37886ef0b5559163209644a0df1f5436e906ea8031f74a0086ef0daa1cd2a86c1f32a194f8e0f980b90fa2194c23493e2adb308243f39340adaf0cac9b8550daa1a038ab37c2bb2cdd5b5623e86612da71f8c35156d1865e0ecab64c7cf2d915b3e217845aad9b1f2423896c911c2238c492890d0e165b2e3cc8688ad9307d4238856aad8f009c21b56c581360042272c4e500de100a256c4ad0a355b0e0608c20acaf195405b94d4abe357c4b2b8253048e430ab60c3fd2c02483e2f387bc94c739643014a5d94c629727e1cfc3241d5afe66182a50cda5802b5ec13102560e749fc81eb02f2528ab5dd56d005e4fe403282a4a2c308dc1259160ad73085415356b78032008403f56b5870e04cc0df5505a69e54127f0c5f50caa3f84ab156738f9259cab57c52509264a6a485c6530f9217d4344890b12222304b5756b3827e05b2b58d0a524e6131c921470f83e61c3a16ac5a505a95abe45084d685ab169c16a802ead5b1adc25756aba3764754263907aad53166430156a58bea1c4283cd07924c55a3e2cc9356a1a7434c8df91e7099641fab46c4c723795a0e5f08bed14f62fac5cd85f71b4959ee03f806100ce1162af8d19f2be243627f0cfe10d1159e6201806b25cd59b6033807eacc746fc20b8fa8acb3477c8e084c1210137e66fc83aeac8346fc8ee84c120fd58763148430ac2f1eb43d0869cabfb574414355e781360a2aad9c6dd2a670e243c554dd8f9a4ffe0fb9462a7131eb43d086a0a2f718042ff93488ba7174c09041298fba1a8a091c129000a048a7afc5df0c0d355e4068f5f0a9932060ca819920e92c2e1af8b0a957f2afcb0e4b2789965052525d1e3239610248df40a18bf21a1202bc057071202841474651a58e31a202bc05701de02a41c489cb014254dc073953300fa01ec10081610ca2585c98082ec8ca354cc05080570712272ca9b81550ca208043dd87b901ce07ac05480af0f4a1eb43c286d90f12598c88a87b30e264e248bd802d2cda09bc29d81888ca344543d98b2726e1028602b8a4b01d603bc22e911500fa4b4432086470c5e54cc1c489cb2cc60804a6e87ad0f660584af3913726e2028423f84eb0ada56cc64093ff08622d8c32846819fc21c2a328c1bf0c9a1944b4d92112402486c6de921e8ca358148c890732046064c34040a1aa661ecc02b95e7226e4dc41c489cb2cc653745b18a4b0c8e1214334843b2a66015caf3913704021eec3dc80eb02aa07ac0b0838901de594403d963d222a01f49688641139653743d687a501a20284b33898718d255642d586d90a8a1e1a050d605232241cc8119145232a064c6ab86510141579e10087bb0f72015c52580eb02aa07ac0b0838901de594432391152a661eb43d9866d199e1214afe81bf09d61b64b2c93ff005200b40c495e704de45ea903d2072cf24804203920aa2eb08fc12c9174a61b16dc986537d8a3e4df291fc5c1247d58ae317968eac4f1f2cb13535f8e864d7ab04c73f2c11580e3469602aa831be4aa054ef8e9e53ba6efc6f71bbd587e37c952ca9371d0ca4d52d98dfe4b62889c5eb22253d6e3128f5a895705142554aad84262ab2a6ac46f29a9292e02b81612a660e244e596630f4a1eccb2082f72c3e0864b3696590402015c03d82192c5601f41c48a4b01f60b44aad566d87920f14b5349cb8f5a1e942ed899513961e12b33d19f232610248ca4b6396c6599c5d94b6386360c845b15667863e2d324e5c6e11395595e8a9823921d1449eb2b831f06422d2a2f2c5e5224d595e5ad831b1745591eb4d8bd2ac83565cafac1612be958f62248dc6ac3f0bb43be82f2932b1a344ca55f58f021dec17b55f1847a4512aeed21522ba))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c025971784aa31cab89c5cb049e5bbc71b570b88a24d5ab77c5570aa219e423988ad260f20bc98c4d1588ea171c2e58f2308ba1a7c719867d17b533169b38c9a98df0a0c740447598de11d46c085c3260e3a9a23ad6ef18de0fb466285570aa23aac23a8d15114636ec2394e7d9cfa3c7405984c32e1134562c7887d115e31c474a808f1bb24d0c21b8e9d0a0e345223acc6f19da31bc75583ed198a155c2a8970b08ea22b441793191b015c365ec8bdb22ca15bc34d570b98de3a32b77cc6f07da3314b778ea70b863aac75087571c26155c2a8867d0217042c2395709809a34eab77cc6f286f3604983c24f1c2531be1f68c6f260e50dab74c5570aa219e42395437998a16b4a5e88710fda1744a1b54bd87d60f3c2628d9aa86f3314a1b8d872dd219fc70c54378b5a3314a1b97092dde52f46ca5709808a5ba4794867f1c4d50de26c855517a94c1e63783ed198a16442d69307286e00fc79483d310e21fb443e85d11da236546c38d8d09fe1364257543787da33142d69437097e52f678e88b510ee0f3aa1bc3ed198a31bc9838cd10b22163c2d685570aa636546ec8d8d286e361c2e888810fda225c438842500060f4aa1bc5552b1e136468d84cb18114c1e1f68cc50b5a0114796d49d07a53c362a985510a7e51cc60f4ed18aae154cb944c6f87da33142c88c6f1e5a170c983887110f63b4443e882f1e1a32fc63e8c71008a209c6538cad09fe4ef41068c769e1b21cc452887110fa163c2d685570aa200e47948f0d18e211d406a949d19a236546ec8d8ca61b33fc665958f19e14c1e2d68931197e31f4022936a9da321dc46a8ed1197e32cc26284a09da321c43f685910b5a155c2aa80391e523b4426284cb1dfa353cac7970f1d853b4643b88d50b5a3c342508ed101b238b2786cf0d2e1a036471b4f2d998a16b465c8f2d1e22131476880d91c653cb62d68cc500723ca47818591260e4ef46aa84cb1e594c1e2ab855309fe3b7c498887110fa31c42128f23010a021c6fdcd0b050237ea637c3ed198a31ba796c55317cd31be0b08c6f0aae15447968d1b260a21cc45284730cfa35ba250c5530aa21282796cc6f2dd219f41f5887b105e08346944c6f8b5a3c340228f2907d621c443d887d105e1fb498385c31e0e4c34637820d1ab531be63785950b26155c2a9854f0092043c0178081084a3cb4771530d8aae155402a806707de3b32983cf0d07d621c43f6887b105e155c2aa820d1aaa4c1c02a806707de3b1a983c5ad008a3ca4781810f009231b41f5887110fa16542c985570aa6153c0178081084a3b7c796c09701264c1a794c4bf1e513c367868da09e530f54a1b8f1d8aa61554354849c9e1b170c6d34ed18aae154423a96e1079d33162c68cc51da21054209840719723b1cae284d91e0615543548553097e127445c881502c235540218c9e9da333142c68ea7081a10647488c9b2b8a136474e855102c205ac27684eb1a7639a4261870918893ac6023933d08a2023c28381eb01da02ca73ec1b1036a34ec9868e809a2b1aa463285950b26154c2aa84a50202041469d804d036200bc059813d02ba34b2662c5c3198a3aac2d68d151d22103c64d8e7d105a20a445588ff1da233b4758846f262618dc6f4875904fa3a02758c5570aa23ac2768c5570aa23a34758cdbb08f13a3606b8e129cfb36041068dad82c234ea695c5530aaa1aa425d8dad1a5612726d6c5530aa21d5c25d85329a2b33146c08dad1d3a345469d84c316825c7268accc51b5a3a742e18eab1b02058464d8e8d19da39f40388d149d1b00dc35485530aaa035498c8825105a22bc40184a5001e027a73ec0370d5216b402694bd0b2a164c2a9855510fa22bc63884a51d2a04046f0c08f005d36b66628dad1b0136ee33e8e129b5b163426c95c51986326c68ac23b1b7d331620a8407198a16442c68d1518fa32840228827195a1364201801f274d209e2a98555104d34562a985551a2a361c0228dad1d7e209e25f86a9104e24d26d6c0450b22163c2d68dad19e2099c6e68811098a132c75a8ec3104634fa6d6c5530aa2357c49a887110ee21f446a8c711d6a37642508ec29abf132c0b08d3e9a2b1634ae284d91a2a36546d684cb1abd36b6022858d2b8a136449a887b105e08346afc1611a9534562d685530aaa12fc354849d116a21dc1eb9305008a058468d4cc58b8616b42c685530aaa3b346d38cbf2b8a011426c8f07097e1aa41eb8827a86e12721f6c8271cfa0fb479482591c790fb61f68eb11a2a55f46624d15904e39f412b8e3c98e3155c2a986150845209e4138f2902d6331412a8dac904f05ac66297210aae15444138881114e5c2c23a482787da3ac42e397210aaa1ccc9eb86091bc2177c4138ed08ba3155c2aa8dba87db5c246af80432e42155c2a883ed0b5a0f4c43988a508e6174479485c32e263cb22e8d7210aa2155cb848d5f00860fb42d683d310e62294b8b43edae12357cb9097251e1a010c2ab85530aa2174478e84c707a221c443b88730fda2354452853508e606540cb86711a2a3a341f68f290cf20a0c79643ed8aaa0fb476884d917c91746b848d5f2e425c947868c710aae1544b938873114a11cc338972b1e5a19e4b968f2887db155c2aa83ed0ba2181ab96c5530a9e15542a88bd717b22f54280856f09d2298ab95cc710aa6) (ReplayFast.packedGroup 6 0x1e0c3eb8dbb184911e62ab8551180209fc6c08e13288237a401e80d7167256f43ff82ad114a11e21b2cc651d42154450786f70aae30042a98c1f0a9e3a043ad8c290e861e2c3c393030f4a1f6c6128baf18de33b40cc8aef1c0a4adc1b24c6f8aae154460082811c2651041588b38922b3a7425d8f1d115e24546c08c6f13b716fc25d875b13b536d62a88555182e36d46dc4e7d840a15ea6dcc555181136d66af82c1078e000c0c683ed0aa6153c2aa845d123636d45028c1518362f5421687df0e3615ecacb81d5150611bc60c866125521d1c3de4db588ba1b24102857b0fb230726afc5570aaa2ff2662c4cb09923a82620cec7080e3a9a619c0c308b1301626c8d3e92373c4426284c91d4e07046aa48ad8b7a3ca2160c2c10aa6155446b88ad1829235e2aa8551182d22b616083ed0a7615546048c1d0d920fa62778c1a8583000c0c685530a9e154422e82c107d222b448d8431086e005404992d11d4e3194602845911ae229a602c5530a9e15443d287ad0cc2298c2748c1e92370fa41608a12915b0fa4160891b115a284e04b843692370fa42a9855111af15c460f48ad87d20b0421888ad09b2117446b81e70f76116246bc8ad09ba0b042a781eb0126397a456c3e905820fb42a98431115a12fc60548ad8aa6153c63388a71d7e101c5eb48a789c211440f548a38aae154c61943e989d60fa22d8c41519710fa61f4842f07da063400182c11146141427f83c70a9e154423a84cb097e352c7818c67141e22b40d8804d0a9a02cc06888a70fae16c2456c3c70aa2283c37b8c670a9e117467f88ad0cc2389c3de80d70fae2a1c2a680c3273122b62a88a0f18ce153c4538bd90092105465648ab9b622f621f4c3e907d9228e27588a29153284c4f748a7878e1bdc96584e70bbe113c97686029147228c28384ff0582000c0c683ed07b23a9c74e84c31a760fa463283c70aa213b40ae816125c2326c22896a71d221bdc20789ee914713ac23a46f78bba1bdc2d545b18cc2153c2a88e590f7a1bdc26f85ab1d52257a23ac55118190b061f682c1085a0fa62ab8551180214ec2748bfb180e1b2460242c18c4a18a42cb818d05820f643388003031a0fb42a9854f079e15bc274860318da3a9c3de84db181612fc78142c18aa6154460f83e90c4a18842cb818d08ba15bc27482c087d318943108629000606341f685530a9e117463683cf0ade1a6c3de8c4109b63c0c1ec84bf1d4d0f3e2a98551183d042e6dc9636800711d408588a7078a0fb400183cf0aa615542d88ced07d23a5404788ab114622b445488af105e241c46b8d5f1d3a1aa42528101020e391410c9557198a360246bc4d92e5922ae1e783e91d2a023c63286790aae153c2a8845d08e611e420c80d11936011c059816702aa3c340da81a503d63a042288759180d0fa6638887d11f60fa22d8c47507da000c1e785b12dde36022d8c475114e0fb400183cf1b020f3c20c8c9b1b5a0f3c20c8c9b0b6219e42ab8551041a20b4455847901a259b22d8c3cf0cf2155c2a880491a76083441688ab1d1a11e2085c10b0b6206341ef9437196516c6001867907da06342ab85510b62106412a84731152235425084c925a2014468d45b1831a0fb42d884c907be4b440288c768b630fb42d880030cf21d5c25088d511ae240448d86310b121b42085c8a707da000c1e786790c5e16c42f785550aa211747508d2b0eae3a74b9084d91d2a042c20c8c9b22ca307460b8c190fb21a6a085c3ed00061d5c33c85570aa2042a678c2551b0d229e1f68003079e0634453840d08323a441ef8ca0914f0fb400183cf031a229c7488cf12dde361a453c0030cf2155c2a885d11102229c2394d5f9d3a3a54676808f1cf933c61ef942519e10f3e33c862f0b6217bc22e84132dd25c4c45188a50fda21ccb959305126236d41e784bf098a24c42a88d5f297a3bf4b868caca97b1364a5e972d8aa6155427f8c149abf357c650572b881a1742b94cd0f08a6116404780cb005d5c9e30f86210a2550de12a8d9aa61b18842d54cf198e609546684003800611d60c683d8800711d4a1b800307da2f4c2658d5b02c6058473d825d197d19de01c804318e60584665400387da000c98686210cee011401f85b10aae15446b78cd10cfe11cc4528873079e52f425f8dd91b2919de1f685b10aae154479483d310e221cc3f688a50ba211cc33f85551c3219dc71340038b62155c2a88cf10502000c1e9887110e621f4452842b08e619fc6f240038aae154c2a88003008a10946b788950cfe22942394cf18b625c942ab85532e4e0f4c4989305079e000c25f842519fe2254678887f0ba15c9e2ab855110e62294239867f19bd5c9601f8ed111260f4a986cd8d04aa50542658db499e34c346788c730b32571a6dacca702c2350a215c5570aa6021c30d842a9a2b09546c0467789b22f5223ac18d07da104c206841907b23a4464d8d810cee3a7423a84c31b5919deae385eb047a36fa23acf1d115e245435485b10ced063623a8d151b6a171c2c89725031a3c0ab92c3db29e6005c65c93a7081e136476357218c2a31c496b8630ae3331c4b8c84a09b6b1064206858d031a0f6ca798013194236d4656418d831a0f6ab89c5570aa231c42399711914a225268ac4751a2a527c2e585c708ba5c4c6d386790aae1544b885713ae26)) (q (ReplayFast.packedGroup 6 0x81c1d845b1879e0fa62a9855509d63052110c5b100061b1c16486b907d21f7c3ec87e709d61e8c3cd8553038e1e4c2aa8c4d1782312c33f82210aaa154c5e08319063a521c5b3467f8aa615541ad836306be2c049588b8c8b63154436283e98b620b243d080030d6e0fa4aae8e050a2e07640ed87a90aa230345c187232b7e2f6433f87d7189d19fe2d385a50b2216643018db118d2138a2d8c2c90f42000c35b83e91c0a1f7c3ec87e709d61e6c2aa8c09183a306c5758bab13de587c5af43e98aaa15441f48c170ade0b222a7c45310b24b9a1f4c2c900061adc3d287a10f46153c22e847510b24b9c28387730f5215bc1f4854c88eb0b0422c43e983f2229a164c3e9059211d21f6c38703750fa62758db9059311745c78e7d05922e3c1f685530aaa14ec60a42c98aaa0b241f68c1c85932e3c1f6845d0b623b74612800307d21c0c45986e30d661adc35a86a71946154c2a785550cfe1ef40af8c6718be041c25288b9109a0b1c16482fb06c231841738c6293df0c74ae0467f8cc20fb42aa8c190f76000c1f4870311661b8c35a854f14c656fc5ea89ef0cfd22ce00185c50b9a16341f6855517aa138cae288b2984b15545754bf1830e1d3c1aa43e987d22e3e1f688d6952f3c1c2608eaa87d30fb42aa83e89467177cae245b18aa631bc1f6c3ed152d138e5f885b11d4d0fb62758a3308ba0fb45c784e308a610b41e386fb03ce153c00196df00061544adf8a0f0b562c0e2e28b0289c71eac2718858971f030c0f381e10a9e11743de8b8f078a0fdc001855108ba283c23c85c90b8a1a6c4554b8f89ce142c2294b0391662f62519c3ed018613ac330855111550fb62758a9708ba28cc001854f0aa22e3c1e284d909be0fe41f692e7085e2f6450795bf16061c9c6208c651d4e5b7c48d869b1d5619e46124c418a9e104c7818c6d09721ef42828f10960715441ee8b83000656fc5078bd9184e3104627817d03f2528c9708b0318b5313e2a88c2915de153429883611dfa3a8474384c105d6353a620c55107ba2e0c2a781c70e863a7c3de8aef072e0e6c6328baf16c2104cb4f43ed952e13ac5c784d90aa211743d68661089e17cc74683ed17b12fc6209841919352e3e001855108ba115422c8bd92b7e27bc39388b296d316542d386e29607319c2608c649247248c3854a9789d60f3a523c5c50dc528ce33483f708b127be0018661089e55fc459cc4108261034748467f80061adc35c86a7116619e4209867f083228cc54b8e4513de291a54bc59107b1291e2a985551d2a3a746768107094a4b7476849ef8aa615544f794f91d2a3a746f48107094a4b742154a339d56561c65f49ef850238da459c5530aaa3b7c72e8f03020e1294459889718e210ac7688dfb1e45246e1e385c9261922a60c0802e90b3076c228851a8fff5b1c2d546f787be03e2001c551000631ac362c553183d129e22984550f660b060f084e6831b076c28d40039b6a0b046358003094e19841e4818d0aa2235c4548cc4894f15542a8845d08a6136460b4003800636d463582c1031a154422e88d70dee0f1425392e70ffe076c52384e58e86146a253cc6b0aa22f6416087ad0be611746da8e8d0cc231ac1f6c54d00ae36c2001cdb51a5631ac160818d038e15542a8845d094e36ec0018a35146613c45f88b8f06620fb43d987ad0cd2198468785f30a36313c3628b0303b2076c23782bd08aa2a5c42c95c5023a4f721f6d2e708a6076c065851b08061eac3d085df0e69000e16084a708ba06346358db50aa21bdc1e28cc9031a31ac6958db507da117400182c11236129c3d685f31b6d129e22e83ed031a000c1608c6b1a5636d448d87530aa20f2427284d9094e114cb0a86611a1e27bc4af846f148113962aa855108ba2fc427284532c2a198454b846f189d13962a8855509e212cc9e28b690662330c27285df1cba39e417d8dd689cb13c419895c709ca58d42a6491b838e15542a8868b12363a341e48f0d09b2330c2ef8a3309e22e3cae384e508f21c6c19896d72c6a14649e18b691606047429888591cee0bec6e94f0d88a611543d694ae9d1b144c28a87ad2a11204640893189b77061ca4a4db58aae15446358c009abf155c2a88c009a5731ac23a4cc9941e1ffa662c4a71a1d31ae2778c6a922b1f6448a4c6b89d60fb42aa8c6b198a14ec60d8c1d0d923022662c55318df155460a4c6b89d6154c2aa8c1505821174599950b19912cce2758d5e922b14ec599935e8fff114c97384d907ee076c23c851a8f072f743648bde8def533c22944798e8e1d2c2d543658cc24b9a160cdb509d60b0400183ed0aa20d9478884791d4e131460644798582000c1b28f11031a0fb42a88c0d25a213240288d5486cb06341ec818d078e36d42a882c107da11741b286f708f2155c2a88c010aa6307c2178a0f1b6a0b041e3818d07da153c22e84d9095214342538c0d1a1e331426284591a9e31ac68281d301864da4a7b8cb28def155c2a88c010aa6307c50786f709b212a42538c0d2e523314262804d1a9d1bde2a88479981a12fc2628efc86cb36d416083c7031a0fb422e8ea106ca33b423c8e9d122a34ac75544798aae15446008553183e283c26c84a9094e3034b948cc52e110d9622e83ed031a0f1c1608db50aae15446008553183e10b41b28ea108f23aac3ab8c290e86) (q (ReplayFast.packedGroup 6 0x203ca8880cd2882085466185eb257e514cb64832325ee521c03f80470092012c13994671b8e458c2e4828e9b8f09fc82d480f96be39840338d0908024cac6e397150542076c0e980c1101e0c8c202480f84de0e74a24804909da005c2cc858d05ae05ac176880f05e55ca60a595e8ae43005c00a81a703114bde1ce820100fa4b840b5809525ee521ab8ad5111b8e0a92b89c7bd0a165bf2b86c7770eda1ef2b84c2e7051d1cc62e48b94861707ac185834f0e62317ab70d6e108ed571e84792010982486a5afd11316be447a8b0c44307cd297e52f8b23055629ba5afc5df2b8a05acae386090b8a2d7c26c911325b24584033807f009601245308b631a0d2d7e1018b5eadfb5bcc25a56ef8d421a8cb74c5df27c15b5eb648314ada30b2c18b56cb89021a7ab64c5e70dfe5712b63c7cf0bea106ab5cc4832da55a961af956aad3f17ec20d56378186120407d516182d6458488990f88ca301f43285161a2c20f1430585df1fe25be4a8595c50c12030ca2c84810b2a4b043d496372dfa4cf2b1bc0c32b83080407d54338a5e07c4a195161ab8258da1a3c62b068e09ea88fc16b21f3458488f90f8ab835a7c24095c0ad3f58dc3ee950b2b8e1a8ab1bcc3d1675571e2ef84ed2b8957062768d0886870d2c1a18284aa171984a59461d8c3a187c3de54ebabe653aa97bc115005d240ea8583b691f3163447c4405aa224b6497b8405054a179c4814e3984de38e2988c2b714e12e569c985ab0c464baa5bac387037d0c2e185931096171874311945c95832dd45858ac106c62e52585c35d16154876a8895fb243956f615b82b515115506aa08a6eab370e1c17a559783a61e94975521d8d4a0a82886c6b7096916be90e923f221a16bc8854bbb8daa1b6c2d54a9397762a4aab9d5110d492eee15a8bba818b0e74062809703d52cfe01f83d296570cb4a844b25967e2c941568bba94c3298415582a914e1298659282b514c1299601f80d72b7925164a28b2b14c9550615c8bb094bf0ad41548a5eaa17074c1524b2b85560aa453b4a6594ca0ad4595550986f6557a651cca305d9541e02183d2a72f0df49cb54cb818602f421a5467878a08542f59467257d43e68b090c5048643e28b0c24f22c15316147808d050d52f61709138a95f1e8c3d986a2a92b191c1435467aa8216aaa2fc0c10549516e35783daa8b3030c330848125cd514e09f911ca82f505c09154378dfe514aa08c4ff2d254e6638b84f0844710dc9768222a6d318a42828436a66f110c995530d8c021bba976c1cd288210ca96ec093088e10ca0d0c50703421512958c233273e01a49754aa7954e110c9688013002a375420051658fda3232845c4ff096940963938f829eff1bd4b6b40dfa8be037a794c2cb27893c7e37396a49dff1f84b684eef8b861a543254edd898a3c4a762c5d32dbd3a8e2ae94ca9d1b16642c886089d0f0e0ca624e5da9920b5a722c5910c950b4e88a82d29c730dbc1424e2f8d520414acd41c586de38e2072c0492e29037e06f81c501c938463e4886710d2249448696cb0e2131ee0af8c7b048235b20b9c7c702e614a415f4dfb86ba519c0b8945a9bc31f941d94db98e9255ca6dbc3832e0d36d63f2900a9b3b51849cf86a29aff0ad419093309aa308e411d8f9a9a733dfc8a24d2b8a0212ba408c5bb1021341e863908a99935a4c5874cc593a6273c0174cbb8f6644dc18a4cb58c4210da5b3c2a916cd32063d584e696772cec59182ad17612cee15b8b3a98df2da41774c6d8d924882635cc672c0d204601e88108c0b16742ca860498cf168c2ca864a98cb165c2c7860298c7085cb5c4c61873a1f8c33187bc98bf1bd41894c5b8b8e50f2627d4d9036d27ce15b89f2989b4f5434e4c4b88fa53ea620c21f169930561b08b6e97fb38446bf4bc183ce075407d809b02c200425c7c72728a12e3619193708883196c2204b678636087c8a24b5f987a4d043f2860a96073204807819720492c065748c130a5e303227cc4f91b39246e35092aa918f083ca0844f989f2231a383c55d0abe153a27cc7071d46508c27c47078e0e246c65a470789f215642af8cbb0e0e49ba27ccd07123632d45808ea309f23732580c91b196a55f446344f98ab21ed42af84f91e3e35cc77f84c1000e3fc44f7c7272d4d13e626584bf09f2354248dc24d1c5d1c1e2af8eef0e0e101c20a81211d8a3fc465a48c78242093c71748bf820a130c251c6a9094522ce02780b291571f9434e48a9a226033499548a7ad924cdcb37485982fa07fc29e81ba909b149496144fb8a4e13ea3efc8c7117d1b161ce866b0f7916c69ea86a28af307c4a2c454f8bbe0ff21f6c7d91cf9000e1f684eb0aaa155c0018bfc8a33061445444e3808e378223ace871d02131c69c43ed8aae15440018c00859311e448d85188443541c3b0400380060b2439183ed04421e942aa855108ba305c23a84d908b2030c27186e30fae22aa271c5550aa20fb460b847509b2000c2e68b0288eb15441f6845d00060b243d187a10f4a08842d88555182e30345078a110f52153c23a842d02821144adf83f717b216ac2e284e302ce31a49708db102fa061c3eb8c4f17050fb62d882c90ade15e43ec87e30fbe08843d0800309d61b8c2e285551836306460486c5184a05f470288ed07d91b162aa8c1d0a623c442fa8bd48cff) (ReplayFast.packedGroup 6 0xa563fb87d91cfa00a419a87f728e6283450b85a10a3a13ec5008a1512e6538c13d898d052a3a1c016429583de0d7495387cd02ea1cf42a983910dce4b0c467888f10da216c47a83ad052a0cf227dca010fee51cc4b987f7141a285c39e8553072213ec93c536f8052006ca6b80b2a4f31f241e283c92e5623d492bc6e70dd249e450344fb911e5ccc27d47f7941a28443fb925713a53a1e014801b29ae191c743838303fa02cc1455257a6de1cf42a987d70722285c1e283c914024df45038b0f24ae26929b7c51f1401495e37486470f964fcc47088dd124a23c4a03864d2be1291624994468fef29141c88a17078a0f2492b8a0114222854b958a0d12ae4df42a8851f0e7a4dbc3fb8a06a6c71ba44d25257a4ae27ec2ab8a450722285c1e283c91402284450a972b141a4df428f84650e7a281c9b187f7961e23743fb89a4a4af0f141e497450f665a9a899d52d078e0f2428d880d0a2525761e183c50792497c92b81611ff644cc20b840b12b95d7e02b945eaebb1f5cbadc6472eb3015c34e5757890e481abaac5fb063e0f02ba9c6610d39289e22f846b144d5d161e283c72e8928e61e283c90dce28e2ba8c2cb05d9080e016820307620dec016574f863a274aba6c3c5078e4bdca2c961519765d1aba5c32113a55d2615493c6930f0f1497b8ea9130d5cfe190942aa9430ae4a6a5409878a0f2437386e928110dc61b894a0946315542a98a30ad1302e405b973e95ef1f8c24186a08e1b1f2c1e283c90e1a2bdc51cc6e91471590eb2188de92fb5a244be5747878a0f1c242848f2e8b030c22d57438bee4b927c3c2371f0d0ac63e882b10d115d0632986552e7f288c97b89929f9f11943298fceae7b04cca934857847608dc7cc433b90ae0ceab9dc1df0f790c4637a8310ae730c6c4c2573786f63782b9aca0707ca27eab99d72109d64aca252c5550aa61292b98cdbb0a955cbe61e802c903f1f1440f534b8f8a4d2ab96c2b513a55cae32a8653131a4bdc4fd55f18bde1a7251cc9b3161e28e287cd0f92be113961e383c909c95ca61e283c72b0929261e283c70cc211f4229498388fe58524bdc97b1492260ab90c53b209500b601680230052006c6624309861208ca4e9cb2b13a55ac61e383c9137236ec4f65409935e2c3c51a5279961e26922b1c7cb0ac50dfe1bf92478fca5022526c7e5280925761e183c5079249e492384b924e92536296851f129a49144ae4a45ad6229143e78a4cad631f243e58a42876b3e3c799875d132d0e160fe8385076929265248523147d412e1e383c90d5940161c1828e92f725ec294852f147525ee4be852112f5034e825900501a6479ab4fc53d248955ae1b0956aa5ef19b41e283c7019a116a4a7c2b50552253a4f7d467140225cc4f792f6a4af0f0c1e490a724ae130c84e52f7a48a04cc87a81db2d624bda853c3c507925a7c20492730982429ab4fd299098242ea4f7c9ef09da5a7ab8ad21f082e3ef2b58c3c5078e198422d569f8b4a164c37183c507922c3c01681f9026606ec0bd965c93df191c3eb87890f5a1e2ca68869d078a0f244f755858cc2114aa96c7ab2d4d519e50090a512e54bde1e183c5079228344fd8a0709260f94b5850a5989627ec4f190a5254f13ac50350a5a48a28341e183c50792124c1f292732486131c09990a4a48b05f4a89513387860f1492e8fd70822491288dc0cd254d43d60fc81330375317e1658c5e86530ca41d950618b1a16642ff8c4ca0b71ce477987c10d922314ac2501d82ee04bc0dd4dc78d7e12ba5dcd49f27fa06e25afd2bf2a210ce646e88550671249e0fc9524915322a4975480f84b20e8487f4405880a44ac12c90f4880b093c125921a8097203c0258b5f080a17aca85956d078a524495f96c92a59052e5dc82b51521012e0258b5f101e10144549443257e5b24a33950b2ada019c1e292f716be101495f9467101e4cac2768075064e0f8c0a5844329c619ce5da82b51519052e22b845d08fa57a40a582b51b8e1f2c5d9414b951629e453787cd03ee5a7a025c14b101e2d7c20292bf2656519c33880670ce64cdcb7d847d00fe00c4023804900960a3c19393e5124d371e15a81f517325a7c5d94c5b95020ad45d44927ae2a249a193c2030fca0c9c9a0492786464c2c17089270496446c88491352266418467e4927a44247fc846924921ed19ce0a58b5f101e1014454944304e64afcb6494672a1655b482d932b09da019cb7792e7124e1a7c3f18c5b27ae17146e3807f008e012421b952306465c54339824b244247fc924908c8ce744248919135203a418433957158ea657a42958b00aa4707e4a9155e9950e0ad45d74dc7aa16519ca2196c92ada371a0a5cb5f101e10144549443257e5b24a33950b2ada019c1e292f716be203c20288a92656542ca409467073a019c03f8047051e052c973816725c2141cb90414b80ce01fc023828f1152510c1399467257e052cb64950b29024cac276839d1cc211f4af494130fae2034b9455e99d1a1a643de876f0ea21424af4479f86be214a202cb5f101e519c276950b00ce54449f7938b080201fc137858d0b32005c02497150fae05ac20286e30f3d4a2ea56885725155c56b7784eb090d519e66195111a11416e03383c5002a4bdcb36480f901e177cae284ed0c15371e03383c525ed203e5af8067078a)))) (q (q (ReplayFast.packedGroup 6 0x151421f8b0f0282269427386e90f460a5406989bd0e8a0da45088a01142e0e243c387890d8e191c9e885f5142910fe278836989d6164c1e1859b078a0f241b48a07087e129c4fd89e307ca490c93684130c1249d2253c369087e0f141e38a492c2a28544ab89e3142e0f242fa846f1c064a3a1b4ca1707860f2422e836909f610fc50089fb140e255c97b8a49131a285470189e305661f242fa8fe124b213142b6929886d30da421fc93f14010da64f1836907ca281a1b4c43b052a5c845188a17078a0f1c1e492671d7a15b49398a01141a149c27b84d71d0d0a5650d82951402149450642958ac60da42d285930dc6129c5008a170d920a5439c88f514521c3421f87c10aae0f141e487611266495c47847399e3615b477c470d878a49ec2b69270852b280450b86c90f820a5406983c70792270ca048dbb14761ce43b08939124a5d2cab74563852a28444e984eb06c6280450b86c90ac615b44ae4563940216942c986e301a60f0c1e283c928ce4a6c701925f13310da639c8a0c852b0f141e48295161e15842784295942e129c50082950a56158c470892501a60da44ce86e92e9e55ba1b4ca17094e280414a852b0ac6238449289a50dd255bc18c831d005a0da4aaf429593e6285c2538a0107920f1c06989c91b7628fc28f856311c224943868561078a0c7c14a89b293e7285c4f98a009453280450b89f31452284450d8a39141b034c1e383c9137a36ec5064a39942e129c500852b0ac6238449287cb145213cc2d285930dc6285c1e183c507925a9c37289e30a861c2c2f7925e945328042d285930dc6285c1e183c513c628a450d89fb0d9229247018d8a9453278c50085a50b261b8c0698a1707860f141e383c9137a286c4fd8dbb0d9229245068e030a4a15b492f495d9402285c4f98a01094e16942c986e307924a4449fc95d2565129e5008a291d3e117449f8afb0b4a164c3718a39087a101c77a83c5078e0f2427884a713c93bd62d285930dc6034c1e484eb1dea27dcb5896af13d53bd650b86c913ed28e61e283c91472131425f927294730f141e4904a945324fc57d845d0b4a164c37183c5078e0f2451c8a291dea07fc2bd87a508a627ec21e904ba4ee12e493d4ef5942228e450d8a29248a24fc57d845d0b4a164c37183c3078a0f1c1e4852b24f648e494d843d023a3bd4b949615094e28f423889569473257451c4ef5878a27942038415215605847f54a39927e16942c986e3142e286c2a18a0d0d9228e424992a694730f141e48a3924ed24fe06983c7079224fc50b89f308ba16942c986e307860f141e383c92742496c506849313f6129c5034e9f81a60f1c1e4973113792bee2d285930dc6285c1e183c715f627cc9284afb8b4a164c37183c714520f149358a39880e278a514ca1713e71b2450d499993d6124cb58495d81a60f1c1e4893f9b7626f247ac3c7250615b4944485b8e8a0ddc8b6485387860f248f391dd097e46fa3fbc7a32d4d1e7e3d587868ebf0c844f943b780ae1a8214acb0f09e1034e50b83b70f821cec2d28593052a1b8c1c883c507921e7c069969f1402283436485530a4a1fdc5878a070dce5abc42688c9118a223c2b6856f124a24cc93c88f50e161d7c50a864d0bde18bc34d47f794020edc3cf80d3142e5a7c50689a50dd20eac95340d381a625ca3cfca11076e285c50089d309cb1cec0fb879e875729143ef884c81a70a5450b822101a60edc39d8361141a28041d5905b254d0ede14a8a1a81a70a54069873b1435088650d85311401034e2728295142e0f141e383c9076e034c37287ab0f66146c28981db0a3a088422d856d13be1fdc14a8a17143628044fd8a150f821b242ab972b2ae10ede1e383c90f4215bc28940d389ca0a541c88a17078a0f1c1e480d32a26146c28e87ad04420824ba283b7143628044fd87c10d92155c95e876104ca2464a2e898d0cb6214c49f8b0f26c51fde04d9745072253fc350862f05064de401687cd03de2beca3e881b147228a44cc85570cb623d2110c51d02e216942c982950dc6285c1e183c50792286c50089570f820d84364876103da24e4110893d124a04742758f83140e15b406b86e724aa49c44f184090e15034e0c585a50b260a543718a1700520f0c00d83c90fee02cc42d8a1b1402255c29886c901a6058491c485b878a0f240ec84e703ba156c42d47f7878a0f240ec84e703ba156c3fb885b8a3a14243de864d10a70a5450b8a1b1402281c3e086c90aaa57aa3fbc4e50b4a164c14a86e32aca380c50d8a0113c614c44ae44e5852a0f141e49132876f0d6c1ae83b700590eae50b8a11143628040f88852852b285c14a83c91d3e412c28e885b07561fdc27281db039e5c842c9859b078a03ecb5386090f461eccba388a18c8e1a721d5c09b26de00b40f7835d06420eaa42dc29507923a7c4b947f7852a0f2474f897300520a5400d83c91d3e02cc825851d2e4228444ab8909005a0d7477a965314290a561c88a170fee28342a9873d052a216c26b90a51402149c1e283c913c613ac503849307ca15b493944d788ba120c50a89e32e5649e446188a109ae4a9a852c85b08760a543fb8e87940225cc2a090a50911216e14a845d141a1cf42a987f70722285c1e283c909f627ec97b8a49131a28544f189570caa0acc3e485f524ae4b9227dc47f13f5) (q (ReplayFast.packedGroup 6 0x26244c2898f074a264c0fb87d308be15ac47088c109da4e1c4c84297a546034a05dc3c7065e168401182210b3608cc06983c300360f144e980bb052e01fc1b442978046166c11983c51d524fbc1d28297135e10144d342978b52087c14b45a99326263c202c45f0ec10a5e20282971325101601483c3078a1d849988867106259a413042978052034c511943f10862144aa584ed146902ee01480d3078a26844a98ea927de27944c480bb0cb6087c14b8843269e2144431954b11ce27ac27489f0878f0cbc069896513ea5cbc06983c709de290a1e3c3c5078e10143b0436986d21cccaa3436980523e6a197c01b0046034403f85a1005216a4b968f9b2e5a034c19780d101a60da4429c4ef13e116a600d802301a201fc06983c3078a16a4399954701a60ad4197c32f005916a600d802301a201fc01483c3078a5cb4b45430b8052034c1e183c51aca1ccc7d9830b1f69168601182210b3608cc2d0885301a613bc2d489e28ec300a41d145a9805201dc3b0896112b609044e984210a3a25322d0c2210b4216a4429c33101a516a6011859b04660f1403a8029078616a43b082412d15168603a80230442166c119859307860f144fa86070b420904aa3476180520f0c1e2915b081645622d4c0d30fba402c01680230b3608cc9f789a116ce26222d0d4c71a7a10448b343c9878e4bdca2c894e87471f4c9ff43399f6a10247df432b8816105c905430b880e3ee2110c9d30746034c277822113e227a418580d3065604fc4e98c5f2c6a26e44b7835d0b510c2e069822113d213bc4f883c507922c3c4f58f7f27ee198c37a832b278a04fc4e9821d057a0e6c01480230786006c0b3816100fe341ca2b80c10e4e174c18583388443034c7bf93f709de0cac9e2813f043a0f241cd802900460f0c00d85a10ec2059c03f80c11402341c39385d305c21b740f5880d13de088485391fe8ec316840698f7f27ee13bc195813f13a64f749d892f701a600a41e183c50792317c3b08d070e4e5d5a3b0c0290ec116860698f7f27ee4bdc277832b278a04fc4e983c500520f0c0b0885318be0b7c1718fc30b421d865168a1d12ee26fc1ae93268b43168401483c3097e12ec3b091f3084225f2429c0d30656058409f96348ec300a41e18fb3049a43ba1d1c9f50746034c19583c507922c3c3b0802901a60f0c1e283c902c228bc51e8d07241247f4393840924351d8606983c7079236ec4e284ef14861d841ad835f06ba293c837897e8ec300a41e283c7201a406422e8a270a3a3c322d4c0292bd90e8e09f80d3065600a42778a43145e58d41d195ed12fd168601483c3078a0f2490491fd08163eea1d1c13f01a60cac62f96352209080e3768a448053168401480d3079213b44e9820313c60f0c1e283c70fa616a43b09547074626dc2f7845d2c92238c48688532e8a030cb05864d0d1228bc51e897f1b7645a44e248538406278c1e183c50ec226dc01480d3101f13bc24747618052164c2cd860702aa16a44e987d301a613bc10189e306320f0c1e2968508ba5924471890d101e5d14ba6864d0ec200a44e9831b1361203e4f180d309de080c1e183c52d0a00a424745a993a61f4c01480d309da080c4f18a272c92238c48685a9146e287c32987618bf21a222d4c0d30406278c1e183c5079216a450e8761136e5a140b090248ec300a482c80d28b53080c4f18029144e034c27783c507ca12148e3402981a613bc1e484ed0406278c1e183c500525ca44db968502c21c9c7c18a2d143a28ac1f2845f238d00a622e802901a613bc24392f713a616843e9964911c6201c4e989e312ae263403b88cc8b43034c2778a108053034c2778a1108ba034c4e9820313c60c641e183c503ee51941ad8029015e03bcaa387270b4225dc18d835d135226fc09f8c5e8b43034c27785a10a9a15143a188fc8b43080c4f189ef0a5a214a014c45d13a607dc101946506b6080406984ef13c60c6401485a107860f141e383c90b52551c82092f90e4e1a54145827b2c6a36ec42d854d12f6214c50045a993a61f4cb2488e1111607dc101946506b60f1475480d3079213b44f183c300ea05842d485ef0e4e3e0c50e944b145516a606987dd09de16a4bad8d568b53080c4f183c3078a292c58189ee8b4b18bc147441b8dea1c32202c45d2c2a289a1d1c20313c60f0c1e283c91f4e472420591bc84070c6410182b50746255a1d2c4ef01a50e8e1d193f701a63dfc15497388747034c27783190746034c1d2945728ba3f4c3d987a50b521cd49e280d30b26168438682e10c960a1a1d2c3a30496096418c80d30e060f0c1e490f9101e1014744910b0b5209f413f8161247e4f1480f9063297a00fc2608e2e87470e7c4c395ff01a617bc276839f130e0e941d189e304ae5cd420d8a1086d3254c0f983690fa615ac2d288e313ca201c97b88cd13110ce64dc81f701a6515c132833913ee538c36e88fd0e8611742b289ec867307dc44f835f06711ce613f82ee8e1b1f545c945a58172119ca1795c28ac7354469c44fb8bb2041446344f78f5a1e1a26bc417230d129e96688cc887f0f141e3898286d311b44f142958f8a159a069c36901a6285c1e283c7079210fc4de89e3052a25ca21fc43f01a626f40fd80af2e7910fe1b48a17078a0f2427896a7161e1b9450889e312ae5d544d242959b76) (ReplayFast.packedGroup 6 0x169eb4b8c32872715541c945a38d6e3caa232c25124c10f1e0bb94e0878b1f34a0343c38ac6430c86c82451ec90ea606192e6857f11f4a3940db81b6256c15f82c5842a09b215fc21901b6181436e873305dd0a360b182f484db43e40cec16b160d05ce09c82a9055a276207bc7d9297d036e14680db083e05cc23281390b46085410b82a9033a594414380af18ce2604a2c914721b603dc11d8eef1f3a46ac7f891a7087a27e20cec17302720aa415f8021042a00648a390db047601fc7ce40db82e611940ce80db04da25ac232813912ba25441558215042e0b12136c465042a085c1e3826d13022574162d651050e0f0cb5b8b070d2a386c4b9897921c208ec7d1426d878e156401385a30b3a085c16282092ca20a1c70591a9015e10d46338ea911c209b4ab242c5878e085cb2882872352573c66a962d18ce14f462540db82e6036c14682bf94320d7c4dd40db81b60a3623289ce81b728640ce83c7027208543e382bf10d621944048919051a594404d8971015e0b144af80b703e6036c8a3823b21b50b1629589fe857f086410a83a90c1a0c643fa428d8f8e05cc10b828d2bc21d8a146c73b137506760b984650272062c4c08a19058a06740b889b5138214bcba4419d88ca05cc0c5898114320b14146886b12760afc4eb881d03390afe09c82a91d75067610b89b513ae1cec3e2819d12de0f12146c81b08ca05cc0c5898114320b1410b828d13ae597c0ce428d9036086410b83c71d76219448c82bf138214bc0ce8b4901360474146862f2a8a1d9215fc2bf078f0aa409c42bf857e14bc50742c5943205cc16283c3842e255a162c465031626044dd82c508ca08542ce821709de0a1c4ea89dd16d24f843649100858b04e4154818b057e1474ab283c2857f3aec43289190f8e05c410b96a512de0afa136d0bf1d6105ce50c8219042e0d440bd8891066a119409c821502e6259c10f897512d60aa4b2882c516ce430c89e9143271a186c043826d107620dc8348849104a0ba44bb9154858b006c09c82a9078e087c2d385950b4608542ce89790ffe0f1c19a85a7043200ac10a821722e6432c8a091570b76185c16284b522e125e666a914c92ef4b7c487497588ca05cc1b189ce92e7006c2d385950b4616743ff42c58d623c2c1624967933e0d8c4b3417388ca04e40b9821f12e505ce10c821706a205ec1a9873711220f1c09c899f1356259c15481ef0a5205cc4b794a492e7119419a83c70432085c1a8817b042a44fc0b7813912e625ac4bc82a90f8e0c6c1d4886b10c6223c9a7943f12ea296ca3549758a4a25d24b9c21704320d4c39b8465027225cc4bb89cf055207bca524977878e14a45054973842e5782448c219042a085c1a983510f564e420fec1fd112125be31795e692c755e407144659dfe1192484c23b1f391fd618d93d3135904e64c58215042e3f4c09c446584320cb44848c6e827311944c587f50272122c10a8217271511964c58215042e4e2c2324467871643d2232c98b0fea1c4c4b7897308ca258c2338a2492e716542ce82150c0e3fca4b7c98b0e2604e43fa8215144229044af82b908ca4d14871914f1fe601d411e8605187a4f8c4eb495981725432232c13913161fd44ac846512bd256609c898b0fea11c42348a2088cb11944ac48cf864217dc14b47f5819a19b463141399316085410b87132ada54449c5829f02721fd42a08c6712de581a3fac1d30f4a54623efc5950b3a181a09cc98b042a009c90e898b0e2655b410a9511042e4e2c14f81d30f4a04e4a8c43ab8fbe4b0a09cc98b0e2655b410a9511042e0a7c05a87b32a36076c3d6851d02710e4637683aa8273086410b835913f225c44dd89551346155c0b881ed027213ac50241398432085c1ac89bb072227fc2d3802b09a204e49d387f50a36233c9618a0a92df085cae5495388da537240ec81d12a525963a1878692c304cc17a495d815e59424adc2172929255e633828692a707c429788e905290f1e0c383c6929f086410b837327b525363e6950c927f006c100893f00f6555ca4794f0927f006c07c940f017e523a478c2b70bee23c249cc38d1e810b4e00d82d2894f129caa849338bc24ee247ac4d9198523c60fb84650ca60a5a470c0c32b41233638b87230f79231e047948491171a3c34b96de90b7330cb64937090a7131c26092189087198c65d47618b8216cc87445a98de217b22d0c7dd0e661a8a2cdc01b0e921d3495445938bb2231a21fcb03205910163308128879307c40f781ed14e90f1e10c82170e9e0d621e2c52f0ec50f0eb169650874b146c28a87430a990da654982b926210cbeade9540852f1f446c940d38b86192a014c0291f8a10449164029881610247e6401b93a6006c15b829701a6214c06984ef065e0a5c511802901a60f1427683312ce228d2197c32f052e10fc508432f93a60a5c00d80d3065e0aec2778960865f006c4e987d1052e0e94ba089f112c25a240f994d4852f034cb97829700350c2e3938ffc852f0adc00d802928c6278a110c5bd07a902ee20891f8805b1f74a094023a902076c97f401b8442168419780bb0036008c2cd82330b26181c88f82210b420cbc05d801b0046166c11985930c0e2c1a00dc02d13a60f244a9801b004601fc18583a5090d00b606987dd0046166c11983c51d524fbc14b802d0552))) (q (ReplayFast.packedGroup 6 0x77ca0b47af8742048c6b987270242174c2d98161013a48bc1238e748a9317c43548ccd007e4eea2a3c3a10abe048c7f885f119e600fc2ac8487090a034433886951d9e247c67e887b1d6e20146ff880089330194a3b43a18742151c09187a70ab215743da84f12afa50821d0c54708ce13e43d785590ab6157c1d085f10e0e121448d8499070e152248dc3a10be22e4c383c161024519f6992931687431c1c74b8e9b074233bc0918e611d2610f40f481d70abe03ec70a80d714fd0e8633e8e9b0246119c27c87a70ab2075c2af8e1502d639ac9a095e50742280c741467d8f721e9c3508e9b1d5a246c33e8e1492373a6c2af81231cc23a4c3838a091d2d1c1e6e18d251d361ee40f487a70ab2075c2af80fb123518e62cc85910c0d17c62f881228a8f3b240918a3d02d639ac09082531b05048e091831908ce13e40f285590ab658d42a241df8316151a091c70702462d2431c41238246047423384f90ab2075c0ef855b0a8615141c581b68247308c23384f9188632740048c79189a31fc2ac855b0a8a062c091882d04cd048e4098122989b132c2608cc71ae632ba611c7071692119c27c8c4318450026233800909f1308e090870702c6027412a8c22989703442434c239b0616cc20b922f1b2e35cc6fa8daf177635d2501c1b5140500ce2ae855b00651fe67428df51c851c1e0eb81e527ce35ec64a85590aba13c469b8d7d1cea00dc3818c230e4e1c1cad28e7f1cde39ac354840b0ff1308e12a8120977716f46524b959a923bec775939b1d35126623384f90f5e1e9c2ac81d703be156c24c4b9388ce3b2c27c454991fa15225b4cdf51bcd2d962338e4d09f12d262ac855d0e6613c2582cdf51cc9175e2d985d69407119c27c85590ab6280a57dcdf51c812b966998ec0957317843034aad9bfa10e2251c043024e4e141e8400fae0a003c2514a4f8d521aac5278d969527185430b8d8f1bfe35aa53ac55d0ab6392c6998ed894b715742ad8e631a663c22527cdf51ae9292e07d92aa92d325a45724a498b66010c1eb4a45848608f46b84a4386422d9251fce4b1c9e10f47244a3d8e4e4f624cdc6a70d521aac9db8e528a3f1b9c3e4974288cf14740ef899b08ce147a51dcd370e66027251cc01d00fd147e2ac855b0a3e307c61485251819147e51c852b0a3e308a51ccc130a42302a51bc5231852307c2948aee8a47148c57a852115d9148e291852f1845286627a84bd1815266e2ad899b138f271c296967e938f2bb428f8ae8936b0e2c0dd499b8ab22bbc2ac8df11819264625a86b70e7e1e1a4c6c3990ab21f643a2865093130c8c18a496b87b60f64009931c92d32ae45624955937628024a5c16b2ccd252636f86d70b5519663eb864713ae1a8232bc5bd098a1d5c6e2893485570b5c16c8d02803304e44aa82ab004e036c10c821500320dec1b78387138e252c4da89691d76218c9a7898d13362d9c10f899105ca450c861894922aa41a42df86590cae262200cc0db070e25c400c895501b60dec1c3896b02720aac1ad8a372c0e18bc50c873b294a14c44ff4a3781b60e1cb16496b83e607b44b54a1981b60e2450c401981b60dec00c4a3588063592013c38901b500660158021004e00646624a3181b60e346354a2f80de3702516c1870e9e557425983549457335421b86290f1128a60fc93c3036d289e34a8cce944b47dc8fa84b923e5288e065802e86b30d640f582992835288605880ab133d287e97793ac943b444c22b932a800300040068124943718042cd84790311285e3a18784878b2c1455a81c38f9a0f1418e86e903851b3e2de95c90d9d28563d987a50e6928461c681be8ca3178c90743ab8756080a00dc01b0ca1283600d8b948e63006c3984a0b80362eea503c01b2c89281600d90609403006ca8a49fb80364c32072c01b01c90b2600d82c889c7006c2714479803611e24fcc01b1899146600d851893ef006c62745b1803616c24fac01b2d7527ce00d94d893e3006c8bd49ef80365002377c01b0ddd27b600d96bc93d7006ca4b49e980364aa24f2c01b2921278e00d942c93bb006c98049d980365a824ebc01b2c7d275600d95d693a7006c68749cf803631a24e4c01b2aad271600d95589387006c79349c18036556a4dfc01b2a6926f600d94a29377006c9c949b9803653da4d9c01b291d26c600d9338935f006c9ea49ad80364d723c6c01b0f19250e00d89429357006c9b049a980364d6a4d3c01b2691269600d92c89343006c963499f80364b2a017c01b005d16ae00d85aa933b17d4ab149998d4a4bb49e496ea896f1afc28084b693271d5c31b499185ce036a4c7c7f111d50c4610c8215064a0c424c6c219042a262e19193d29313040c3558aac930f1eb4351498583ba5cea4c1c5950b3a18224c0c1f1269523c619088f085631954158497f8dd25d524bec377297525ee0af8ec492f308dc6a849778f923c7a453c1f7114d11962328f8c92eb0234b0847e1864a317a194c7e1065125ce35f8d2a92df34c463d49678b7a3b724afc1f32cdd25762ac8c60895b11f48c04181830212b24adc0031a8d255e0018e2292a3000c74c493b800632a2448c0031de121260018eec9077000c6e44837800639c240ec0031b211ffe0018cfa8feb000c77b476580063b523b1c0031dd118360018eb88c0b006c148813927f1) (q (ReplayFast.packedGroup 6 0x222a2e9c0011199031600080c48b270004a75455f800218722aec0012e25156e00096fc8ab30004493454980025c322a3c00125e113ee0008b1c89f3000472e44a380021b1224bc0012ce9125600096f088e700045314467800227b221cc0010c75109e00095f2884b0004b7943f180025b7a1e6c0012d810ef60008f9287770004a2443a180025bfa17dc0011cb10b1e0008cc0853b0004a64423d80025492109c0012a5107ae00089b883d30004a1441e580020a720efc0012769075e0008f14824700043c6412180021c72084c0011355027e0008714813b0004981408380024cb202fc00125e50176000810880b700043de4033800207aa005c3191b123a247f340098f82543a003c001145e1002000c001000e1c1c68e40078abe048c0008009000e3fc41d08033007e17043838d41080e3cb2004c001024600240b08ccc8013000401983a10246157c0058ff100123504203926f00023472005c00108ce13e42ac855b0c320272000c05d0742010c00584c100be00041e8887b105e370c20f805b0106345c98c8dae8003016c2af812300023fc402f803300ba3b9c769843d17a1017651e80008017157c09180011fe2017c1d08043006601749b588710fda027c0058d731d823b644828e5b1b9d002e04f83a10086017c02e936b10e2016c7738f0f00162c1204fc3a10086017c019805d26d621ec402805b083e370c04f89fd1a2e299471f409f9b8637fc1d0804300be00cc02e936b10f620146b98df31a022994714405d80b6027c041805d1ae63494784409f80b6017c1d081211e1e37d4732800b10e20fac6d7400b820600cc02d855f024600047f88ed3087a017c3f680ff10fa24140058de3013e0b1a090cd7302423c22005c5890b0e002a090c4670ffa13e204fc2f9126501760418d731db1016e02d809f074216f402f804309960f5443d882f10e201740eb82671ae9017643e87ed0abe048c0008ff100be00cc2ae855b04320af46998a5b1d8234642e18a7503be241402e8dcf0c4624cc2f082cf0b55027e1d085bd00be010c26583d510e221f42af812300023fc42ae855b013e016c09081d703be370c6a941df806611742ae855b14ea4c2451f843d15c9075e1d0805f177504861d0805f1776016c1d085bd00be010c26583d510ea23fc000805d1bfe29d430a81210c621b4c33887030c15002e213800b07e1048602d809f0742017c265846709f21d643fc8b65031606d467284a280b70e842de805a813f017c04f862f006611743dc87a70d422f6a04fc09b006611740f4855903ae157c3388a4a80bb2da46f940018742010c019845d02421fac43a88ff000237fc692805d047a0e842d980331ad6027c6d4405d8002349420f803308ba0e8402181210fd621d447f85b30ba6017479789fd013f19e4989405d82420ef402e803308ba0e8402181210fd621dc48387091e421aa404f405d8742017c091805d02d62eec57d8e74813f0004692803308ba0e8402181210fd621cc3f785b3092a017c2fe86cf0cf21aac52d405d874204842d9805b80be48ba000c09f000204845228c5d006611741d0804302421fac43988a510ee241c438887d0fda16cc24a805f092e174c1de843d1b5e0fc4527800b001a017402d96950da2109425185f7103e11ca000c03308ba0e8402181210fd621ec40a88710fda125402f823d092e0ef421e800107e1027e6c78121049e387a041c55b0abe3cbc68c8ee680bf0e840218033024615742ad855f080e104c6848121147a3b4c26593052bbe21ec72488151a66327c760403380661c1c2af855d0246077c68483a10f4e1ed404e8121008610249ec816b0e6a35cc76084c1020a245c2eb403380660e843838d49024605ac51e8efb099616f40218e7303ca1ed49ec87031c5e3bac6fa8e4f0626266c733893305f6372a019c1230abe0e841dd87b903d2156c2f88707147a00cc2a3809f00be084c7728d131aba3cbc6ff803f0b7a38049758e350862020c24c8f090c1e377435484fa84270e840198dcd15260e8401985f10e0e28f42af8547013e017c109891f10ea23fc2dc846709f2336431a4213874216e41dd81230f7207a42ad855f1a2e33346728cf9008637fc66e92eb1c6a10cc30b84991a02020466b86a90b25017e2f8821300be0e846e68cd280bf0e84827805e842717c41d08d131aba3cbc02f95012609027e23384f90abe289a02fc3a1010a00fc2ac855f1896027a019c12302d61c1c51e81df0be2157c2ae8d0907420f349ec80331da6132c6a0403387420f2c09181e50f6a00cc73f8eb31c7e37d41898933047e378a019c3a10776048c0f2855d0f6a156c2af84cb097e28ec6668d4d006637d49db84b104260c4c2cf8101004a24cc21c8d231a8a017c17d8085131d077e9ec812302d61c0c1d083cb0246119c27c87af02c2077c2488549245e13042dc85bd172a3cbc2f88eca8a930e846b08d49097e15220efc1230f6a1e9c3d781610e6a1c0c2af855d1a120e841dd81e50ab6077c6fa84b1095e0c4c08080250d4e167c49984391002358451d8d411a9200cc6918d450be2084c17d805f199a23ac01f87f09003157c2ae81231a120e841dd80432d2a3b4c77d8e7f1cca378c77385f104260bec02f8d17058e1fc604287f083bf0e8423384f90ab2156c7878d4d0b7a1b4c02184cb0ea6) (ReplayFast.packedGroup 6 0x54c24e3c9c7183e30342938aee8017002ca9d4dfd87e21b8a6e0cdc1165d2bf657e8bbc9beb1bec2f64df3a74e146a6f8c663226d379e6098ba915d23044b9f8c0c9bc71bbc1df4b67965e2d9c5aa4ddda1c6453c11c9198887b45348a5843d227924164828f649b9f43247cf4143859a050a6e5c6e305e52cfeb4e8b3f083210549004b3f9f66104c7df447b88f62cfa6e4c58d0b321b8a6e2c09513d911de01a8e2e887b10f423b9711261129963d7941c920b3e8c7d08dc51f3d186e86e90df14ca4382043c61b010e10f475289049b8b10f4b7083ea9b871ecc9b84dc1843e2d526d7cb9906363dfc5aa4da9ad462f726cbc39b0b56319c14e95a694cb10f45324311864a0c446c9c7dd140a558434e87350cba25226c8c01d045928263078a090065363e50b854c892b04fc1cd86ff161e125402d81170a1d362e1cd961f09e21bfc96c805b2656143a6c2c22f1b0a08b2287c1d909ce143c25a4d8997b22f7c56b852f17b251545cc4d83882e3eb26bed0db236209547ce4d7b8bba1c026bac20118924f726b9cbfd1912105c7184d7180e627ca6b5c7d70f09358672f8f829abb3d9420a90dc9aa71b041774d5196c2305c59c844118010ede3eb83b69a9b010c8294d49862634f43d187b32581351e2dd90d09a8b2e641d18bd89a830a744f44d3d98ce0c4a69ccc67290d34de7ac84151eb2103c92590970986490a68bd3c32d66345a699c7cb279e5532698c24d0482433a695c92511913496120906c9a474f5caaa4d1d817e02f462445c18b7a1704b15913a9a33023c22d4d178bc20ef2624c13513a9020e1cc805b01063122631d2031f82102c90640a781ce03b402389c5014e318a689c55f1291343e2af87509a031f5c34e4cfd884a4e9a67dc7d72eb133e60ea81e701e9261e3d0898699e7183c2014ccd999a1212677c6d10459339666e8427031107ee0fd81b88ef3077c1de476f8ede1de266ec0f101d200ca66cc1d30f6a4ba266bcc6700b5334e034823294eb007453a4ccd89d60ffa654cca91e7a105c81f4cc78c1e0ffa662c6f5064a1c32660c7d507410a961488139073a016c1528c670bd208ca65dc663052204e41ce87dd0dde016a657c1df046532a681c903d08223cea652c16105e5327e2638650993b1944265923898931d242d54a75802629d2622cea30df616aa548ca5514e22a44a158a9495fb2bf4622942b189128565058a148af3165c630417182e215e264ad0151e62105c8094c7f84264e9a3bcc77900b531ee63d84c70992481263dd1ff0996488263cc4c5211931be2f8840098d331a484f8f5d081642a2634cc69082e10247a94c699ea2104484b4c678dfa1be42d54c63934200ca314c62900b531862cf8700945f28bc6308fc7080e3f12630c40f082a489262fc39d13421eba62ec1d303c21ed40b64c4f83aa079c07e4c4d81fa079c7f14c4b83f206da621c7a90f761a72619d27d20423f6c2048fe889af3de461984d71f2930ce204840b1f2d308e3778734947f05440ae8032805300a451f9224972b3cdc81b4b9395f61eac3864b69812e0f9a5b2c2f91e890c262f4830896b3036c3eb89d90d392d2610e815f053a0c342af85aa963b1364582c3a50a892bee36e8ae58faa1e1256ec5c505e92a4e11989f3134a00ca53ac01f13e929962dc96e11261298e0ed8a5b83a606ea527c1ad034a00ca525c3f1053a0bd2522ca8b15021b245464a3fa466105c7e34a3d83f24b82513c39d053617845134a3b849e09347e64a2fa4623f242059226944f180c481c6ef02111f6e3ed890294371dc41f84a0989c20ffa501c16502a6109a4fec69501f127b60aa8167006526e614e83f105dd26ae4a48a148c871f743a286430dde016c04e865f13dd266e4f98032931f0434017475d8eae1d748da492787320b44213802e91df0654477882c923707540f380fa922f1e8c3d986a091df00ec40988031e9923ae2cb827a868b0a241a2828e91b743c48ad823723291766aae9592841f2e7c18e8b58801f46548a291a1041e17648d1800f233923368799199046e4572454c23f04964332452d3711efe17743044021803e008400e85ff1435222e7bf86090bba2e3243ad4b7075d1aa61a7827a8b371d0c0c4458b8c125be417d839904f513d6277860a877f0e642cd805a801f465c8cd85b70c2a0efc27a86a911de162c44b88b5001d21ce07d89df0236270240fc36f28f52016297852115b91c260c1817f005d056633093f4829b01340a68159084e1c24059819f03d12006b4294b315b11bdea7c85cb0ded1ff624092fc8287050c08d42b38caa0accb3947f9843e0c7c95247f188da0e8a3f7c1d329311fae1cd813f00651ef668196928f73177c85f47b5825a04d430247af84020304019474b986659ea0c6c42d0e96063422d47a7864658d23c6d51728d250d238ec5c31ebd1c56318824d049e4022384c019084e01344de80b28e0f016c307963c801314c400446d38b824c82368c06d00d200ca367c1db26a24ae433284588d8b16f4a0c46b38996236c9c282208bcb179445491128ca3194435990b9098a426a359c4b909764282328d0b5217918ee05c8653294118c687691eb04aa3eba30ec435086618a428b46198dc60d6435986b50d221a6402d4359ad521b8a000c00106b1183e0008a2e8be3000432845d78002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe544828d3717510e56154836306ba2c7a1a1c3c516fa0e5472141c3868625a40e143558df60294104818102d6238439996f9268602a4a7f827b09063a5c27594230bde1f8c6ce95650a3a02bc18c867101a20d6c1418af70c9a0d5421e89b70a1e2d345d38bb516de2ea4add8bb28a1f07bc1548b3d26662c54822443d878a0e5421e9344878b2e945a58b21173a2e8c37487c10ff10e5615481ef166a4ccc588435583860d0e4db8ebd158d070e5718aa31562070c5624181814a559424186fb015202bcb5c869f130e1984afd86450506036c4d7893f0302152a10fc40722dd0296a9c867d02d6143c37d8163014a036c0ab820128461ccc05680a901360a1c00896f9069e4e24a7a940f0f5e02fc13d892706a9029633e816b0e66080447085ef0df602bc1a1831906b609f41b79457043e2f1c5948bc916a22edc5b99627014a0e5432d873b0dd2155c479421f8bde4e7c2a6821f1d4a30a42988de6843f2ad4554821f078919f60b18ec10df6143ca9b867d2ace50946c282f5288a2cb49f7467d9d82537c1a186fb015e143cb6595370d3e058c338867d288a5bec598467d850e1a945ec8d1f0cf93b0637d850f2a6e0d0c338827d28ae058c6c28bd91a3e3b026c2cd85160d3b062d78c330f1e135c6348041262a20a447f931296632afc0148bd88a1f1bec14094570506537c06d863f015a02a405783430a1e508c9cf869502d62684a7a8c4f040224fca078d2d003e532c9d18b31157e0b441a84b31945e2cc2287c6fb0502515c14194df0c8a02bc1a1850f284a03bc5ec8baf1d822bbc1b18c289d8300a468fcd1f160d143e37d828128ae08040b594f5189e143a598cb31173e0aa47214ebd85522a9237dc6fb02d6522c05e8f7119f2080497c8cef06622d4cb7c8b068df705ac07c86950df53ade3c58a170a8927f614189fc98bf008466e4b7d86c62b761ae8b7c903f515c13f9412868715841a187d70c8e2b7405780a9015a207c06d975d1d663a0c75b93ef18be4f5cb7185c5003e285c0c44eb79d665be432385611d0657f2759c0db13e21ca48b64add8686191c147881f87120d0a2c5c3890dba33ec4f88d6a86870cc41a18983103e3adc05480ad13423acc0b1834f8d321a54a1180a901360a1c0088cdd069e51149f793d70b8a2c621a7d6f92ba20d3c1a48add0b153ace75b816b040202bca0794f5189e03046778eb29d731584a6d95e506be50acacc84209d6f05ac40f834301f21a54147481f868605ac40f80af04fa515c9cf8eb38ac2153474f8ea4903f05ac100834306625be407c948b25f21a5405e881e96b72cd410f8b5a9d63025413d4ead96de2b1c1b08bb49d4b34c47d491510476439a1a1c16b0686377e10a8b0696332cb417a46fb840233e437d4343840205ac47083310ac2058c1a183d928ea0f6ca4f896b05121644b0b9561002e3dc458c96a70d4a523425a4981a47232749f5865090df21bc5cc43439bbe02bc74f834318861a7c0ab8cdd02de03a4ab08163040205ac47083310ac219c4068819d257e2604b53828704261a944d980551d493a7e2b08e9e9d4b15842a685af0cfa3a948738f7704b644c2752c0792006093c7d44981a57e02a4057809b0d3e1174100816b11c20c64338835b04fa4034a2b822f28c2165c45584351d4a26045da4ea58cfa2b1258cc3871631377e1a18c43040205ac37dd2f91ee2143e6778b068687158419884f102c605ac100834301360a040089457160e4afc1168cef045e518400f8e850b3217a4287869713090d0e0b181570402522c67c92f91ee233bc31f94cb01f21a5c5e684f111c2014c4e08ddf13ca1bec2f6805b09b2046c1e383a506864e02220cb4d16462eac5cc8441174d3a7e580852b0a5a2bd274dc24d22613a6632e8b528ad31f14b2185689633355c7a0486f873e21bc655896905522c62711d2db1c453a5e9d18ff129053a4e07980eb00653116622805a9d131f745024e87864608b2742c21d02be0194a7a86d083bf08740af941d28ee261c0ef4e838fae0dcc3a28d6b0f120b7457c81870a8939fea2982010da21ebc1184a658ac643647b48241218925e610e815f040253d453249098fae1e22482c921046e09347c4461ba1b624248a3443d887a241411d861b21d519f62d7878f2a8e31a4619824f049a01047f7867d2629158e2b18979049a092c7c04e7593e2151a737c2150f56319c0eb4d779c0e08dc6bb4dddaafa39bc20388cda1de08dc8ac4433812e10ca454c8cd11523772739c6d1046134c66988f8b046e3dda687c17d1a1d39c628085429cdf55f47f88e6ba326101c8ca4e6793e21c9c6b54e658e8a35aa731c7ad0f1127be4f78b92881b10347f54d0f83ba26140bd8d0e9cc3132c26192289cbb04d4096802e9cb3103c881470987321c22729d1132dad393e967931493df27bc378870c9357197432f89aa8387087c0e14e4d843a08bc725c15f03bd39262f88cf29c8745f48d59147234e021c8d4418380ca51e4aba859903be1fac0c18519005e05fc3a847098e1227b2720c509270138fe28c85149a2743f47e5825524751c6638c8d129c6b1724371434d869a045416b41858e9e37ca0c1c18503061d42714c39b134a00bc0198115062d388e01783e70301387e28c8a129c2b0b5c1764e0385ea549c16b4e01975259946064dff8596) (ReplayFast.packedGroup 6 0x1a4434c898482e347547fa824d22450456291817081e703cc08a801b0c7e4104010864506460a4a079c01b01e6008419fd5612a610a4e69e8215061d045608a86450c7e006c0108293042a05ac9e9429382d634e208ac01b01e60084ab0816b290d03ce010801b073603cc7b89041022a163473f898a822b348c30440f38036045434a80eb01e65be43f5829306230a241a28eb08527045400d80f301d60e6c03e86910042515c9f7827113ea4f5c02e85c50525045608a959d0042006c18884992aaa4f82188c1150c8a4f5c9f74115803656740108917062e0e6c2f089df1cfd008600d839b04320edc19f86f50df60d0405780ad015203a407889a5006604544d983110fba1a44010805a86831bec19f83b700361bd41cd83110fba086450286910c02016c14e85ab0c560a2219fc6fb003604fc1db839b067e0d0c00d86fb01de0d04191800a86870edc1a095610df6006c09f839b05120d0c3fe85971ee239fc4c443418df612041db801b0d221a64b7c813f0736236c19fc33f19ba0d041a4828691b704fc1cd834319ba04541918d8a8687080414487fd29164be41a147fd843203ac74989cf012a2714a7247f9897a327c92d46fb843224fc166801a82e34064563817116dd1b5e7dc824d21e50cfe144833f051d162e352828888bf273ca0744418fba08643468d40887b1a3434985e11b2d0ede00d8201027e191410c863f18ce191c1cd961f06460b3416589e5135e4dc449f822b0d2e016c3a892db139235d21aac22725f50c2e127921481db0b64b6882c2804f56444f5401b8302006c3238027071233ec06d80ed27de0c2c499835481db006c3238181004e33ec1db96f90712036c02b939f01da02a405680ef134235d4b0984f109be0b1cafe40278036009c00d86470b150d5e1c48afa861702bc32387d7073a515ca71944527de09f407896e30bc244749eb801f0b8a285c67240edaca6006a041c3890515006e1ab80ed27de006cb71801f0bc2515c13e944501060604746860905ae171417740ed810606046da8b6300364e7c0418357015a06046da8a65103e03b407780e72afa260cb7c843d0dae3fc42ef95c509c2019ca2c8e1f00650a9608a803281070d5c057801b0fba17fc3008083073a515c33193ef08be0a0435096e3223a317c65d408386ae0a9407480f100361a4422e86fb0ff21f7418587fd273e18042ff80ad015202bc0c08db5048a1c6c2a3844101b6020c23c89a113c60174672444186b613b4220424582be091411f8c88854b0d5c05487dd06161ff437d87f900364e7c0c08db51152579418d8201281e1fbc4d182a4919b057c703824119211fe637d801b273e060453243c5878a2afa37dc01b0e4e0d5c05487dd061603bc35080e701da02b40c0807b02c22774179430b803618042ff87dd06ae060431f868d05061a5406d85ab0616313c4dc430b80360d5c141818106150d5e0c08357003603e434a960706a9117e139945686af117c1ab828e8cb70a1432d82c288bf1bec0c08db508be2d8a220c43d1aa2110474f831b2e922c4a22fc01b06ae1bec0c08db512664fbc3ee87fd0512117c38d81811b6a24cc9f7843d0fba0d6c22e869101d61fe40af84ed119922160af8239110923366a88441047e599237dc01b2afa06041ab8289003624cc9f786fb0d321a4407588cd2df20a2440f8dc516a5233638d87f9103f35dc0af47f980b637141a346fb830236d4144893327de10f437d945906de564a37dcff10daf22a413a840711b50d5e1ab801b0d2a24cc9f781811b6a1b5ca2c845f9152579421e831b16c2117c5ae46d78d2a18fc36b435780361a54349868d12664fbc0c08db506ae5bbca38850e8daf532cae0450f926622a446d8ddd08790d5e00d89330d2a55f42ff818104ea22a44ef891b27de36d41009637000e236c203843c84eb23348c9401b803609d4287953701de0a0c140898701b60d4c1ab8115127d09d600d81810dae0dbc14280db04ea4104a4580bf1ae91b5e00d818106de036c142827513920b4409682ec8cfb1f7439a465b86960bb2297cad3063e2aba00dc01b0a1f0604005401b80360604a9b828128ae0e521a1c0bd04f5006e0c0801b2c0e0d0c1aad04106a90d0e00d869f01d603ccb03956118860d0c1a79575257e515c13889c904265a9a21ecb6717310f762978bde878b5864756401b8302006c00543558402522c68e816c854b02fc624401b8c8a18fc03d816106aa1a3c34b80eb078a0e74389945704e20a9440f801b14961d421e2c181072b55d487c43558402055448d89df0f5e33bc1a7c18121f10d0e0c08343069e54dc6ef8d92869f581c6c9434383021f741a1828301b626ac35180ef00150d0e1a1904119f23dc40c082010f5e33bc87c4343868603ac0c086450c7e1f741a786d700f643e410a95752aee075c151827100361d421a7cc23043232921a1c7dd0302507c6ce90f88387191c1db4181814a191c0c0873302c6055c1c483b7069e1bea0c0d75d014b02940e187e329fe0824ab284830df602b405781810e6605aca7a959f01fa13ac1b78db9017e260c2a58d7b124e0f744ba8d02838754e405284830fc653fc6ce82092aca1bec05480af030217bc399942302d6058c62788e109d63a5c74696f90a9635ec13d934306aa0a1cada809d0a02070c1a189b7145e)) (q (ReplayFast.packedGroup 6 0x2df61db8e729697319c11393709293085c5a5894896ef006c24346eb8bbe33ca291c6eb0a452dce7b294151f3d2dc622c8a65819651da2b1d0e31f4a09448cc43c3878629942b1911696db0bec2d5431598ce0c525afc66d019a0a9a5aec5e125612d462e193d6969f016c2f887009697189c315809e967b044416b4b3586920622598d2151f7209548794b298da251da590c9d308a52b4e5698b7706c22f3a58fcbdf17320d8c56b4b15974617dc5d04b1397122ed41ae8af496132f642108b988e4b2c243928b71177d2b2e565840296232e6c5f7836315b52c3625e922896131c941b1835d171525b682f896c95ff2bfc88540d38abe034a28cc519086506de68781b695ff498c92791850936427a57bcaf72076065c8094ad395862b4a57bc199032642724d2c9a526292b2e9c085f09303073422b41af835e069c01947f98c423212152c76b05f506ae0d581a30065044608882a48ca3260432884c90ff12b163b383b713512afe83b84b920f92af672f859f21150a8e1518fd2956b0d8cb324905ad3624121c9c7c30ca60e4a555c629086d28163ea873491b7419450288da8c5318943144aa39546434a554c46b17a52a8e27f8f82954313fc258403b8076010c01f900e92274ab44894a4384b2092c8924a3b9a12571433483a8894746ec87191db164e41ea183c4a3060e0792185c30b21e528e63248c22934b01144d24a2f8c0e034a506c5fb0bf22f2a502d0651ace131c9504a018faa308a4fec4431baa3d524fbc7d50f0d27ae1cd8cd68e1b1bbc38649dda43a262a156cb5f29a50aa615482b7055927669b4805a93ab132caef49c98692374416b488584e622124e2c389172526fe37a83169373089c4a446078b2e163c30349ad86f60a3a4d2c03d0082404a4d1c17b1d612676242845b131707345f8959285530aa4568491392262f624c4cb99056e2f6a4c1d1a320e6132c8c9497986c62db24bac7170e46157cb11494f981a2a042388c0e8e4b2af457f835f159507560ea81b68e331c9438c491b8bf217ec584490b93a6116201dd027007641da482cbdd0bee2f6a479cb0b28ba015c32548e1aa3e270a439d66710e50aa61548aaa855b0ab455048dba4c6132492e48cda7020eda0c0d1bb2316476c359907a810f060493791b7237245248dd808722fd1efe11387be854755dc032957501820a8a442c2270b5521ce8c9926f21b121be2cf8e44903f47046e690e88ffb4ea42fb8b848f7f0a6439846fd8036006401386f90dfa2794ab043bf8fba0efa23bc4c308ed1ebe2408a0c8e63120439847a781b627da233c1f908cd1c4e3d18e6e856711bc15946b380861aca37dc5bb2b590b4e4a782d28def1f244ce4665aada280232ec461121516c624089ac848b09144664583910a207a291c1f127390636332818c8a1f0e743d744a7827e1e9a24ac7cb2795120e022953e869b1b041a644818e26006221cc4ff0b1e10dc012859109690ede10e8e4a869f17a402d4345898638ba1a1c39d08710cfe23596c6863f0ae4b2b4317ab2226fa16ac0db13b10b3e15a83a283bf310459141c397662ed43648ba88303437c87090c321c6021c86a411994862d3c18f8bbc81e711b425340a59cd64662031c0151471008615a8b988037006c24181c30036559424182090fc60084b5c869f130e1eec330864500c62f3407e959f292602bc05680bf01b616c4711854a80c7006c24180212d72197ca7f8209283a0d3c00d94ff04120084b5c865f0906507434f86450fc6029414180db0b62039c05480ad295e0b3c03140a5803613bc05240ed9f062f4a052c01b184201840b08483004202f4ace89df00fa05ac00d84830d3e1914b5c865f05aa029410c89e4814b0b546e54021803613bc010801b090603b410480fd017e27f4acf864529fe5594746860928ee0294aaa81812b6a0bba052c01b090603e4056820901fa036c4e0959f021a4f7416680a481db006c01084830dee55944c180ed01e6026c05780e702c2152c008815508bd03ce32286090bba260c00d95650906082448d959d013a0584275807d12e621ca076c0210c8a18242ee8e8d003653fc24c84830dee559410480ed013602b405480e70b060274079834d13d903ce30485dd130638a44d296d11c8207a2076c0210c8a18242ee801b09061a343f196ef28e253fc24c8c212b3a02f4076818107722d8c28740ed81da0c52010c01b090600840798af71ec653fc10480fd017e02a4056959f0bb6245ca0e8983062e06044ea40f38036559457b80211ec602bc104848301fa1974a65938929ea02fc10c89b30232146c2a5402180362bdc01080e7015e1eecab2898302aa273c2a5406380c638a2010c01b15ee308405e94ff1d31006e00d8021278a03ca08acd7d14763dac12d90fe81e703cc06d801b0042045431f864518ce54c2079c0f30506045600d8021067e006c0108115286e13c208ac1150d321a44079801b073604fc66e848126561254278411580360c9c100813f01e602a40578021068a036c49f801f076e191c31f86450502319c6a49457062e444c0ef94771d521efc3d083e706a62c3418c80af01361bdc0b58b311aca3a7c1a18114876f006c09f80210d3e245ca4383170bc205ac4bc43458402006c09f80f300420a0c13e869f122e515c18b8e8528ed0d0e75c886e8683) (q (ReplayFast.packedGroup 6 0x2cac0ff848f065e2b6206cd0ed22aa08ec7d740d781b2035c79d4ceb848208dc7b94a5b8ece1dc423946cf88b21b3c52d47199ace00ba0ffcf9103fd1c56ab995928c0b1c5489c8ceb1ef9166e7c18d251eb10a7e302829e8a53096c1278f7683ff0cb40ff448d94ba444a104d0c3282a45220ffc1ff05ce08221e3cad717a6149c5eb420983fe082419895d4841307fc06d8e97160d07fe0ff8283091a0f1c73980f908ba08241ad862f071a390a1e3c1ff14da1c6474c41ff8b3623e40ff960506620c8c11783c6858715b432841ff891a07fc16182811fa6166c47c84eb01821cbc43780af064608cc00f8323073a081463f816305ea25b42b682ab0a51166e0ff82c3015e0a0424682050fb235f4b0283310646166c1e34d7d8e5e59aca2e42c383fe123473982c30413082458342c3891a07fc10280f5017a1f6407c8e7305861d149ac41ff83fe2c1a1e3cdc1120a454a0ffc3c7091a35f410e815f040a0c8c74381ff06ce1f640998dd505e935f61e3848d043a057c1028323045e518447c85e90fb21524b5a859a878f2c1c18c8331078e0a04a2081631b965a0a1e3c48d064629b41028e4510de0a146be826f12d204cc1e34e45891a0a6e16987d906460e74102828505360a64722828c8e330b9416c871924de435c5dd90529d0b096c7f24209841203d405f8e6a83ff23e44378235003e01a4036836703fe2ef411e965c9ce7082497c4ba1a37a471425d91be93b315bc4ec4a7daa22517c24442d385a625f2536cba114fa0adc5364e29aa225d7c24448f391e60a0497c4beba882073488d47f7ac8212f4b4644a38072010c7a3448d89460a04246948b01863a4a311ce8524b912362468b07043a18bc53c8bd917b62e647258b2f0fa62102246c623091e0c94156848c8c471fdc251826f0c460a0413f864b2c462c1c596831917d6058c7148e7321a51fde251826f073a09fc10b8b0705360a640b481631d2e0c8c17a92bf1c8a56ac3fb4e99a1ba470412a8f9e8e3343b493791c48947128c583821d02be0a0c06d8bd302c6372c74b87189b970bd48b187bd1d32372c12d8f588e3323e438c95d49d5302ac058802e9d330bd43de8f829d2f1d9c3b886d91c812ef610e815f177925b66e58f5904aa25b2749c48501f13a1612a8fd689473a1425141fb83f6030c6674e8581f241047b88cf902d2583273fc45508a6032c8f84e7386d2236c497c24f04b624ba5d0c2b9056a2e8252ed441265616c4b47829e8947128c173828489470a14172848f091a510452e8e4b094539be8068b9a9cd723e4118448d891a4aac56ed38318f1270687391e304aa3ea24bcc9c1291525a64b48add12f20cd41b089689cb33f7420c92629c07444c116946100d2116a1e3c3c71c05288e0638a229c9736c49578bda9c934a5c92a84171ff113de3d284f69c8b044427c4e4397b62e6456b8f19165d1e7e3d1879e9beb0fdc6fa4e41876e281a6a8c9731aa2392428184969c5315344068a9582c6312a538c5dd0a9129565388a9506c62952711c5bf2b624c526e8d253251e12fc94b4beb97d22e6c5f588a714f5371e06d8649134e1e1a64ac7431b8d14a6588852895ef3ce47148af7082e42ec0c99048919b23341184ba59c4637445d24bef832e066464a45299a262fbc56d852917cd38be21293ae9c533f2c915841724752e96883910e95bb2b745d24e23a26a5bb48844de79ece3f5425d8fdc9a07304c5d4835f16fd0d46681969306a60d4435f92ee9bbf05f428a4db39b6637526eec2db0f7a19426eac22f19de0d341db4dd1898a12e489747b78f561ecc3db8c449427188450947bd8f7a56aa6c4cb1f1b11119e112846698832ebc8bc8aee88cf04fc23393b0835f06bc2a64635988218d22cdc22f076e1d1410e815f045e08b467783b7003a007c2cd4dcba0f24fa485b84bf213d190e31e8642935726ac0944dc5a22253b4925841124c536e630a8bc89b6b11e428d4ab7adb6191c3eb801b156d35460ed81e71c912adeba98486830b340ca7786a5030e2fc416881848a5f14bc190831b156d0a961528b8e9a9335246a84d97a98a52126c5d1bf1f52102c8e54d85840a5aca6bbc60f0066001c063802e9aeb1f5c16a86a09aa30e1c6a84d67934201ca6a4c1331a91354e63393709aa304cc5144d49816202ac6a0c9a1276134f669e8e591ed934f620384151edd34de30a8790951f100c679801d0311217e1fe83ff0b2e217a19cc4e907fd0cae52a8a8f0a522a5205dc0bb06560ce21c8ca8d150229a45338a8307222a12691c01b14bd157626d855c9a3f101c7a94d1d8fba006c68cd5030d39343e9d38d068f8b4b9c59080cb08050a563e2964305292e261a58b8899f72fc42a14cd7a36a46cc3ab91ae953318a499e414982922a62652c4071fd532466a98bbe991340bc20b8f3498f7022468c4c799f4a438c12a91d693bb02644ee4a9981962a6262fcc7b211231e484840bba40202ec7d94c43812610da620d30f07a53086049803285e30a741f882f0979f5484681961c979b153428b4427884e02ca574cae917520d745bf4bc98b764b8c98a4bc7884a12ba470c66311c12efe177907105ed2ef6097812284af092c12b8f72976f198c3324ba38026100a5cfcb9f06422fda5ced3d711492b4eb3c854e95872b0c5694b8b8d5e3e9a5c4c62b0ea1) (ReplayFast.packedGroup 6 0x126e24d801b1999126e0ed820103ba126c088801b0c16055c0b1816b09ae4be49a3949f06460cb416c965b01e256ac16b896d0d7a591c49b872500ae03dc53e93552d4d135e0ed820103ba126c088832305b226fc143449b803633340b1816b0936135c74d94f508fe0cb42e7944104fa0bd22e7c01b0c160bd41c4880d0b9e236c5808b251381173e00d890489af076c0b58201293e03d224dc32d0036182c0ed8e9b1dd605ac737872f0ada13ac06484810522527c2e7816306460bd41ad827d25d63d6c4dd86a70936241446d449b8c16591c56d8aff18d21e3c6e28c3309ae010424d8657195139be00d81db1d363bac275949f02c605aca7a856d16562cec7374eeb82d6080400d905c9d37076c74d4e6f8c16241446d865c97d339bc5f44ee989660bca664ccc926153b9e00d860a9dcb1d8403ccfab239a43a44a580789b7b46b48d791a51b7a46a203cc05900f13b763b38771169d2d5e3b9876913092b6e5cd8b5715b659f45f645c18b824992586c4c7161919765e98bfb181e302432e8c109db347fc429908c9dab025c21a4ed38e4e182a767c511086d3b2e96c8f7f09e13b263a1938e9d8b04441a484f89d831edc27347a7870e1e9a75ec0c917d538a61898e290bd13ae613e82ec9c3f102c85147a98f5253f251dd5c51476165c2ce8e1e93c7006c4f187df05893ab6aa3878f1b9a3a125fbc2cd0bd30c3c18985e928391cc63058b3b2d0a1cc25facbf517ed3a5e482919e96bf54f48d09223049e43ea153ccc3054e2d7cb004aad822e2ab258ac01b162a03e2556c0970a1a2ab259ac39b0fd6044459a4df58ab20b640dd817706460b5a294c5291be92cd604a8b3495932b241d18a0c9c2317d47084b15abee03d2506ca0d16292b265fa8e9715912fd62fd85f717e93a6e0b5948a926f24dc91e4e978bf22fda359d1c323da463c35990828af305e495c857915553a4e0f0811b14453a265378421150d373e6e790c91eda08dc7c24e859d0a4f023b0c76121ba16d48e04e878d9254aa73fc543101a1b2c26c8df28c3b187428a4e73898a12e48f04e59a886334c1504e498f02434a722cf9f01aa409a721c425169d35c62e48dfc986b12f48fe484190822c8a521c5510aaa155c61a46d79ae2354a12bc56304ae1b5a185ce4114860c2a720d1d721c6094c8cc4e298f664baa701c647199937d674d90029bcf1dc43b386410b9234e46a986b91c81056e1db8234829f056c026814f0266109a6f1c3b713c90d3e117946127020d3a6eac16b05ed35c65a48d389a7b477425f91e69a2f1bbc33e4937a12643fc49b92369947328c17b4b319662345c7fb82531ee5345e12e82512249242e049890a993b0d845c0497592ea575251cc6410eee28e262bc6011939308624c8c56924334f449044e386ce138a5e7c2151d2d27263528bce937f02544e44325864a26fa321cc210a3a190a632c06918c933963348df4993f1674744498f8432263a520c019003629020c1c21503052a4e10a8a9281e303c46724a27842a289a28fc5550a3d00061cc8000993b1f746f14c57ab02345a493c219124d2d2610c8b488c33171430c494b9296551a515c08f14550b262e482c893df036c4f74c2187963272321c3cb193d0ece1cc864287630eccacb83b097972f0c0cc819720212f0e84391f7032a40c25a5d2b5240926064c08b5e95ab2f0c53749658fb214ec4b24ad19426308465a41bda56e4aec6b881bc8df3166437c95a6959b547c11287b3004d048e10e815f02452b2662b83a317951ede3d187b694a319043248b4b140d1eee0fa8a508eab379c7fd41e783ce1eec973439395aa1d541c94aafa5ce1154334840287272b445648acd07262aba644cc89099212ec8564dcba57e446c7014d2588ae444c73f4ccda8ea001a663cc89251a130c8574c89a1664a4425e929498cb0a6411644f789ee5932048c09108b53136511845893bb27741424b0b898246ea479c46f17a50a7e138829e91e3470484091eb17764632003c16b000d1ebe36c89d28e632f645ed8bdd173223c45e844e3803256dc27140079f22001a146cd2d198d07fe6449026800f001c0ff8157051a551c398828105361eba398cad918ca551a003cf91000e07fc1468d650e6223e41008c4c8e6307fc146800701f20a046b2829b29ae2cea003cf9116560a340038283291602fc7b890410a1e0aa67438b06800f23cc14681ff000e0a0447c80a901d20aa45838323045e135c3c7886f05222c2ca208731086a37140b18c69093609346e542a985362cea003c28d040223cc0ff92f905523dc41008cf9208234b447c800699534934943840924d123ce146820111e62cea154c16318d200a47b88a951952064c15448f38c9223cc1464c65840233e47b88d2d0c1e3332146cd250e6634942e18c65190e0a32692c1ff051a09fc6928d6505362b641bd89449b973f7c7f784091fa134960ff8dcb2a8e349424795d91289372e3d78d25aa3a0a367c8828c94bb392472c8413082a4022146c1ff1a4a4de414689452a8e1ebe8898b068537510452e428d9a4a0a340ff8d6509d60326b5f80c9019a0ffa146cd25053623e4437848928825444066826f0f5e1cc4596828c853700642448e2928823a5c140829a9b834afc5834d7da13242c420b8f569acf598c8f14a5d94ba4cac2c692409a4b)))) (q (q (ReplayFast.packedGroup 6 0x442151c92f11b63ab45e9428d97d6364421b427b99ca11e2122ca4b048a378a12cd08104aa3d22122c28505ea292c8b1834b05ad08ae95f8dcb0aba139a112d1ef2385087e6c191c284032bc42358aee83f7172c00341e383c6106420641e3a4fe103c804418f9ff24a5c208927082e73224663412b8b2e2d4a08fc56d21a503f626e8c7e81f31d6c3ae91ec81cf47943ac91e681930a745c4805a814f136c1d2407b8ada363c2a24029805204cc03d81dd0052029c0578c4a814f0e1c014407d8c16181c3ef85c3132a28bc377854880f700a4064807b01ce029c06d81a313d901ee0648161019201ec100802900fa1e9a064c0c9005202bc07c40c9819202bc01440ebaa9e33ea064c0c901d503ee3d287ad0f0903ae014801b1e963dc40fd40c9805204ac0988029003602bc5188978818333acaf140bf83b6213cb8040bd8e8a1f643c240ad8be2100a054c0db17e223ac6da40958eaa09445d2403b9d0a3a62014c029007602540f181731782313a04ac03b0052080400d809509da13bc05480c10902032407e893f29a6055462c89130a8a271c8ea92130496448a054c09509de13b401d8029003602b403d807d02aa02f407389ed147602a448985a70e96117c89b859527ea43e2054c0ad017a02a40b0807d00f6025401d80290402047c61088a8817b0254056815500fa01ec277803b0052080400d89df01f634b405e8913023e2ca445440ad807600a4100801b01f203f405480bf0fde0e6c6244095807600a41008095018212049bb80fd127e05540b081111d72030407e8e290545025600d803b0052080404a839302aa039c07585e9043202b2075c60b072902b6088893e812b006c305803b005208040c7815502c253cc05685612db213ac4ef82c5051a24fc04a821f01d5025600d8bf70129087e1008bf6815b006c01d8029040213c40a08173031e05844ef80fb1a5a244c056952f0e61063e01d80f882e74ff4a7993dc823f047c1929574823f57748ba91d7048e453a075c01b0c1603e4068957502fe03acb0291272326467c8399023228a16cc23d84d7141a132c0c7875f16b503aeb42920704b208fc10f916a812b182caba95dd22ea02548eb40ad8c16012c684935709b241ec8eb858d23a6591c1ef8b0a807700a42c1801b02e613bc24280ad01d60554276803b0902273c75e403b803605cc2778485015a05541008d2d01d603bc03e807b09da00ec3038a33023e581c3848eb1051100ee00d817309de12140568155040253cc07580ef02c201f403d8c3d09da1c0c01482c50e12273c24b8545138e00ec39180c3138a233487c40c38e461c5c2af89a912ea19a43b385d280771944592803b237e478c8f3907f23ba16cc1a240ad82e613bc27680290402006c2428b15018602a405689e302a20e6c12282a900ba28fc9e28f7f2c3e1f84192818909660b7c6618225045606342d5827b050e170c00542a9803605cc2778485018600a41008b15015202b44f18a3f09da0aa4064866d1d7a446c288854700150aa601482a9273e0f0a1cdc2150fbe43e20b9c0290402006c3058173073604fc1c9807b00fa058407594f313da126cb6c84eb08fe15b416289cf0a32125c283860b120a143c12593ab18220c845d4450facb2197224dc39301d605cc09f839b005208042788ecb261608544e78cc9166a17920b9c39301d605840aa801b005208040b996d909d611fc2b6849b073a120415189cf0d4a125c5b185078c16241490f9211211e286490d449b872600a403d801b0c1608b487c4173805254bc1c9807b02aa03ac00d8485093608b4a7980ef02c2182c014817f02e6141c4e78905167638c2283c60b0a8a271c5b1915e89370e7424094412a22273c1e2c1cd1b9505ce06d960702e631ac3be8e488727006c30582a98052002a0bfc60b2c8e0464592919e81e31114078411f8c0e1c6c396899501eb116c078c0971d9e2612074c77b147102568938a0d0bf617e418d8b6a80530cc40144079812a261431586a88053055c0b583190402006c30580f52b7e001c196802901fa313c9a394f5018616bc2e780db050e24fc35280e909d60a346b2960500f103a62788913055215144e38b3b23a900a600d80f52b7e001c305815702c605ac18c850f0136004466e85cf050e03a4275847f0aea15b4191817f078a2624143847f0d4a026c00885af003600a43c78c6900824c544168829102623fc24d965b01e22b0456182b72bf208dc0cb839281e3010461980290ea603dc0788101023e065c6548f050c45126e00d8b3a878b03d4adf801b0c1605ac18c80d1120a3b920bfc0c907fa126c6e440e981ea143c00d95bf000e173c143815702c6026c0088cdd08ba182c0b5831909e2121419182dd0d4e1af40748dcb1eb607344c580230a1a141cb5394d102fe25a408a417f878a00a2074c01b090a036c07480a92a2205244ce89b302fe583a35ec01b257e544459d46a781ea56fc00d860b02d60c640688dc115923b922e7c2e701e9143e00d80f52b7e001cb84449b8f1218ac3a28eb081eb006c66680f480f3006c30580d1120a01e2154c4a9074903d607a8157093608040b1809b293e004401980bf0a1e006c305816b055103d6100816b162a03d407c8575003602f467c81570936143c305828f05120d1c5be8b0689af246c57185f715c1) (q (ReplayFast.packedGroup 6 0x11740f9862f06421a1a068c2b101be034440742b188522c4c1ad80db0562204c57942b1958e1f3406f845d15ae0ad4190807729ba25642798aee81bf10a4589835b01be191c6ba426381b6399a06fcac708522c4c1ad80df06320c8418d8af3168e1b743ea84ef198a3dfca01866f0ac9037e5638b8505761f4455d842916260d6c4af8869121a037c9d487fd0322098c34440df81be17e456b40df84c6257c15d8da501be2b9a131c46f15ad037e3ea86dd10d22434435888f05621a14552862f08ae56cc50b841f0a3a13f457640a188de1c0c33884290ffa0c844af886710d220c448680770142037c3c8826283231c0c3cc87d10ce21ff419087110322257a2b3d3a90052294c15d8471064253722b2c6dd0faa3ada0f8cac708522c4c1ad80db0dba13bc62081f10aca2bec8b689f7170a18bc28e86490c821bbc41085ef1f9e2e9c3e7856711c624340148a6f15aa50c45919511144e5102410c6490dba28141ec80068acb10a45898743175a13b45d58ac703e215842148b130faa2dbc36e835b15d23adc2b286472d01204e3ea86dd0c8e275c47e89f10d391f7e3ef87da90071f2c03b89628fbf006c2148b130c8e0d6c14794c5290a0a1c06d89d70fae1a743818c4114de58245cc84852df225fcae88b472a2222142e291628fb700a424747b7ad9a31023d7c4eb175513ce23e8ae6885310a4b0d8ac688530d8c60a40a3a63220b4401882510fa00f430a808508521e4405184f31041027634985c30036006404e82fb13f618223d4c02902ba054421346c589961b12145c0070515153e9eb83c280bf177c087958f09b212c42c887470a9e112402f47a780ca1de6023807e8ebb1ccc9f0470989fe0732375c09713d91b6e36896e28d9f1cec1b0943289ef171439380c3148d037e15d80df12bd121e3ea8ac5140103eea3a80fa837b26ecb0740fb871a527c147407d81f63402008c011071a036ca1c807d016202ac0de86490c820c9414083790c72182c55c86ef004e1c9c5df434d8d9e4d0a0dec0111da606f20eed1bb23b241ec8e780431e4906f603e838d0f1606c4008860b0e660bda03ec38d00fa170c147407d83ba00441c6807919ea00a455c871d091e392c1a6807d03f204c40b081bc869b0d3471041dd871a07540df801100fa33d20eac1dd03a9030e3b9876907e22db2008c01b00f200442438647071a35d204fd3891ad50046323838d051e030ca1c86610fae0e3404d801109ee45b417d809f28a1050e38084af028513de06184f72872026c00881ad034a02ac3308647071a036c3a2874126d21b6c019845b14421baa36dc0cd1e011b56540846d181913de33086470fae4cfc1c680db0f161e2450885c5134e28ac2ef8a6308b5030e32387d700360e3406d86d509ee1ea43c489f1051e02c40d4819f0776030a36ac647071a1e2c0d8828e89ef06c43238cf4818717149eb82e9078501e63ec80c309ee006c00c80790e121c9c36d86d513f1150699583c280f351cc3ae80c3026615dc3ec8541071a36ac0dd94d100f20a1a3aec4f700360064a3980c3026615dc3ec8541071a2844058941303761e2c2e28b8f1d1a17840bb89548eab171c9eb44f78266150427b8a108e5f0f641ed858d17450a9e153911a89ef51cc27b847f0032030c09985770fb21504384933f071a36ac05881bb0f1228ac0ed89f308b60fec37089a68e13030c39744f7a8e612242a0813312710afe02380ef0775030e1c594730a8204cc0618f410c8e1222061c755026651cc2bb87d90a820afc23f8019071606fc9df81bb29f2076c0ee8649064a190405889f309ee006406187090f5e116a384c07108920fe418a83f11db913de32484f70e111d5609994730aee150431092b913691cc646983d68e5f150499d4725974239cc69e47099b8e0fec22d41bd81b606f235ec03d006e3cd2219d353086606e2354c7e528251a9e51180270f665b2422d4137826e014a32ec0430b7a343231ec7d70b8a1d9c31e868d14362db2311c029101d17a66e780c1082a101c4908f87136d173e86b88572285172e23e92fc818303049a2448596ee12122d3c21d2a21165615d8e1112bd146623e93b28a1f4e540034507a3fe49bc87b433b86763aea1acc5c506b113763d28e6289af0e0c3ed449b8036522223dc01d002a01fe014807e88d3170c481940c88bf12e4369440d88a611640f08ad087371b249e6889e872b15b45bb8cce87271c9c30c434597b629e42348bd0848b0d14122819d82be08740ce434d873a0d2e1cb8a5e848b09141a2c6952872001a0a9c04702ca054c03f966d0776109c03094c28657005c00f807e864b191c00340cf80c2033a122c16b04890aae3e087cd1769091612285c92b7e001c32385d7153d0916122816329f2001c34b82830d1e292c00c863f0c8a16ac32382f505022c1c8b1848d076e0d3415584872b9e5764ab48577037636cc3de8ddd1c1a18741928ba9056a29541958d12864b551c5888dbc8557372ca208cd5045a007c15542c5a236116c0ed81d303c232043bc42a9a31a3e6412a90d68547076c74942458032333434b868f0c7e19141918331160e4afc12284871b96111c27d80f50f6e13c2122c323160e4afca3a8163063215b412282d90546434c4a58bd2848b058c66686970d1e2c1c191816900320bd4142824518ca) (ReplayFast.packedGroup 6 0x85421e465393a61f122aec55d19f90a963ba82a48c6b16e431a464f9b8e1e2a326c5df15a5152610b88848a43061c3a7964a890f1d0cb1d44578d46091434e4431871203da1d8c661075b006c08541e3886e242c218418f83c6063a169cbcb178640d40c9908c852f191c32480e11732380c1d683b100222ae414b82d317fe2d9a1d8c9e10c92190432380e11732380c3868bdb056e2f74482860b0642467a103c207000d0eb60708b990c8e2f6c1d880e11732115c56b81ef0c8e2f6c3e8862f075a21a44868521090e1a0c329854917a1121e1c485ef01c2278432386490c82464448284871b5d152622e864717b62784320864d0caa19d4597839d0c9e5104234827f236114860f78f431e321e543268653165e25f45e88b79288209946fd445781c22e643238bdb00f20e340148a79091e392c15d91aa87630aec1c2c02914f10b4e07082d3052d081e32483d883fb56fc00340e186f6491c07041fb8bbe1d72070c1fb14f20dec3178bdb199a4dec5ec8e4b03ea1f3c10381fd01360a0407083b1165d07f628e937b17b2115c56b838503fa2f7c287c52117ad115e9bd8bd90a5a2f4a103d37b17b21f3c0fa970311be238c48c890d28622cbc1b593972e0e2de456b956b17bd07ee1bd801b040e4db43f3867f000e07ec28794251629104e7ae84131ea10ea633484530bbe17ac0b590f883cf079c3e887c71859079e5d887c3176904ae095866908a60fdc27841539cba0bda095c66925ce074c22985e70bbe079c09581532da623e20a9c7d90a9215ea0a6c46f150104ae33492e7018e0ea40f384570b2e04acb278153029a01e46e495da809719a422985df0752115c02594a714bd012e2f5804b065a2512025c04b0785193ea8885eb29a5084e6ec84ff0b3e4b7425a8e09042518f622183948bf315b43ed4567a0ce159c2fc8f608c07023c00c804709c6268452745f9849a42122f9ca7500fd159e8429067049605ac84845658886573a2adc62109fe397cb2a8025096a156c2c887770d2e56a2160d4cf0be6116c3d582c084f709ec622451f8b86580c3018a7111f101b610e815f06ce01a40368a4e89a7076c95c8aae899b1a8c3308800892b0acc02681b10f5110a629e84f0880f349c2608e2488034c2c5a492d8871f172403885eb0806137c2008d63042a1c8c2af85ab0d6a3a8c336911286f31adc07e40f983c20c4c66940e799ae03e4073437586ea2d2c910437586ea486425f91fe86eb4ad425d91fc86bb0acc02681330f510b3e0a682b382be08740b0816307850ac60818293832e131c0218127270a0f5a0f8c5c90c7a296a084d57f0b8a1adc4d740eb8fc6507a06fc1f9005200641ba952722ee02c44d040cf826613b4277817b03f200a400c83752a4e45dc0dd80eb016212cc4d0855901be27246dd85430e8a0de47708281019e2b9439587ee81bf00a400c81f906ea45dca9380b1134215640bd81bb09de03ac065892681bb18ac85f810908f2032414940a181a202841ae80dd06462d1c14b802914de07c49d4842916260d6c5cc897f175e03dc1598ae881bb037414b802901bd080e236880281bb0a5c06880a106ba00a453781f1275210a458986c715d2080c16780dd18821f7c158849529c61b943cc88dd1646297ca828b8c81bb0d740148a6f03da0d6c27580f717322eac5d686e70926149c96188c91196230445d880709a6135426784cd0396064c205840701b90b3e2148b1315d21b1c14b80d101420d740f893a906b62e1416784eb01ee2eac5d685272586232449286f717310b3e5c286c701a202841ae802914de07c49d4832f0ffa1eda101c20301a202841ae81f127522d1c374842916262ba414b835b056203dc159cbad0a4e0eac3d742b188522c4c57486c701a202841ae81f1275231043ef93d10bde5b6a101c0d101420d740f893a9168e10a45898ae90d8e0a5c1ad8b8517321f24374802914de17d46998baf0e1603dc4958bad1186080c3d7429781a202841ae802914de07c49d4842916260d6c06d8647170a33345cc87c90bea0ac45a386e9052e1b1c36c87712b6a2f3c6998baf040a15ec385848912522434159951116450a5e1ad80db08522c4c06880a106ba191c5c28ccd03e24ea43e482b1005229bc5cc846f0bea182c14b87d90eee31043ef92930a5a2ba2158c02914de2e6423786410c9218bcb0f8d5314a20874420429786b610a458980d101420d740f88647005233343058b8514de2e6423793a90bea0bdc5df82ef19224ff457486c30f0e37442b687de814310a4589835b01b602849d486dd0faa0cc415886490c820a5c2f78c2285631f5436e95b3142e13bc2a2429785622e140148a6901424ea45bc846f16de0aec3e8862f0d0a244447284ef2a9a3102050cb7916de00a453482b1170a0aec06881ef0bea11bc05083210c9e0a5a158c02914d203445b781ef08522c4c1ad864705624ea41c785ef059e31042758b810dce13ce3e68321056a37e2167cb7906b610a4589864705624ea40148a6916de11b419082ce871f0d6c2148b130c8e2d62158c33104c627ba0c8c1970841037e1ad842916260bdc6cb962881a303440148a5281a32b1c1588b8501a24ea42b38aef032210a4589835b09e603dc5768abb0e7a0aec06f845d071e13ac28f8aea89e72b1c1588b8501a24ea40c882bb01be))) (q (ReplayFast.packedGroup 6 0x153c97d87b51b9e316c1ca8d31098a131c2b3840705ce01e40508152824319141ec801b0fbe5764322802d0e06008c5b180210fc6198c09081c1073a4afc22b80ba8243006c3ef95d90c8e008c331802d0e060cac2f9804902ea03ac1ce93b90b3213ac9d38e35024105d63ef86630be6012400d832b2bb21914323802d0e06008c5b18e8d02d6101c2758d0f18b5008e3ef802d0e06120401186450c7e319c0ba81f727ae2e320fbc7df0cc6120431f86450fc60e74113816b0dad05d60ba801b0fbe5764011864500421f8c331802d0e06199c0e0d6e50d2a4f5c2f44175804619141ef81c1040d008e3ef87e30cc61a74011957d2b4a081a011c15f03ee1f7c00d95d9004609c43f193290cc61a74a8f802d0e0612040ba832b1cba13ac62d8cfd2c52186416141758fbe008c1388174840f081497441f78fbe008c13886632a3e1de43ef81758cc6547c24082051cba4ba2011c7df0cc6547c14487790fbe3364a21400180361f7caec8663090204a413794810542076c0e981e10002008a090c2c318b5008e3ef8663003657640948121057a0dbc01141298f5e2dba090c7df2bb200b43818b6300361f8c331897d04de0a8410e8b5d28260e6415585fb02420ad417f8b4c824317ec17f8a668003089c000874913ca596a000c22712ba0c34000402d805a04a401481f7065e17fc30087df0cc60484240829502ea3964139826f197611e4276839082eb00b4094873300520a540fb832f025200b43ef84810cc61bd41df8a690c0217fc3ee83a108f22a140ba8a6f040e0d7ca8f82f127461f1c664815f14fe29e454183e5150a1f743ef866315022f1c292849324e61e341ca862f2d850a56103802d025200a40fb832f0bfe18043ee87df0cc617bc24082b5173201dc14a86f50742547c1df847916de2eb415c82f1174e4e8c399832919922eaa194d44b111223144268ba885e3057c30084810bfe1f7433183a108f21bd4a208beb0e66037215cc7df09021f7433183a108f22e6422e84632d862e9c2d084011d790a560fb82b517321f7c14a845d08c60ab45d3429582be07dc15a87df00520cbc331802d025217fc72c826f0c0212041398cbb08f22eb439b89e90d822524132820705e22dbc0ba81f5172e554c56388dd10aa0cf41ad8960840f07dc01481210ce507de61e8128824300a40fb9375024107de094802d0fbe120419786630c0217fc4f88cbb198209cc72c4121825200b43ef82071b6e1ca4090866b0cde29ca090c15f07060ca46db812109ae250c0fb420782be12043318e7483ef5b8c1b39004825300b47738a8b05720ad46158a4d176500b63ef8207005a30bc0948a8b05720ad46158bb30cc6529c35495d906d6513c22e862f184e2e1c3678af2825300b400d8c2b056e55245d9402d840e00a43fe8295151a1f7c016863f0c8a32ec39b84810dde18bc331812908ba30f4537880314a6033c534835f0cfa20340fb82f08cfb0e743ef848106320c6c33e89b914cd203661e894110d613bc47294a92bd1200e61e836328660bc627795e8852b1f7c016863f0c8a32ec24086ef0c5e198c15a8c3d176a0bc456381ed0e6e1f7422b867d17521b1c2778531052a2eba178c15f0fbe00b431f864509021bbc3ee866303f20e1c099845710060bc42f98047036d200e331866788ae002a103c2070cce20063eb88a08ccf199c01487fd987a0cba103c7df0cc6081c333cc2b056e0ae45d994d71515081e3ef86670cc619ac2408a15040e1eb41ab47df9656348c59d47b189de121238ac44310bd168e0af84d90b451b2e0ea845a8c9b07a4493458382be00a40b383ba893715b4b5a4091ab260242203c4ef0dc50e7688f8b0687330384010405d82be06a4ac9871505320174091423f8cc2534c5b84153a0aa41d40a9824f2125054e1cc8f4f047e019401480db00c605ac72d8152847f0e647a7816b20ea41ac11f9086873341d412690548043008453c43978cc21934ac2434b8bf613ca123c16b15b1090ea62964f051d075624d848e833b37c487c415f82be06742c1415f82be55f44b7415f82be0754121834b048e381a1a5c24303aa17bc5fe8d6d24de05ac6b9424383aa090c0af42b38036115a0eac34b073a0acc7058399072e0284b6281d4873b101c1a5c39d00520d2a203c2b30d96349c5fe8d6d2492373441e8e3b080e32c471546cb82be38c411b8d9e8c4715b431e83950892112c3fe939909e2330c3ef87270e461cac31183c302c227b43d8869d0ef61534365838709660bb23fec56d0c7a13641ca844909be1f7c582844b2b7e28f43d88d630d961dfc3fe83c305d25b1454a47fd82c25b1462547df96ae20323e8c7b30ada0e5422496a68f8b1da43b983b68f8713647474455944611523ddce6121291ede1b48bb714c11ebe15a8a68882735f4b4c8d7d0832104a3cac795082a387a3ccc01b14f11e5668f8f568eeb3584869475d8b32587c119473d813601d422e8ce08d0b15b40da86848e230e1c1c4854c8abf16ac4d3855f0f111c3600f801700fd1bde48393348dd310e49688015002e2af235ac5bb168910d60498a2308691a261fa858726351a1e2b987730a991a163bf854c8d072d0445f41bd842e06f233fc5b9262d0a9e06682a6890f1f6424345cb8fc6172a33ac0c72d9d19b60fb80290f75060eabb8182887b) (q (ReplayFast.packedGroup 6 0x53ec105813309d607e418c8595037e06e4a9181db06b20ca417386508b2b055c0fc857b0f4a04cc27780790b2a0e7403581a30da24b9c95c859f2b9a1b3a368c59500d613ac0fc839d0346055c09984ef00f20ff42cc8dc90d9f37d417a459589d60ffc201859709a613bc03c84eb080637242cc83ff02ae0c640fc857b0f4253ec105813300661144a3784af0ca20ca627780290b2a2f4c0a6c14d181d03f60fc857b0f4204cc275816d0fde4f0c09e90bf1bda37bc2cb8599155e03f428b933c82b70ca49c0815a8cf7010433d4091a236024218ac047034a0c52365d5cb051116565e98ba91822303c2ca8a808d8300a400c844b00ce0482355c39d07fd1aa60148368869707cc1a543bb87760f920f8c77d01b607c233ec35f05d919ce2bb84728bdb53442f6855e8cd710043fc83648ccf3424ae28597075232142288400842715b41ca8c850d95057e0af82128abf057c2af465782be2cf21bcc15f06f103760af80dc8ab7057c2ad427b82be09ea301c15f0c0507c60af81f08a3f057c28f405f82be017a326c15f0f51190e0af86ea8187057c06142bf82be0afa27bc15f09ed02760af809c8c6b057c36d446982be11a2206c15f08190e4e0af8392815b057c056422b82be08aa162c15f0589053e0af814e8c53057c76240fd82be03f2064c15f019115e60af85788c33057c721460f82be35c22f9c15f12e90d3e0af834e884f057c21345f182be35422f4c15f1c5d175e0af89d8835f057c0d7455d82be15722e9c15f178d164e0af8a98854b057c152456782be2a3a2a3c15f149d14960af8d768a47057c5be451182be2ca227dc15f1595034e0af80d289f3057c5a744e582be33f226bc15f155506ae0af81aa892f057c314444182be1102249c15f188912060af8dfc88e7057c504447182be1dba230c15f19e510960af8a3e8803057c4f643f182be31ba1f2c15f195d0f7e0af8cee879b057c50d43bd82be28f21ddc15f0da10eb60af87068743057c549439d82be183a1cdc15f0be10e660af85d68723057c2e9438382be164a1b5c15f09f50d7e0af84f886b3057c24b435582be11ca19ec15f08490cd60af83f0865f057c1e6432982be0ef218ac15f07750bfe0af92e085f7057c17d429d82be0a720f5c15f03d507a60af81e880b7057c02d403382be00ca178c2bb08e25992166c38710b10ae639383588557057c3eb874305f50a860338778853f3a345234217822202340149485042e0a7c393800a853f023401481112c9d085e13e8ca30b8a044410b80470015085e014962e8223057c13e808d042e07e405889a10266350417686b9053e573408895d113461932088c27d05da085c058808d1a8209bc046815f042e26840fc8029054204440908b3d13ea01946e142a182be076c1dd429f82be1ae40fc80290dbe033c3918717037a03240be83ba852b2e345b1427589de150a113c15f0a8d07de1d6891283df057c501964e805b005401641d783da07bc0e0c02914dd04a636c86e10b5504860af81f9133500b6012829e804711bc2308a7e804313bc5d74001800200a4595832e8003293400087df0cc6006c0168703024257a40118b6303825104a8882ad04ca09bc22e81290042091422b81f727ae2cb42e282f506b60e1c1c4900d0ce62e5c563402182be075c01187df005a1c0c000801b02420704a8892bf288209bc1568b630042198c0058e8d0d2a5b8c2f093d7003e2e3c2e384f91f862234631824d1f663ec402286ab0cae2efc3888fbc83af057c3ef802d0e06000409081c1288209c401195111b964bb406681d70a2227b20e0c6630036042c242941f25824f5c0e088a88047048400d80010fbe198c01687030902008c0858485283e4ca496096f927c24f5c1aa81e1062a07060b580c080470c8c00d87df288209bc09480cd06aa544400095e9005a0484381822708ba008c3ef82710cc6547c33884811cba587c0e0854913ca1a742e282f729ce0d6c80689cd13a209d45da40238fbe00040168703064207045da80230dfe13c2113c663283e4b045ce41c1ac3e198ca8f848129c6191c1c48b59090a5104a8882710a9239749624121805a0704190812083831f5c3d18bb50046048600081210059008e4e889cd00360004af48671005a1c0c3ef848106322d8c9b894872c3e37fc11382cd02522794470852300462b1a090c121038109d62918ac68383006caf48a6f03ea1f5c5da8c5b073617ec01041758c2a18d2090c01b2bd21f5c3d087df056a2a34b9f8a532cc204a42728c5a804702c49f24001805a1c0c3ef80012daa54445a885ca8003006c3ef95d90fc6198c016870300020cd40118b6302421a7499496f91d1a50e40ba832b0be629d43bc804912660a3c0b5815f0fbe4bec0ed86632dea57643f1801b04ea13ac1ca8d7b274e316c02d85150c861dac3a841758fbe00b438180230fc6198c090869d28725be4b7a96e52bb22d8c00d80210ce205d4631888d049a3ecc7db80451b7105d60af87e30fbe198c090869d02ea17142c6802d0e06008ca1c8e8d2652006caec82050382334c0fb84eb18b631fc16141f782be0b940a7828e83831f7caec87e30cc6048434e81750b8a50e4994801b25f6373c3da839518b634c426284c70acd05d63ef802d0e061f8c33181210d3a50e4746932900020cd4aec801b27ae) (ReplayFast.packedGroup 6 0x3b444498f1281d7124c13d850508f214042f580ea807b000401e428b82c232ca105c4d90e2906ae223842482ff4c7c2e8403d82fe00f408841a7905e236201eccdf1ade16fc01e81a71c5a51d4709826712ae2094416887d10f23b441eb8e1d097e156c71341a7a97251d470941a391de08320c0c18118fa09746d0418184a6094465c417f82220a040d189571bca35bc0bf80ef191600dc48788250fda21f42158e1d0aca3864a7c813b1c2505fe0d18d6f02220a0c4ab82811bca0604a7c817f091e384c71982670b86209443e842b1c3a33544b295a8834706041408555005253e400381a3103a092c41b41a38506123c2449379288213ac1574183898a132c6a741818502044404b869500023794719817fa9f235bc7098045121e20943f6887d085638742b28e1902b710242e840978002255a049d1610886024c04b8673090904f663a92d70cfd04ee2ab855500b2102c1f7412b8126190a088c0011c79030eb7c8e8d01b6291c2e289cb018503ae58782c481bf1a5401485c30c4256a4244848f088e11143ec864308d232d43a182fa8123100c22882fe80e7075434e848e80970c24183400f83f2003c02580df0ada01cc5dc81db02f604cca4f8ded02760f6c00a83d90b1e10dc0489475051101ce06f800f005207e42758575027604ac2b6804b026613bc03c801900e6044405880ab0646361407582c32b9a0e1c80e843714c6446c0c186a681d701e409980df005207e42758575027604ac007847d00e6044419180eb1b0a02ac058856d09de062c00c860b0b060cac3bc83692c8e068c03286a714264cf4ae6908123d6039c8ef865d2381044624d80de80e7037c2b696b52b5e037c007847d005207e42758575027604ac2b6804b026613bc039911b022205ac4a28fd90fee05fa088c00f01be00a400c80ab016211f40998d41000e0e1c09980ab016200a400c804b001e13bc27580df0aea04ec03989a10ada07e40dd8a6302f602441434073a67a165c99e8c610b25003e01480190302037c244800f0cc607e427784eb0266012c2b6857502764bec039951f027e048405896b480e71224b6e86632bb204ac03c8073282618d49eb8e8d02f64dfc6bd805a80e7122403c86950c1e0b0c08c845700025b9c8ca400f8266037c2b68b75027a05e40bb8029003202c4017807300ca05ac06f8489034604cc03c800f0dfa0e4c17b400f827a05e40bb8029003202c4017807300ca05ac06f8489289e068c0bd856d027604cc0fc84330aea003c347867c801f02c4a4f802903f213ac06f8575027604ac2b6804b026613bc03c800f02220a1a007c2c302321edc0074073827a05e40bb8029003202c401780df02f607640c0813b026615d4025807900e6081c1a7413d8302037c2b6813b026607e42ba807908020dac3f58033078604f41b8815a830304cc06f856d070e298a095c3590ba611342448663025504ee09982cc81bf04cc16680de81d70e049bd40df827603ac2758029065612c409980eb29e6037c02584ef120a0004b42965917a504ee06f84f481d7037c277860b02660b3402584eb01d603b66b280fd1caa0f6a075c0eb01be00a4ad78a6c81d7037c025813309d613bc07595bf2d5a35945ed8bd317ba17dcb2c40eb81be04cc2758079031603ac25984b1095e005c00f859910de0f6c51a86b311e25a1c0c040eb81d603b207ecd6528b637da076c04b02660e1c147949f01d903ae06f8029003251d40038d4881bf03f407587e30266037c1038d9d160d04aeb3b946d096103f606f8a4d0fc6386c025813309d613bc03c81f9005217bca1c829f2df23a34257812b14be4ca432280fd27ae0a042d8412b936e3e0c5f68a7b17ca2e6c37381f309e503b600089b701d9037e526804b026613ac27781f9005205540b580df29e61f8c70d94fb00f20cac18a829f2df23a3425880fd26521a8424c884300022d8c05294e881fb0274a93875081bf05ac0aa87e301d6261c35188431c9a09b205fc0012d09012e27584ef00f207e407e853d0ada15bc09580bf08c219a4b7781f909d602fc07e856f00f214f41ce84fb06da07e427580bf08c216341ec84ef00f2372407e856d0a7a15bc09580df08a2012c2f881331f0604ec18c8328827713ac07e856d01be078409986672761037e0fc84eb017e03f42b780790a7a0e7427d813301be156205fc0fd09d614f403c856f09de05ec27d8067017e129c2bc40bf826607640fc80fd0ade13ac03c853d02f613ec033816d00260f6c2b68cc30256260405f81a5034e076c1b2828a82571aac1fe832f02f64e0207ec4eb03f203f409581db08961aaa095c4eb01fa1c542ba813300f207e4095803308e60e7409d844909ca14541b884fa825703f42ba84eb00f205ec0be812b07fa4e04197412b826607640fc80fd0aea13ac03c817b02fa13ec033816d0632004c1ed835909de11f409595cd0ca23944194412b81fa15d4275807902f605f427d83fb089211f409981d903f2019c0b6831900260f6c1ac84ef0052006409585ab09020a7432881ab037e0df419441ab826606ac17a412b81fa11242ba84eb00f205ec0be84fb00ce13bc2c8937f094e13e207ec4eb03f203f4105896b17720f6c1ec81db02f205f4009858f086e2aba07ec4eb09de07e407e815500ce5714684859709a600cc228812a8417))))) (q (q (q (ReplayFast.packedGroup 6 0x2341b441b390fe107a057c111007a0abc75581b3060e06d4740875901b6069c24a8d3b0ada155c2a985550aa2384c05780ab01620aec61b8c5518a2267c62385470986288c2548e9c857700f42a985510a7e00449ba8a9b178a01f415d8c52860f0abc0d98307008e326c6c082af049a384a19ec82f066f08346c04307855e069c0d9856d022200f475585b70a9a1d4c01480b3011e023474a8de9230610ac43e88fb197a18ca157c1b3092a06cc0d3833d06a20db431e82af18ee102c69f42af834e0c1c2b681110aa6132c1578337081632b43418c7c866f069c31e81110aa60cdc3418d8686db06cc1a8833d034e15b4088855306da0e046538d430816132c75a83f31dae1a0c6c643f38aaa154426c8c3a87030c1c2aa855118e20a744138c17112a132c43f8c771a9604ec602436d86a2069c19e8395007a356c65f840b082e3b34791844b0bbe42fc2a38029007a04442a983672b1a3c1c45f88b9105e08346d34351834e011c077816b02aa059caed8426867b069c2b6855117b10cde0d3856d007a044469f8ebf1d9a132c157829d1d690c1e01c804318ed0b160008c8a858703bc2718603001e111c24241b3813633b40d98ccb013600f468880430222132c14e8cf7034e154c2b682af19fe1a0c66842af8aa6154427f8c3e853b366463841b3813600f468881a719a20b0c67f856d036633dc30a8c7110fa23ec14e41b389fe06cc15742c3808a026c01e8d11022212fc23042af813633a40d385530aa213fc38494111046595466d835119c60cf419b857317210a7604d803d1a2204449b28ce905ca339c0b0825118e5069e04d81110ffe069c157829d12a2132c24a895a855f026c3ff82af293e2542157c1a7022200f43fa85b70aa6207402282af0ec60f5c438887d18e21d9427f8c0a855f011423041a7822200f43fa8849034e0a744a884a111aa21dc369881c853b026ca4f87fe834f044426284c912a24ff44ad409b834e044401e87f50136212440e829d12b613240d1429d8eae0abc4a895a502c2224412a893a8137069c088803d0fea0a743b1881d0586254404d895b021e0c1c3b28aa109b21834937840b02c224ea161c29d0ec61ba4183876481370a743b1809b0aa615542a883cb09960b1427f8c3909d630fa14ec29d28b6254214ec03f104d069e08882c3034e00fc4138433053a069c08882c30aa20fcc01f85b707ae21dc46a84a110f620bc13d8edb26320db46cd41a788d20d641ff829d058604441c093fd034e346c6a7844d0941069e08882c3053a0ffc1ac846907024ff40d38473053a0b0c01e81110aa21d5c25088d911aa20bc480820d264635a40e68c13090e30320d3cd8d1db6350c25081a704190e0624885570a3a4ff437483811a8650e41ec94f307b6083476f8591194e005c41293a70fda323426c83fa88d30d641ff829d022211a476b8f1d117220bc9fe8d43041a3632234c35907fe0a741618111154e12042aa943929e6516c7818469195912064438883105e22d446a8f1d09420e0410693fd1a95118635a8f1c87ff0a7408882c30aae31d444c88d5094215441f983071b350fce2b68c0c860f155c166cc75260e227214ec111058616dc2ab829d059a0c1c1f984611d3a130c69d83ff0ada121422381a1084911862ab836d07ff217474a43f3859a0c1c08882c30b6e155c01f8827099610cc1b683f307fd10ce0008e26883f155c2aa8b4287e70c1c2b6848500520064087856d0aa6154409a8a23084a140c60f430788660c1a166c433060e15b408886c90aaa154460b84ed184d0a7621982c308c21d4c23983d90ada50e41ed94f328b6164400b829d07e6209498c8d95059a12021f9d4f30aae15543f6887d18ea329c76b8edf07e639c473f83fa853b107c37483811e06095414e44738aae366c98c88250fda21f463a84991db511862198111058616dc2ab93fd08c211cc6cd8d4f041a21744128edb0fda1266553943929e63b0c7888c8d196511ce2db93fd0aae0f642b694390dd20f6ca798591002e4e9c26c848108e60ffa240c5511b42361c63e841117b111ce2db8557041a21744128edf1d6a45946534461858604442db93fd0aae155423084c31b2a50e410683db29e63c0c42e8825053a3b5c3f68aa708d30fcc75f4461a8b6352a219c111098a13242198d3b08af36047098161049a326a226c1a7263110ce9fe943929e6346c6aa825518ed0ffe42e8d42858700f42198f2305863aac6d394f304aa32fa042c0850aae154c1ff4433807a0b0ca1c8eaa87ff5c6c17f42c3822216f401e84331d9a113478384d9073a3b8c13d82c3098a356c9d78f171ab21664281815d08c10e7626c844307fe290c55685770739113601e84331d9a04442de84bf04f63c7477188b50c7a21dc4b38f16886700f4219840b197e05ac73d8e370496369a219c03d007e04442de85530aa25c944568ee31e0e10cc78b8967098a21c443b87ed11aa04ec29a8cbf032a05846ad44338aa615442b684ff17e50fee75a86e91d850e066c68d9b0dd236521bec17f26d50db62a9855109fe15b460f43699bd210ac74a4365867a17a49de84db0a02016a1acc0011c250d3e753841119350c1e0008e2c85ff154c2a8971e859b13649d342c58ffe1d944a885bd0587132c13d42af8aa615444b384c521810a763578cac84f7) (ReplayFast.packedGroup 6 0x35520d0c09700ae15dc09181931da221f44388073041a00f40e38d4f0972352c0d08d550b663264b928c77081206ac69f41a18326015c04b81a10079071e0c98057012e083401e84c709823bf40e38f110343068427596ac838f025c02b85770326083401e85b31932541c65984091d8606ae26c8d090896168a0d0c6b70aea17141c9872726be1d0c764835509b60d020c9c30700ad03ae260971c80af154c2a88c1f0326025c01e8623032603ac04b803d035614042a686870342015c0ea41a18aa215540d08c16835706ac2ab85511802155460b80eb299e116c0ed83a4835715442ab8c01032603ac04b803d09fe1414222844307221f6c2a88c270aaa305c5878b61000200f4363879b038e15341bf8baf063a0bf20d0c4db00b5064e075855115de01cc09180011c5a0654694414580e6048c0c981991a9d03ae0398b75007a05143bd8543007a05142e48d5f00e6025c2a888d7034219c434b83990cc208e452081e901d506863bd848f070e355a0a2c097007a00040a286231c3105161e7853f11ae15446068bd9028a00041458097007a0e4c719414580e6025c10683cb007a356c54b84a90f860e4c76684091e4504c6039820d1ab6131c78b4073807a07ac0d0814500e6155c2a88c01141e0aec098944d03561adc37089d28357076c2ab8551180200f435b958f08b504c60a28551034201cc15d868b1706303408e803d0d8e1e5c0e481c70f2630a40d5803d03d61adc0a28551141e155c600810f275e06840be8130857700f40f586b7275e043c0a285570aa2300450781a10a060aec2a68131877a04c451142bb83d605142a88a0f0aae300401e86b70ef61dcc3bf8365162e274a0f5c1a1028a01cc08e8097007a155c2a888d7180230340f582bb0ed2146c0ed8623299e116a15dc11d00e605140d08551181a07ac2ab8c0111ae025c01e854d0c460b020f5cdbb0aa22e0c01e86c70f2e07240e387930d5a377c61481ab85762bba0d0c5530aa2307c0a2c3e9012e003c039803d0ada13ac47686ad023a00f436387970392071c3c9855511da30246128c1d1b76327449e4073812e06840398145088612b4000803d0d8e000c3ce879b0f26155427584ef17aa306460d85f50d0259ca0a2cb3300e7155c2a88c01012e111c01e80732af614342124073812e110c22281ab11ae00f42a883cf0cea10b450781451d82139c2e287a3005201ca0a2c1a10aa2283c00088d7012e08341e5803d03b207440a281eb25ea0e4c157d54717b106ae01e80970c4206ac2e487710d2e192a0d5c097007a0abc22281ab11ae18842e483370efa1d9c06d8492866f025c01e82af088a06ac22184470c4217242a8864b0ce21a5c520860f0dde03d421242af8d4a0bac14241ab8c42025c01e85c9055e11f423f962300321f643be8767079a16ac1db89dc8343025c2b68097034206ac04b8485060f15b404b42bb86c224f2157c2e300790a2e091820d007e10241be42398ef61a4c34687270c1d02166ad8f17010a3b8a106c03d2b7e0d62105c4bd2e3907a630f877b072238d20d3c029091102be2e880af1971041e35881070949060e31081f11ddd04beadf803c81cb10240bf87048137188c01ec09b007a0394a1c94f319a25c5c68541238002337a088c18b0a710396a4f803c815f155c2aa970e807b069c04d803d022202bc01480e5025e060c6768eab1d42132425d8d3b1d3a3604091882526cd048e3f6887d024631c474a4123821e231c10581231d22107c6df4183825e039405781a7007a044426284bf1e2e3bf46cd9367104a1fb443e813b18e20c1a097c0e5015e04bc01c818303d208e4128820c847302bc09780e5007207a401e81111e2e4d9c4129415115e102c11c420d822216f41eb887711aa00f42a98551055e14cc73d875b05ca3a2a0c1c0af025e039401c8111030608341a888af047308e478e803d02220a2c15780011c6d0a2e0d3803d1e2e3bf414e820b1db50836057812f01ca00e40888825041a07a211cc03d02223b0c1578ecc83d300f40888d9b055e369a0c1c03d0222353c1578d5a825f00a4057809b007a04442a9855119da3aac75087572e323a54097882511a214dc0c588c7066e34ea097c09b19da044401e8eab015e3a84b8c8e950eae00a42a98551030614dc0c588c71a7604bc19e891c8307044401e8eab01ca23644178368825f04444578f1d1d3a1fb40d3803d1d5602bc75097191d2a039469d812f04163a42097c5570aaa016434440e580520064057809b007a04442a98551025e33b47558ea119361d5c0c197191d2a138c0c580e50a6e34ec19e88d881cb154c2a8818b033e06a429b81e911a221f445781b51e3a039474e4183825e326c0578ea1022213246d6412f815e044409784c50516060a097c2bb00520064057803d04723c5c659836d1a9e366c022829d1db6023c463819f035204bc0f5436d807a02bc78b81a70222010c14e8edb011e27f476187a71ba6107c443882f041a366a11cc2bb007a04441b68043055e32fc01e811100860abc3d38ddb02d639ec11c8da686db0db41c0cd1b02c231f21b6c03d022201141578d5b02c232fa15dc111015e026c68284c50cee0aea1b4d3671b010abe2de82ae86a3102c09d931f0d890c1e76d839d1d850aee08885bd013600f46888d05055f1cc425041b5811e)) (q (ReplayFast.packedGroup 6 0x361c002800d0006183401e872700ae3b0c34280c280af001400680030c1a508c748804500ae3b3401e872700de3afc35b8105148e3ad43a986cc80df0014001800d28463a4401e845f10e222bc07581071a7e0b8c7234003800a000c7638cf10125000e047809300de01d40018b30811f01bc0498075011e060473c408f811e0954049408f813602bc04b8093001a155c2a985551b4236546cd8417011e12e468d804d17c2279c5f28be707f2110c71f40af80de024c0578da104ba35e2057c09300ea01bc47a8464812f025c049406f812601bc04bc12f1a2a3a9a037c09300de207412a889080df00f42ab855501360ba40378f111aaa131c04b8f0309b21f0c618811708960daa04bcda101d622d443b845e80df00f4174809b0e56024c20b8097015e023c6a784b900dd02be6ca824f1c4d025e006803d0aae155426c87c317c613c400b802508fe003c0594093800a00f42a985510126025c0b58ca1127631f404d82e9196631dc26386d310ee235429a819705ce325a04bc005001a025c649883700aa39b204bc181012e02bc129881c815f025c00280af04a6361a057c0550019025e002800d1d8e224402a8cb8812700f4049958701bd024e006803d2ace326a02ac0550109023e2609723108902160778019008e2684b27800f0d821212037c03d108a21c4457810705ba34ba018c06f003e01340cf81a90a49001604b8031000a024c106840b011e03946538c71010a22540d98c82811f003401e804701de015404780b2812700c404b812f001a044407780552c9e062c0498ea71c26360411b85b5015e36fa06fcea702d639a41298d80800b0014018809701be0394317810502230444204840b19710446097834e820b00a401e83930d6e00347ad808f071256dc25a855d01ee1a6424740e58062025c09780e51d56326c02b84111d4d039601880970812102c65c8057197d037e0068097007a03bc271808f00e502be00680ef0032011c0328161005e34ec6c081010cf5024e0188409000238ca018c031000b00142194031825e00c41ac408f80220e4a02ac08901161002018c0310b6602bc0ad4031812e001402a888311021fb446a889710e20fac6d0809307d600f42a985510e4e0e4c02b87531b4e16e463880310222037a018c3eb07a600c46c6800d0aae15440478bd917a211fc05940df97a600f4363879b0f26133c45e892b0e162f72049c5570aa6010ca8383d10afe16e426384230126015c0068ee302be3c5a049c00d01263b7a02ac5570aaa04ec1f78055058a1de400640af8fda21c41f589312a0e0e02049c15f1e2101ce3d3826c800b0034002804f25a600f2002c005012601cc00681050aae15540148d81015e010498a867b104a062c3f6887d115e06d4252964f0b0e326c02c83f4815f25442dd85b51d56015c7534093800a115a039c00d007a559c69d4005800a12e4260849100e6041c458887f012501ce1f18073081602bc06f82551a35037e06f800c815f003405780df892a00f41718e56815f00f42a9855112b635546978d4f0726171439382190ada0e543b487730fa2235c5f9818d092501ce05783e3001a00f42a8809311021fb444b88f700e616cc20485d502c2256c6a780ef0ada1a14ad1816b11ae19c469a8de1161e083c2fe40af801a31dc24a8cb280e700f406f800d02c2256c6aa8d4f00ae0b0c6ad8c711a85001600288710fda22bcb8e8092800b00f42a9855500e65c74083849f093a00142c083d50812102c05780df98ee0b8c64740af82c2256c6aa8057126a356a039c8b110fe01cc049c15b083e00f404980af1cb6058469040af82c23552049c41f0276320c0428cb9081202ba042ce5b007901ce458887f083e04ec01e80e500e632e472d8c8280e70394458887f083e00f4039883b1cb62242039c04301ca22c443f841f001a01cc3d38dd680e7107c00687a700ae24d46ed4057839200f2006c09700ae15b40988085012e048c106803d0aa6154406f800d00e6065429a88d111aa22bc43b820b123e292409380931d8e1c9c0c14127810a025c766839d1e0d01ce04b808500e600f469f93370326348463b82491aaa00fe2e2872728790036091820d010a01cc04b803d02fe00346aa87270306356c48f81a110e10036091820d007e155c2a985550aa2065429a88d111b223543f6881510ee3c4c2be83f5001a049a06fc131010a01cc04b820d0246353c0a281931d8603947888029035600643f680df10e2247c78b4193812e015c2ba8085007a110c033963d284e0ce41f8833511461d0c37141459966366c0a282511ced051601e872b04aa3c442e293d71c5a08dc6e94131841a051426381311e22366c1278e2c826308340a284c709823bf40c98ec3007a025c0918727072607c409881ab110e20bc98c8d9a835700f420f8e5b1ba50516039820d007a353c25c8d4b032634fc0bf8d55028a23440d0c7ed083e396c6904193810a0e7404b417f841a16cc091803f081205fc1e94145807a01cc1068d4f012e0f2c2a9855107261d4c29c8145071211d2042c19300e6025c091820d007a154c2a880851db6350c0ca84c70a6a235443b8a49123e3b7c0e48ee2810b064c03980970246083401f803d1da2226446a81a1053a02140d581c98e4e071e34a81f1057106ae106812304f616cc0398f1105fe) (q (ReplayFast.packedGroup 6 0x18220a6c72d0e3604e2001c6e700050056a799439002a56fc1ed80fd07b251d40c780170b224e9c25a869f1b6213a4243817f029a1b24522846f185505fe522846f185905ce373834a81171a7c4c385130a2e076c9ef8b688113022c044836a802b51d400a40d58052091200ad43901aa0054a2d929d02e653cc7ff417384aa44b206ac4d90e5d0056a798015293e169200ad5bf01aa527ca2d943912d610ec1ec858d07b6004c20184d90316137c85f85ad002a406c8908aa70896112488c819322521d5c42e4015ab7e0354a4f945b12d610ec1ec858d07b6004c20184d909be42fc00a93fd02fe410c16692812e16113c0b985d7031905ce821817303024a320bfd49f28b650e44b5843b07b216341ed801308061364553817f059a060c942417f82fe411a0c9c56d031b11c40d7418ba25e4a7c12a9000830709547f64181a15a44840d1929082ff406c12a8f3e82bf1f8c28c40d5a93e0f641ed945b287253cc2c68013080613640af817f20363dd489580d50cf21e645ed415f87b6004c1ec858d08061364a79943928b6057c0bfc17f04aa093c5c5417f8002477a0afcf75083244aa027c04f016653e4a62415b82b2114a076c0ed1aca03f41ed83d90872140c00b85911be5052627693a6828f1dc402d4145800241ca07ac1db01e9050e1468dca8247048c20a8ca482370b4c04240f38996470206ec7690ee6016a042c0d10126021457586e70036294c06e8ac706962b5a06eca4d01a300040688b2b158e024c3e6802914a607cc1d78867124a02145758af112ee2b5a068c0d116562b1a068c321012502165958ac7010a024c56b84eb15de2cac563800129ba1fc4100801b14a5024e04980dd15e22bcc000811b158e13b4575814301a22acc376831b11ce219c4318851269e552c99780f281a32bcc06e8af10126046c563802914a604fc3f080d105e1050e06e8af1012600a452981f50f9e2b9c31d8ad6823730f457940dd81ba5cdc06e833315e503ce2d38aa481bb024c00d8a5300022b1c06e83190fe22b5a06ec0dd15ce1984563801b14a6024c579897100022b5c23687f12cca028407983bf0dea0c6c55940f382362b5c563801b14a62bcc3ee809328262a9403b80f28237024c563801b14a62b5c000846d2cca028406e8ae70cc207d457987dd12e218bc1d98af50c7e191462b8c230d8e0e4439b8e9f0ad1037600d8a5301262b1c56b87d3000201dc38f40ad93e2089a049caf309de2bba042c02914a600041cf8ad709da2bcc275831d15de2acc23686ff1bfe0344b32403d84a23e92018c331007a006c00c8d9300621ec202ac45b22362992018c0310d2231ec300803d193e1f7400d8019044e1c6c23c813917d6116c0ed81d3057e14441e1403180361f7402a82cf006202140d4819f075a1eb405683c319864cac2708092815b00f43ee87330d39021602a804d0c9900c600c86f1015a00c41b34055807a006c02a8025003e56dc042963d0fba007c056805b0036006400b89f3193e009c34e90bf0c021cccac684790786046c064848c80ab050c3ee801b003258f4056805b00aa05142ff860127461cccac590bf078608ac06e848c828b1f740a1963d007a1a720a1c06700e20cc41e140eb80e2019c07540ad8f561bcc056413b80c2116a09cc05b08f2135a098c00121a504be41585890fe5049e01b969082474954925840f1fb9048600d811180321962083c6b52b11015e02b8b08820b396c0b5801b0e4e17140b08b8f1d1a0cac14f865f0bba229415282c71c2903ee6ae90e281df0934120905081d7052424240df961a054a061c44907f902be14881391375012e02585228007000c972402f805e353486e402f808a010483b4027800202bc1c6828f071a02bc143802900320e340fc813322ee02c44d080af0186004407d802700f21d4c06f85970b3e18ac31382730c5a3404a4d80eb0ee606942a3805b01de00bc0a186ff046a09b2077c06b0196018424592ab2a8e0772075c38d0b2e0044014801903f204cc8bb89a114c6048413680e580ca4ba411740df805200641c681f9026645dc05889a1015e009c36c86e10b56037c26e8a63037640741b881211d6208a433240df8052006401386d90dc216ac00887c504d9030e36e8026815f004407d80270052006403c87710ece191c320848f015e282c1cd9685052d02be32380790052392c008848f120a475a055d4411331026e0f2852280fb0a641d04027a9ce009c1c5828f0c8e33341c5828f004f02c401386470716004403e40278716009c04d80af005233341438011015600644d0854718ca09b2057c09b1c064cea04dc13307160bda013c38b0052006404d80af06460bdc044838b036226f43cf8069004d02be02384a6813700a400c809b016204fc090409b8716004c00e81470a8e1e7c19182f7177a009a04bc7f7157e5902049c44b0065023e36a8bd280df198c37c94610785015e5ec83dd15ad00f602b803d000a006c00c87271355015e3958004807b001439580050d2a1a3c1cc801b00320034023966d0f4e16a44f2400d8d2a002a002c7dd0036006431f82830c8a1bbc002873508820bba002c005050253e43ee87330b420004202941f0cbe1334006932b04d90036ae78da3010d001600d80190c8a18fc3ee8695048a308a001c003000a00fc01e4005800a) (ReplayFast.packedGroup 6 0x5ac4db93d70c36580cb7c8087069a2c7a100c2e705ba56fc00382e923c647048d8918d21021d841584007ab7e001c00d82450ef6172439595b92b7e001c11c801b002e0ba4b2c808f0ade13345e941ef8e525ba48e590e707c607bc0028d8a83df49bc8df41eb9d1e3ba20f4c27d05ed07962ee93e083bb4f1c03396648393014c15141b781ee0b9c24341b587122592079d1eb01e642020cec323062d065e803825b049e3dea0b3c5d90399053e099804d01660b9412294c4808b0dc418a9526807300e40228f64829707d410141498052052a00ac45d0029004e0098acc828f00a40f741138e9a044a061c5e30185049e022812682170004700410180022c22078c43d273d03be0008d8881d300046a240db892e03c206bc0ef2699029606b8e4481370854233408b83c20de202bc029029d00d6165830e800b2cac0b0816b01160bdc17994e707120dbc15e800500020584045939521a602145d48035182500160b5816101160bdc1c494e72b2a4e54045816b0052006404d863f0c8a0014052800100ae0cac0b082f705e60dbc1ad801701b61a349eb869311160d7a06dc19d2d0a1a8c3f18b9f00ce4f1c5cc4005800a032468b40a58136542c3228029065605540b0816b01160bdc179836f04fe0a6c2468e5304da1a4c1af409b81361c740b0816b01160bdc13f85e504d9026e014832b02c205ac045809b0cde18e430585e11efe58c204dc0010052005cb428297004609b403294d31cd5015e9ca816102d60514014808b014a026c02b8c5f011d015e014816b02c205140528e4b021619ac02b81db02021144a738b1c81374e540b3816102d6022c04d8c5f29560ca204dc00f09d613bc9ca8029065605540b3816102d6022c07486670ade152c06d8d071a1e12dc28186bb1d1a026c13640a5a42e47ec92490f280af000417b94e70712029402b40db800202945e9408b839201942e4816b036a02bc0b381610052396c3d3832b01b61c8c38b838f09de05240a381b70a9a065c04580650b9205ac0da80af01b61c5c1c884ef0e4600a403187a703ca12120dbc387036d06d610a8599036a08ca06dc5c900ca036c0ee408b81165c9cb1141e583ca09fc1709441290e08b20f2c16702c205ac142865b05da0a643df86290801036e3b380650ee20f943be80db272a0c946f341b58b3e1ae469c4197832e17242f9816b039208746f880650f4e18fc38981dd0fba06d44bd87511bfe38e4aba41dd8eba1b8a0e4c19704d906d600d80190722345a033c0290ac206d4047852d00cd06d60da846d17be14ac5e941b5951a14ac54041b3a8820f14a8841b19b9654420d7d439035753cc00540af815e47c2068c001087e06fc06841a3960606fc04241a1adde26da0cfc575246906565d8846f14dd015e070805682eb07dc00b4159891e005a09dd0dd1eca105c8744139ac42281a092c5c30a9d045e3d582df0625032601480190fba17fc30081610e4e1c6c39981170d2a1a44056822708f20bcc0648288822f010c2ff802909da1c6c03186010fba006422e81170cc204e41cb4117805213bc085411384ee0d4a084d61500321152083c7dd2daa3462080c0cb08a20ea420140c180023e6a037d0d312e63e0a011c3450046300c2318a8880d7117472595850215019e01380848097444ca3084588087000400b403586762dfa015c0670275007e26c8d590a0656340358424802f0404a1c801f09da00d48dd80430202005c01591db098a4754265907b032a3e9401c803d136e3a3430596f9277a422c3388501239e02740ba91d880571c9c5c7829f221a0aac30540178086007c01a8101007a005c015810f095641ec08396f9113646ecb5584cb23b6042427b401f832a010c080806f003e044c08b810f020e13c430582050fc639f40b6897300960302083c19502021ccc12b406f808612cc0808195274e1afc7468639044e1ccc037403d8bbe1364ac683fd003e4e9c2c886bf1d1a05641134035a1c600d48cc8195007900d601a816320f504060ca8c78806b065463c8107008606547d28035033e1c8409281032316040436182190182095c2f0830305b216ac16b939f04f21ef2083c1951f4a00d40cf872103420494081918b23b6010c0d1810726aa03020d1d0e3032a3e9412a91d70b8e46ec4db8b268343067c39081951f4a00d4092810323160b7412b419f90ee010c0ca8fa521c606848ed86b7033e173412a91d70e4e385c30586e3002e2e3c155910c833f06547d291bb108a120c0cf91d6834321dc0ca8fa5006a010c56e80c104ae1ccc3aa91bb044223d44db4043834641ec87181a1032a3e94128919915ba030439987550085068e0ca816304ad06860ca80c11cb62b720cfc03f136d06560b581952afa39020cac16120f606541854107861632dc12b4043a376474c26081950ac6067c2e191d9008626dca054043a376065487184c1008603049aa8cc323161344083419fa3b6474c0ca8fa5237616f40cf93d70181067e3818476832b06540cbc727020a182a0cad1bb23b6492487141478ece051a0c9c66d07922b3a074c2970eee1db407481930b8605fa0c9c19328ea57d459f41938c8e17e2074c78101b603a44ca876d044d063e01481d4831b3b644298c34831701142514041808601041804123824658e20c1cded27610606113817f85f6)))) (q (q (ReplayFast.packedGroup 6 0x2f745ea822b83e600041d7886b111e0034a9586c7090e056c1e38b7925862f5a114c00d25f9089e0008bd317be2f7453c8e8717a90886a568b7882b300a47258158843747a48f5875723c508667c18118808b003402287a727c901161c3801b026607e402280972bb60bb4765801b0d720cac16b421580223a3416b959a841f011c330801b2cf507ee04b81f70cc207ec018804705421d2a0fdc0c9041d07de0fb81fa841f025c0068d1c82ab003402193b303ed025e2778155035e006c04b8e8d065605842758011028a4e9c8638090812f025c0374155812e0ee43f1800d09de2d8c0aa88430d41025e0b094f30002024408f856d29e6058427580910002083c7478096841f006c19540e192ba03820c0c00d265103d610d80f51056162437b40098e76002207cc56d002d00d601a856681e314ec1b98a2c801b001c322863f001a1a343498011030200143d583c30a9e03c42f0844101f21ce4a21400d817200320c1c1330305082e09995228407001c005400d800a000400b8007001907ee242804280d3004403441538f76054a0f8c7a309b6139207ac75901e9042e0b5859b03e200f4085812283e32974265841283db001cb1441e5843a544459c4053826a014a0ead0d30121065e0cb954283470004aa34095812a0dd20d0c135131d063647684b305dd0616093931482cf001c1474105809e0a3a07ac5bb1c9d02a600393e480d706340a240418082415a01fc425025a0622016c007050d0046014872700220b9c0c2860a80233b4c0088b8f0b3217140318406802300445c785db0b3a1c9cb7c859909ee17842ee803f0b8a00b42478699090a1a54082818501ea544404382dd2b720a1ca628167015228dc752402d805a392c021402d971e176c2ce87272df2166427b803f0b8a0614003802d010e56e4143816700d6010a008cb8f0e4e00446e44185971e17840c241118bc201a4304410d8916080a034c5c300c63e4455c860b00220d5c88a83890e8a1d0c17b82ef021a01a4a3b8135138501a600e806903121092031c01b00c604420c2c105078505d66428c4306d50506992931480c705040ba94390bde04141528063078505d61c480270d2a1f5c03d878a80c70004031415b86e639920a0c6952c5217845c780270d22006c1b3823328ee3834a42838922c502b6348801b003202b2085c4cb0f290356a25880b2749001e0038ccc819f14a44e0400782d6001a05cc45d00dd0276002954681270ddc4a34091812227fc000809d0172006c06a801703aa30f40a08c1317521c0c0858d0306c6033c0494141815a200205ccc0d17a60004607846b03e10276277809180023044048801b1502027400b8bd300ee0504606847d17f602e45268ba9034625320a0c01b15021f2c0fa856b11d221b46bf8a4d17510276048801b150202745fd846317a5027604e809101aa117400086610b9651d400281a117a5035600d808e81230244607802911e62a02048c02901aa02445d440d580522a0406a800f010a07b40008c11181e1f24b2381a3119e369432a8bfb166e54445e9821d00ee21d206acc0f181a00a454080d51752068c45340d5a80a027606a81410052024404e414181aa05043f3809c8283303c5548c0c81ab3044000801b0fc61f945408c0d1752068c4a98bd2813b2ea40d18c110f9a00040148a8103e60ebc43588e5013a304c3ec8c0d129e51fa04ecba903461d4c19487e88123000400b95d9091d01be34f806f000e05ac037c69f000a002a003c0010052091404880d50c7e058c2f78695013a07ec003801703ee13aca3a89b700de2f4a06ac1690c8a18fc33080d50d2a1ccc0f2809d0d2607ec0ad840d0a0a142c73e96a681ab00a41228140812351d40a0820b0646191c06a8091149a05a40c28e7d02e90616a0f854b030a083c4cb8e4d0a120f7a0c2c521030a061c3a786a509d65232107cad912d1082e3f18174828309b419182ad0415035613f80d50f4a1f8c34b801703ee5104136911308b2076c0e9832307bd035606a86610565035632382b30f5a1a3c00b81f71cfa13bc17384eb065e03b4318878317a5024631f814101aa003c0fc801703ee0ec42d096e904da287403885eb257202420a0c63f001e07e40b1814101aa005c0fb83b1081a08342d08429041d0506322863f0c8e003c0fc8163005200640a084ed28ea3b04adc8245002e07dc1d8806b011e2a8c206420faa460a0c87a420d83b6530a105c22d00d2012a101d2ab0085080627a81fd8052392c00081f18fb6005a0f7d04d1f55068e1908c1082e32f3ca88416586b651520a7d113047d0486172814f051d03860b180e10d2a0a1c137802d0e661214a888b1927ad038601680e12a220ab40b1916281c307dc021402d810e1714331873300360064b7c8e8d27ae00b4a8892fb05d2076c0b584f72b72298c242861d03ee28dc0b840879d660484b7c87d70c8e009c00d84852c523a0ca628287010e5214ae885c505ea2cb4a884087851e0a1cb7c817f27ae1d14a8895d080c7021c00d85c50e52001c01387d701c21e249eb93890e8a1d0c16e82e903460594031832b03120afa0d1c5cf0c36373c75287fb01ae040c149883d0b7243aa070c7d70b8a1ca43b4817e810f5c24003c5c92b7e001c0fe82010e5207c417482e703de068c34a96e902d626dc07082812dd2) (q (ReplayFast.packedGroup 6 0x346434179801a575201fc00d007d03f600680fc82ef001c0db416f8f6607c20aec00d0a3d004e00e801282b700344844155801a0b520a7c00d2825051e006869a8287003434e413b801a172a045c1d1011504be0068916824f00349c4407d80fa08c2092d2bf0285048e0ed821281d7025c2a040e5800e049206ec5b9052503362dd9319025e1e42033c027001e07f2013c387004d012e2fd870e804f012c0998067004e03340188c4b02fa09d2066c067001e07dc3ee800f021a1ccc9d940678096019c0d281f906d6003c0fb8323019a0f7c0999177021a1b2c136801101ba0bd2033c00f021a4f92025c0ef00961ccc3ee8133070e06fc018800f02a9012e033804b01c9019e1c390f502f205f400780ea80970e1c091845d21ea05dc09981bf0036298c007810d03ee083c02582151e660ed40338c2881cb0e1c87a817902fa003c07280eb83ee4bb40d840e5808604cc1c390f502ee06fc00782bb03ee039407584f081cb003c099818f037e43d40bb82bb016205e453181f9041a165c072816b0579048e09981f902f606ec01781b8811309e433680890325034e006871b01a5044e08680070771043600681fc81ff458c9cf40dd800e4f94058824500665be4ae882d10542003c0fb40d7801a018c68040c580220bca053c7db29a501c612d9476807f05840b1815102ba0f0c01f8d25047e053c03880c5055500fe05381612b4a058c1e185e102ba04cc08e8011008604b409a89b12df23a34995842502de07dc76a8085000252ac27583b903ae14749d780d7007e36ec24380a10336206443280dd1b52048c0e1829f1d76118c60340dd810a075c00080c1074e070403b8b98807f04cc01f815b0a95035e2f0801d0466238411840af8e4a0242053c16102c60f0c27784ed198608fc0fb408d990a0acc212408189fe208c2cf8c851886109201ec03d0dba0204278408983e608ba040c07904b61b643708011010202bc1364081805e001c07b8079050e5314124825b0fb20044136830900b61d14a60818905320daa01ec027007901060c58127008100f60178007050e020436c86e1003600bc04681bd007a1da43b980dd050a09cc31684eb0a8a02249b981cf014d022659d8158807b02340408011003600bc00380890f4253043a184eb0079024e1fb911a807b534404686e10db206f400d803d021a15240d94089800e1e243ec81fc81030b7436c86e10022006c0178af90e8a287c049811303b20a9400c911319ca2634086403d866a006c06e82b905620fdc086402f870e0004017803d05ce43b201ec2e5005e414c0a3803d0112065486e813b1776020201ec02f0d8e051c172905304fa4354160825b007a3d94a1180d70121020616c90d6807b17bc00390eb0c2e147418c821d28ee20fcb71825f0522435c17c88331e8a223c4258847116e20e4108826b04d2438427e8081044622fc27f90e4805f527c12d82e5028e0b04173827d041250ec00382251f0600bc6a3825501e600f40c28825105a03fc43c80d728ee08eca208395136d035e06b8dcf0996036211dc2d92dc60be49b59077238a2c9c7a291888413096c0a380071a8e0b0c11d8185104a03fc1238209282a00ec83b91c5107e5b8c5b29188848f096c0a382c3048e15b42fc801b0a99091e00b8247136e10547c893a30536053c6e742c39b9a3e7a160d49f05ce0b94113c00103a900a60148226820b00a408242bf805258ca0cac029116504a60148194824300a40904019803204a20e4c01903910af600c87188273006409c41078052041a0c9c0290325013e014804e829b00640a640158052005215dc0191d51084e0148212857300642f642b3803210d2158c0190abd078e00c81e2804700a4011406d805201b2156c0291d110aae00c8e5c854b0064760408f8052023a151c01918990a8600c8a22853f00a4522429d8032194a146c01916410a2e00c89ea850b0064249428180522a4213fc019144109ee014948484f300a41e4427780520e0a137c019140d097600c82c884b700a41b342578032274a124c0292b6d091600c89a0816700a40594243805229aa120c02914ed08e60148a86846f00a4545423580522962117c02914ad05960148a9c82bf00a4534414180522a32086c029021903f633088aa803300a400c40ed81da25cc07e411182821bea04fd19321ba09447cf408780023e7200dc01b0022057a00dc1650036021c23e8394810f0e24006809e8037057c013800d00360e2404f8087048600c408883c282bf01bc55b8165001a057c1ca4165801a0e243c584dd00223402077c323041502b61938b99064602b438187cd01de010c0148a7917b211f42758164815b082c11780ef0086521c15e8bdd09de2b7c2778001001a3ca45bd833b17f202b44e2422f80521bd453c8bdd01de010c117847d17b1082e09f820a845f1bd43e686ff005205961cf8da903ee08bc11340ef80020e8c077839f00860c646d480ad083503be077813f02ca0c64105c0452c69059600083a281df03bc000839f1b520e8a077c39f00022f7c077880528aa3ca44b440ef81de010c018800117be2ad41cf8165046a4f1416589692cc9059618c81330416011428e8165145108d618d8ab081df010c0188bdf0ac20e7c0008cab0a3a08d410580ee846b00042878caa845f003c5e9839f1b52) (ReplayFast.packedGroup 6 0xa2404c834702d20d0a019c04700661f741144033a87200cc01380430022012c3eb803f0a9a04c4047404b8452011a019c0471d1a5be4015866100361f8c10280211cfa055c2758175287232146f58033085e175c6bd83050391011e00d800d0b1500b6a6988f501364f0c5e6402b82d607ec04b802d00560124000804b008e5424004805703ba013a02bc35b2ea20282025c04b005a02140b581fb012e00ac0248145011a000402b8c2717b208e40b98c1680af06440ee404b82d600ac0248057028a01d404381fb012e024426384cb149a00040048101055a10840258c2680af00b4042800102d607ec04b80472a124c2c00482cb012202849f8804f8642309a023ca4d16c50116004800103ee309c5ec8239008a17ec3e680b703ca21d2022c001184e253411c402b80fe0184032870d176e011403780d703ee063c015801b001a10040538288808b00440b5801b01925be4abe807f000211ec04b81f70cc200ac0b087750121006e00d804708f602cc00d802d804e011200dc01b00e20034090801b009e01c434c942300220034017806700f6089a00dc04f2846015c038804f007e01040218011003600343388127025e038400080ff005a04ec033861b01b2373c06a8bdf01f6105408580f51f5903562a680e6805b013c03887332df2049c02b812f01c200b4ae8803f00220bd41a4806702ae05a412d827680af00bc038404f80e200bc013804f001a01c42d7802701aa015c1918a4d0036038c0c2882911fe039458f8c33257e3e3a072c671001202141b1863681c701c4013825b01aa00bc1918a4d003609b495f822d0f1e053ca58896881ab01c401781148187551c056407181860d749e180d5078601c4061835d293e0f0c88993c301aa0004037954708ba096c056822c81ab082c0fc83df0785030e00d8c5d2886085c0f486631c1a04cc13d40bb8266013417282be816b14341b540a7ab26061c0e6408d949a0022018c2050061021e0438001232500d63ab8034810f53cc060403589920332018c13f004205b2014c52d012100860b1800f89d608140078135025a13bc0a880210ada15bc0438029011a18942cb859f092e051c38080310046010a018c5970c4a0a8c2168cc3006900a604380210ada13bc0b084eb001e029cb6a8a4d01d6002404880ed00620e145ea8bdd00521f3411540a7810e00842b684ef025a04d400083b9014e008c00b40a7800213ac150810925ce330c3d982951d2d021e010856d09de00fc305402189de058404380e5010e00841ae84ef02c208141dc8b63051e5be40a8812d026a0b7c08b93d32a621e8c305814b11c20c42043c161001500c65268da8804313bc09693fd02c213ac007808501220084258816f1d1e4ebc25995310b32167c2c887470c12021c0bd848700622f7c5ee853118d900c659f80bb0aea00c2043c4eb0966003c9bc896517e2002401480a1167e02ec0cf803181861862010c35d27fa0244007808502c20dd400882eb26f22894050955d004247fcb8a8506804306645ca83c6801300c427780210a3a00c400780ef01422dbc5cc8085016a2eac5d986e70ada0244004853b175a205c1d5811d169a0c8c103885b012e53cc10080be804302d45d58b99006213bc5d985fb038201dc007808503ae000400487d91cfa1174043802108fa03545d34087806213bc5d9809100121f6473e845d014e24ac5cc85fb001e03bc05081c100ee02d45d595630d8e0e24a998005010d029e05a8bab17321b9c07781c100ee00c4007808503ae000440d88c310c2202420e80e30396135425c84c1014d002604880b517562e645d986e70bf603bc5b78031001e02145da81c30f82248c00440ef973200c40078085016a2eac0778bad01e22ed42778bb30bf61b9c3e0809103863bcc695870a81e303bc5d681c1173201dc018800f010a06041b98bb3012217ec29380f10ada0dcc01887d90252018c0aa814682532e64094804281e31d140ad94cd0c16001480140ef816a00c407880ef17622e64018800f010a075c0e081e7063e071459140ef816a00c404887e3030e1d3c1028bab09de2ecc37380d702960f0c18c817701de55bc5da414b8a460eec66c87ea81df24b441a8b99006213bc5d985fb038201dc0008319064609840e281de81af05ac04b40b589d600c2053c08503ae2dbc05093ec806300040ac8b990382029c0c08bb5175e11b40fa800103ee198401880851d5e238c403807701c602d405b80d7164500c60538baf03822e642368043006207dc3ee818103f204cc198820b008a060c1e193c304ea372c28283ba814f2ebc0e08b9900022ecc3e58077029625fc38f80a7016a02dc5a68ba70cc22c8c06b80ef0109035e33881c108da27344e8948101ae2dbca5a8bb4814f07045d78b9908da51fc471880703ea000407180b716461f2c38f8ba7014e2ec2010cbb10f921f3c0108bb2814f0cfc1f180a680d701ac0484015802a2b620c0c38900d313bc034810d06622e4a034c6dd0faa1c6c39989cb00b61d140c08c9100d23dfa0c0c6dd0002064c0c0878b13961f5438d805b0e86181c31c8f5f02b215b400b81e3051a008a0c0c4ef0219037e57b8bef01bd03ae07581f6826f06046ce40d38e5a034a004c361001102c6058813683270034131418b801a58920c4c113135905f60038b1a82f7))) (q (ReplayFast.packedGroup 6 0x284c006802d088e28aca3a8113000e01a403c812b084a046c6c28297023219440e380df0a5d004e00980530e8a1d9c3d5800d071200b400c844b00aa15dc32b802105e9015600c826f0bd6001c9b8405380261eac324800d005a006412b800708b6078406580c700a60c4c00281a10fdd014e3a287670712001c648401387120064137947500d21f643c380570736004a00cc3890c821f642cc80190c9d005e0068389005a19243a18965002e1114af78256802f1f641c4806912ca1d0c02b94750c92190402d828b066a0a1438085e70027000404e8296801f0e24006800f01ee25940b8802c801f0e24006800f00261904016951100aa3af409280930271004e1c487d929a2005c02985930025014e041801787121e2c37087d90f12534426e800f00f20a3c138873f049209ec17693fb0a924b52009c00d09d60a9c016400f8712001c3c5803d051d00363ec800d000e0e240c08e7d001e062c0ae8dd5040500361f680130fb201e40c08085002e1b1c36c86e100a61da4aec84eb0012075c1ec801100be02fc5ee875f0019017e1cd829d065d005e00b83890fb21e1405e809100f2576427580a1192a00840a94017871201e4082401388621f6429d857b03a6073c48a81b50efa017c21780010026005a02fc7430f0e1e2436c825d07ce19a41cd845880bb0c641dc84eb09de36142598218807313bc011401f800e007c00d8015002e003433c91c121d200e4a4e936a803f001c00d8015002e0034a4f867903de1cf48174015802e007c00a40038436000a00fc02b2872004400f81d5287226dc011801f0f7215c40b640359e923ea47b280351e6901667d78f49260a3e7a02bc5c502fd01560e680aa80a707343bf877b050d00360068bda809f0034068404d801a13d2025c00d17e9011e0068904808b00343544043801a182a01fc00d048500de00682408067003411a4031801a0592016c00d034d000e874949f205e47ac0d580070036000c840802d006a03348f184c30dd2477a016cd3723a100ae0068f90805300340fe4023801a056200fc35d003e000400b95a50006405c7b280fb0e79007e006860b0302034a009c00d0045000e001800d00263ebc31882511f22468a009c2e90022002a001d3fd0036004c7cf8037003e46fc3ab80030d9a46e2001c0290036004c00f91bf0eae3e7c01b85b70d8e04448bf802b204e4c643c88825105216142c486130c221fb447f8e2313261f2422e8e0f0d4a560c21d91b7191a016400183f48057024401587248053006c009801f237e1d5c7cf80370b6e1b1c00b811122fe00a413e91a526ce20ac48389db237a00ae087827d009a18b404c80bb04f60acc0c681a904fe08f402e4029814a54cc0a04027801a17e200fc013092a0a3c172809e8027009c24a800d004e006c6e684bf003e49bc014802b082a004c00b402b9f4e02047d140298146204407c401fa05649bc79a840b03fe007c81440278122003436384c50e4a3ea493784151ace362c02f80168037009c7d681610035009e0138075032d009e875800d04a23e448d0401b801a00a400d8f9123d1006e01580271f5a087c00d402b804e50e40cb4029804e3eb48d0825121d5009e006816b04022d7a00ec00d0401006e84191c321d601d45939033002247b2009c56d02b100360158013003600343388001004e293400d800d051e0d6c14482650012000400e8319015207b41b7808503ae0e9c4318855005201dc1108bde80530504a56815e804f3eb47d18f650c2a1af45e4401d802600ac00081af004e07dc00e843b003600343388f9f1f5a3e8c09e8f34803b0074009802b0786009c0fb8dcb031e06bc000802900aa010a014c02d00560f0c0148013004e07dc6e595090012007422e80ad001a041c03b8321046d00b601583c3004e07dc0098dcb041606bc008806311ea02442a680948053004c01381f7087606bc000801b001a19c48cb9193204604f48d04027805606bc00e83b90ada15dc013800f012201ac0b6808b18bd009e277803116c50076009801d1a4a07dc3f1802b006204da00ec02b0785004e01580270786011c0098443222600a401f92bf08a2009c015944329c604ec093802d0399004e0148047047e117400980ad08fa293402240138052011ca1c85e1004e00ac330801b00264e7cb7b80330c0200740c48b62803b0004b454013808e009c014823f2872111c008802b00360074a21801301320aac02982f3061a067200ec029008e1784013802b0cc2006c0069477003a00cc2c78b52806705342a74029804e00cc01493fd2b7e0bda019c0470cc200cc0a1404580122d5418d80e8806701bc3f287dd008e5b5422e8033015a449c0744033805600cc0d14029806600a2021c45d018500ce023844300dd00a6023802b005200041ad96d501fa00240ee82ae805306bc013c0470cc200cc01387dd0285009e01980b9008e00cc07e96d50632009c021800117b2002404280291955010e0238027006603f4b6a83190112000400483a3047201dc02240338036059c1c4801b0066011c39996f9088e110c0068289039a02d4021812306d5010e006803300360a240e680430f561b940b3835b0e6650e4023847d08ba00442f783191c0a0dec1728651015e0a045f48afd07820522021c01b0066059c34c8047088e198400680db00b6) (q (ReplayFast.packedGroup 4 0x2400286050552004c4ea803a8027001412c40038036001400c801304aa000a00bc009001e0312009c0051f5e006401a4003a872000a004c009293e005c17086b900260a3a00bc009002e05f417b805107c20a3a00cd439004e007a00bc00928720b640d54013821a13bc00c4009802600ac0098001002e001416d82dd003e117400e80f3023e0cb4000831900120e8c198804a803b0014a0a8b7304aa470200bc0050056551c9aa826c8027003c00982f70d72005400b8019821a003471a401785ee0a3c1438029001a085a00ac0010071004e00782e1002600bc0098283002a49bc00b4015800a010400b8001003600541338027105a434cae9401385b2004a00bc005013e093412580c08027000400b8013021a00146e6926f023e005200bc01300020434002805d2325004e2e08005134a20b443c8001013e373402c82511305001600b801d000a099459580190046002412582b5056e4f94147836f2c52004a00bc01700ca01fc024870d02d62caca79804d09d6330c0f580210496093cae380448043008412988728043596440f401d800a0a2400cc01d00e5005e00e826c802700cc01f8031251600da007c0010042008a006c00d0ada0e243ec80130f121d04a66800f2bfa00841c4804e80271f6400b83890c82004c21b80251322) (ReplayFast.packedGroup 2 0x540218001008e43a4001810d000e0034004800f09de05e417940038006005c00180050015000e000801b001200140078003051e0a1ca6282f5293e00f4008872b04da0aa408a8013003e00ec08180dd019e01b4aca8dc9016206b403e4003801e00bc17380030056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37818 : (runProg 6 (evenMask 217) (s37818,get4 s37818 0) p37818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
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
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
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
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h76 h82 h86 h88 h90 h100 h102 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3376,Z6873,(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z4596 u38 38) u102 102) u106 106),Z7649,(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1814 u100 100),(R (R Z5792 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2684,Z6344,Z2684,Z2684⟩⟩,⟨⟨Z194,Z3645,(R Z7092 u88 88),Z194⟩,⟨(R u86 Z1112 86),(R (R (R Z4869 u38 38) u102 102) u106 106),Z7797,(R u86 Z1112 86)⟩,⟨Z2066,Z5966,Z2066,Z2066⟩,⟨Z2880,Z6495,Z2880,Z2880⟩⟩,⟨⟨Z406,Z3814,(R Z7247 u82 82),Z406⟩,⟨Z1366,Z5178,Z1366,Z1366⟩,⟨Z2327,Z6080,Z2327,Z2327⟩,⟨Z3068,Z6662,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z657 79),Z4186,Z7444,(R u79 Z657 79)⟩,⟨(R u86 Z1540 86),(R (R Z5674 u38 38) u102 102),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2511 49),(R Z6195 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3223,Z6767,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3465,(R Z6916 u82 82),(R u65 Z26 65)⟩,⟨Z934,Z4634,Z7684,Z934⟩,⟨Z1885,(R (R Z5808 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2732 113),(R Z6374 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3686,Z7136,(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),Z5091,Z7850,(R Z1177 u88 88)⟩,⟨Z2107,Z5995,Z2107,Z2107⟩,⟨(R Z2909 u88 88),Z6555,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z481 u12 12),Z3858,(R Z7272 u82 82),(R Z481 u12 12)⟩,⟨(R u20 Z1412 20),(R Z5454 u100 100),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2351,Z6107,Z2351,Z2351⟩,⟨Z3108,Z6702,Z3108,Z3108⟩⟩,⟨⟨Z704,(R Z4432 u100 100),(R Z7510 u88 88),Z704⟩,⟨Z1617,(R Z5714 u100 100),Z1617,Z1617⟩,⟨(R u113 Z2535 113),(R Z6223 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),(R Z6797 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,Z7013,(R u1 Z43 1)⟩,⟨(R u20 Z976 20),Z4710,Z7734,(R u20 Z976 20)⟩,⟨Z2002,(R Z5844 u106 106),Z2002,Z2002⟩,⟨(R u86 Z2788 86),Z6404,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u79 Z334 79),Z3719,Z7171,(R u79 Z334 79)⟩,⟨Z1251,Z5135,Z1251,Z1251⟩,⟨Z2145,Z6025,Z2145,Z2145⟩,⟨(R u113 Z2956 113),Z6580,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3881,Z7299,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1479,(R Z5493 u106 106),Z1479,Z1479⟩,⟨Z2390,Z6136,Z2390,Z2390⟩,⟨(R u127 Z3152 127),Z6727,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z723,Z4498,(R Z7528 u88 88),Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5738,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),Z6256,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3265 63),Z6827,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R Z7049 u82 82),(R u65 Z115 65)⟩,⟨(R u20 Z995 20),(R Z4806 u106 106),Z7766,(R u20 Z995 20)⟩,⟨Z2036,Z5907,Z2036,Z2036⟩,⟨(R u127 Z2840 127),Z6442,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z377,Z3760,(R (R Z7207 u82 82) u88 88),Z377⟩,⟨(R u90 Z1321 90),(R Z5154 u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2224 108),Z6050,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u90 Z3009 90),Z6620,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4036,Z7340,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1510,(R (R Z5621 u38 38) u102 102),Z1510,Z1510⟩,⟨Z2454,Z6168,Z2454,Z2454⟩,⟨Z3200,Z6747,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4554 u38 38) u100 100) u102 102),(R Z7556 u88 88),(R u79 Z751 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5761 u100 100) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2624 113),Z6291,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3297 127),Z6849,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3397,Z6882,(R u1 Z7 1)⟩,⟨(R u79 Z793 79),(R (R Z4601 u38 38) u102 102),Z7654,(R u79 Z793 79)⟩,⟨Z1821,(R (R (R Z5796 u38 38) u102 102) u106 106),Z1821,Z1821⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6356 u88 88),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3652,Z7108,(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z4873 u38 38) u102 102),Z7814,(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5974 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2884,Z6520,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z434 65),Z3826,(R Z7253 u82 82),(R u65 Z434 65)⟩,⟨Z1376,Z5190,Z1376,Z1376⟩,⟨Z2331,Z6090,Z2331,Z2331⟩,⟨Z3086,Z6668,Z3086,Z3086⟩⟩,⟨⟨Z669,(R Z4332 u100 100),(R Z7491 u88 88),Z669⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5679 u38 38) u102 102),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2518 49),(R Z6200 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3227,Z6772,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R Z6950 u88 88),(R u65 Z30 65)⟩,⟨Z962,Z4648,Z7691,Z962⟩,⟨(R Z1896 u38 38),(R (R Z5813 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6380 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3692,Z7142,(R u86 Z276 86)⟩,⟨(R u20 Z1187 20),Z5098,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2122,Z6003,Z2122,Z2122⟩,⟨(R u49 Z2920 49),Z6560,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3862,(R Z7279 u82 82),(R (R Z485 u12 12) u26 26)⟩,⟨Z1427,Z5460,Z1427,Z1427⟩,⟨Z2358,(R Z6115 u88 88),Z2358,Z2358⟩,⟨Z3112,Z6707,Z3112,Z3112⟩⟩,⟨⟨Z708,(R Z4444 u106 106),(R Z7514 u88 88),Z708⟩,⟨Z1628,(R (R (R Z5718 u38 38) u102 102) u106 106),Z1628,Z1628⟩,⟨(R u113 Z2539 113),(R Z6228 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3252 127),(R Z6802 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,Z7031,(R u65 Z63 65)⟩,⟨(R u20 Z980 20),Z4720,Z7739,(R u20 Z980 20)⟩,⟨Z2009,(R Z5852 u106 106),Z2009,Z2009⟩,⟨(R u86 Z2797 86),Z6416,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3737,(R Z7178 u82 82),(R u79 Z343 79)⟩,⟨(R Z1260 u26 26),Z5140,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2155,Z6030,Z2155,Z2155⟩,⟨Z2977,Z6592,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z556 79),Z3886,(R Z7310 u88 88),(R u79 Z556 79)⟩,⟨Z1490,Z5596,Z1490,Z1490⟩,⟨(R Z2398 u102 102),Z6144,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3163 127),(R Z6734 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4512,(R Z7533 u88 88),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5749,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z6267,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3269 63),Z6832,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R Z7054 u88 88),(R u65 Z126 65)⟩,⟨(R Z1045 u22 22),(R (R Z4840 u38 38) u102 102),Z7772,(R Z1045 u22 22)⟩,⟨Z2040,Z5938,Z2040,Z2040⟩,⟨(R u127 Z2849 127),Z6455,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z383,Z3764,(R (R Z7212 u82 82) u88 88),Z383⟩,⟨(R u90 Z1330 90),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2274 108),Z6059,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3025 63),Z6631,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4142,Z7356,(R u108 (R u76 Z610 76) 108)⟩,⟨(R u90 Z1527 90),Z5639,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2478,(R Z6175 u82 82),Z2478,Z2478⟩,⟨Z3209,(R Z6752 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4564 u100 100) u106 106),(R Z7564 u88 88),(R u79 Z755 79)⟩,⟨Z1774,(R (R Z5770 u100 100) u106 106),Z1774,Z1774⟩,⟨(R u113 Z2635 113),Z6311,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3316,Z6854,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,Z6889,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4608 u38 38) u102 102),Z7664,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1828,(R (R (R Z5800 u38 38) u102 102) u106 106),Z1828,Z1828⟩,⟨(R u49 Z2701 49),(R Z6362 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3660,Z7117,(R u65 Z232 65)⟩,⟨Z1129,(R Z4885 u106 106),Z7822,Z1129⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨Z2891,Z6535,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z446 65),Z3831,(R Z7258 u82 82),(R u65 Z446 65)⟩,⟨Z1389,(R Z5433 u100 100),Z1389,Z1389⟩,⟨Z2341,Z6095,Z2341,Z2341⟩,⟨(R Z3096 u44 44),Z6691,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z683,Z4348,(R Z7501 u88 88),Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5698,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6207 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3234 63),Z6778,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z35,Z3510,Z6971,Z35⟩,⟨(R Z966 u84 84),Z4676,Z7698,(R Z966 u84 84)⟩,⟨(R Z1918 u102 102),(R Z5817 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2774 u38 38),(R Z6390 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u86 Z290 86),Z3699,Z7155,(R u86 Z290 86)⟩,⟨Z1191,(R Z5117 u100 100),Z1191,Z1191⟩,⟨(R Z2131 u106 106),Z6014,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2932 49),Z6567,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3868,(R Z7287 u82 82),(R u76 Z496 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5469 u100 100),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2367,Z6120,Z2367,Z2367⟩,⟨(R u108 Z3116 108),Z6713,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z715,Z4460,(R Z7519 u88 88),Z715⟩,⟨(R Z1653 u88 88),(R (R Z5722 u38 38) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2543 49),Z6234,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3256 127),Z6806,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R Z7037 u82 82),(R u65 Z70 65)⟩,⟨(R u20 Z984 20),Z4757,Z7747,(R u20 Z984 20)⟩,⟨Z2016,Z5859,Z2016,Z2016⟩,⟨(R u63 Z2811 63),Z6426,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z353,Z3742,(R Z7185 u82 82),Z353⟩,⟨(R u90 Z1267 90),Z5145,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2189,(R Z6035 u82 82),Z2189,Z2189⟩,⟨(R Z2990 u26 26),Z6599,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4006,(R Z7316 u88 88),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1494,Z5604,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6156,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3175,Z6738,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4519 u38 38) u102 102),(R Z7543 u88 88),(R u79 Z743 79)⟩,⟨(R Z1734 u38 38),(R (R (R Z5753 u38 38) u100 100) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2594,Z6278,Z2594,Z2594⟩,⟨(R u63 Z3273 63),Z6840,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,Z7067,(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),(R Z4852 u106 106),Z7781,(R u86 Z1052 86)⟩,⟨Z2050,Z5951,Z2050,Z2050⟩,⟨Z2859,Z6467,Z2859,Z2859⟩⟩,⟨⟨Z394,Z3771,(R Z7229 u82 82),Z394⟩,⟨(R u90 Z1337 90),(R (R Z5162 u38 38) u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z6067,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u127 Z3049 127),Z6643,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4154 u38 38) u102 102),Z7371,(R u15 Z621 15)⟩,⟨(R u90 Z1532 90),(R Z5656 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u108 Z2493 108),(R (R Z6180 u82 82) u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3214,(R Z6756 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z762 15),(R Z4576 u100 100),Z7594,(R u15 Z762 15)⟩,⟨Z1788,(R Z5775 u100 100),Z1788,Z1788⟩,⟨Z2653,Z6326,Z2653,Z2653⟩,⟨Z3323,Z6862,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z6907 u82 82),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4618 u38 38) u102 102),Z7674,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1837,(R (R Z5804 u38 38) u102 102),Z1837,Z1837⟩,⟨(R u49 Z2712 49),(R Z6367 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3666,Z7130,(R u65 Z239 65)⟩,⟨Z1167,Z4891,Z7837,Z1167⟩,⟨Z2095,Z5990,Z2095,Z2095⟩,⟨Z2902,Z6543,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z452 65),Z3847,(R Z7266 u82 82),(R u65 Z452 65)⟩,⟨Z1394,(R Z5444 u100 100),Z1394,Z1394⟩,⟨Z2345,(R Z6102 u82 82),Z2345,Z2345⟩,⟨Z3101,Z6696,Z3101,Z3101⟩⟩,⟨⟨Z691,Z4368,(R Z7505 u88 88),Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5708 u38 38) u100 100) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6218 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),(R Z6793 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,Z6992,(R u1 Z39 1)⟩,⟨(R u20 Z972 20),Z4692,Z7722,(R u20 Z972 20)⟩,⟨Z1923,(R Z5838 u106 106),Z1923,Z1923⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6396 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3706,Z7162,(R u15 Z309 15)⟩,⟨(R u20 Z1201 20),(R Z5128 u100 100),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2141,Z6019,Z2141,Z2141⟩,⟨(R u113 Z2947 113),Z6575,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3876,(R Z7291 u82 82),(R u15 Z531 15)⟩,⟨Z1469,(R (R Z5477 u38 38) u102 102),Z1469,Z1469⟩,⟨(R Z2372 u38 38),Z6127,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3127 63),Z6720,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z719,(R Z4476 u100 100),(R Z7523 u88 88),Z719⟩,⟨(R Z1657 u88 88),(R Z5734 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2547 49),Z6248,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3260 127),Z6822,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R Z7044 u82 82),(R u1 Z92 1)⟩,⟨(R u20 Z988 20),Z4765,Z7756,(R u20 Z988 20)⟩,⟨Z2028,Z5882,Z2028,Z2028⟩,⟨(R u63 Z2824 63),Z6436,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z372,Z3749,(R (R Z7203 u82 82) u88 88),Z372⟩,⟨(R u90 Z1315 90),(R Z5149 u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2217 108),Z6042,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u90 Z2998 90),Z6608,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u76 Z602 76),Z4018,Z7333,(R u76 Z602 76)⟩,⟨Z1499,(R Z5613 u100 100),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6162,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3195,Z6742,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z747 79),Z4542,(R Z7550 u88 88),(R u79 Z747 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z5757 u38 38) u100 100) u102 102),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u49 Z2610 49),Z6286,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3293 127),Z6845,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3639,(R Z7087 u88 88),(R Z163 u12 12)⟩,⟨Z1064,(R (R (R Z4859 u38 38) u100 100) u102 102),Z7791,Z1064⟩,⟨(R Z2054 u38 38),Z5960,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2871,Z6483,Z2871,Z2871⟩⟩,⟨⟨(R Z402 u88 88),Z3794,(R Z7235 u82 82),(R Z402 u88 88)⟩,⟨Z1341,Z5169,Z1341,Z1341⟩,⟨Z2312,Z6072,Z2312,Z2312⟩,⟨(R u127 Z3057 127),Z6649,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4170,Z7392,(R u79 Z646 79)⟩,⟨Z1536,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1536,Z1536⟩,⟨(R u108 Z2499 108),(R Z6187 u82 82),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3219,(R Z6761 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4590 u38 38) u102 102),Z7643,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1809,(R Z5785 u100 100),Z1809,Z1809⟩,⟨(R u20 Z2666 20),Z6338,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3352,Z6868,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,Z6878,(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R Z4597 u38 38) u102 102),Z7650,(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1815 u100 100),(R (R Z5793 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2694 u100 100),Z6348,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3647,(R Z7093 u88 88),(R u1 Z200 1)⟩,⟨(R u86 Z1122 86),(R (R Z4870 u38 38) u102 102),Z7802,(R u86 Z1122 86)⟩,⟨Z2076,Z5967,Z2076,Z2076⟩,⟨Z2881,Z6496,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R Z7248 u82 82),(R u1 Z414 1)⟩,⟨Z1369,Z5179,Z1369,Z1369⟩,⟨Z2328,Z6086,Z2328,Z2328⟩,⟨Z3071,Z6663,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z658 79),Z4188,Z7445,(R u79 Z658 79)⟩,⟨(R u86 Z1541 86),(R (R Z5676 u38 38) u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2512 49),(R Z6196 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3224,Z6768,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3467,(R Z6947 u88 88),(R u65 Z27 65)⟩,⟨Z935,Z4636,Z7685,Z935⟩,⟨(R Z1892 u38 38),(R (R Z5810 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2733 113),(R Z6375 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3689,Z7138,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R Z5092 u100 100),Z7852,(R Z1179 u88 88)⟩,⟨Z2108,Z5996,Z2108,Z2108⟩,⟨(R Z2910 u88 88),Z6556,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3859,(R Z7274 u82 82),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5455 u38 38) u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2352,Z6108,Z2352,Z2352⟩,⟨(R u108 Z3109 108),Z6703,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z705,(R (R Z4434 u38 38) u102 102),(R Z7511 u88 88),Z705⟩,⟨Z1623,(R Z5715 u100 100),Z1623,Z1623⟩,⟨(R u113 Z2536 113),(R Z6224 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3249 127),(R Z6798 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,Z7016,(R u1 Z44 1)⟩,⟨(R u20 Z977 20),Z4712,Z7735,(R u20 Z977 20)⟩,⟨Z2004,(R Z5846 u106 106),Z2004,Z2004⟩,⟨Z2790,Z6408,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z335 79),Z3722,(R (R Z7174 u82 82) u88 88),(R u79 Z335 79)⟩,⟨Z1254,Z5136,Z1254,Z1254⟩,⟨Z2146,Z6026,Z2146,Z2146⟩,⟨(R u113 Z2958 113),Z6587,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3882,(R Z7307 u88 88),(R u79 Z550 79)⟩,⟨Z1480,Z5496,Z1480,Z1480⟩,⟨(R (R Z2395 u102 102) u106 106),Z6139,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3153 127),Z6728,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4500,(R Z7529 u88 88),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5740,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),Z6258,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3266 63),Z6828,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R Z7050 u82 82),(R u65 Z116 65)⟩,⟨(R u20 Z996 20),Z4807,Z7767,(R u20 Z996 20)⟩,⟨Z2037,Z5911,Z2037,Z2037⟩,⟨(R u127 Z2841 127),Z6444,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z378,Z3761,(R (R Z7208 u82 82) u88 88),Z378⟩,⟨(R u90 Z1324 90),(R Z5155 u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2229,Z6051,Z2229,Z2229⟩,⟨(R Z3012 u106 106),Z6623,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4038,Z7350,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1516,(R (R Z5623 u38 38) u102 102),Z1516,Z1516⟩,⟨(R Z2475 u44 44),(R Z6170 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3201,(R Z6748 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4556 u38 38) u100 100) u102 102),(R Z7561 u88 88),(R u79 Z752 79)⟩,⟨Z1765,(R Z5762 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6292,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3298 127),Z6850,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3399,Z6883,(R u1 Z8 1)⟩,⟨(R u79 Z794 79),(R (R Z4602 u38 38) u102 102),Z7657,(R u79 Z794 79)⟩,⟨Z1822,(R (R (R Z5797 u38 38) u102 102) u106 106),Z1822,Z1822⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6358 u88 88),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3654,Z7112,(R u65 Z225 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z4874 u38 38) u102 102),Z7815,(R (R u86 Z1126 86) u88 88)⟩,⟨(R Z2080 u102 102),(R Z5975 u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2885,Z6527,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z437 65),Z3828,(R Z7254 u82 82),(R u65 Z437 65)⟩,⟨Z1381,Z5191,Z1381,Z1381⟩,⟨Z2338,Z6091,Z2338,Z2338⟩,⟨(R Z3092 u44 44),Z6670,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z671,(R (R Z4334 u38 38) u102 102),(R Z7494 u88 88),Z671⟩,⟨(R u90 Z1545 90),(R Z5692 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2524 49),(R Z6202 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3228,Z6775,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R Z6953 u88 88),(R u65 Z31 65)⟩,⟨Z963,(R Z4652 u106 106),Z7693,Z963⟩,⟨Z1897,(R (R Z5814 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u113 Z2744 113),(R Z6386 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3694,Z7144,(R u86 Z281 86)⟩,⟨(R u20 Z1188 20),Z5099,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2125,Z6004,Z2125,Z2125⟩,⟨(R u49 Z2921 49),Z6563,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3863,(R Z7280 u82 82),(R u76 Z486 76)⟩,⟨(R u76 Z1430 76),Z5461,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2360,(R Z6116 u88 88),Z2360,Z2360⟩,⟨(R u108 Z3113 108),Z6708,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z711,Z4450,(R Z7515 u88 88),Z711⟩,⟨Z1629,(R (R Z5719 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2540 113),(R Z6230 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3253 127),(R Z6803 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,Z7033,(R u65 Z65 65)⟩,⟨(R u20 Z981 20),Z4722,Z7740,(R u20 Z981 20)⟩,⟨Z2010,Z5855,Z2010,Z2010⟩,⟨(R Z2800 u102 102),Z6420,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3738,(R Z7180 u82 82),(R u79 Z344 79)⟩,⟨(R u90 Z1262 90),(R Z5141 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2156,Z6031,Z2156,Z2156⟩,⟨Z2986,Z6594,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z557 79),Z3927,(R Z7311 u88 88),(R u79 Z557 79)⟩,⟨Z1491,(R Z5598 u100 100),Z1491,Z1491⟩,⟨(R (R Z2399 u102 102) u106 106),Z6147,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3164 127),Z6735,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4514 u100 100),(R Z7535 u88 88),(R u15 Z735 15)⟩,⟨Z1712,Z5750,Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6268,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3270 63),Z6835,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,Z7057,(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),Z4846,Z7775,(R Z1046 u22 22)⟩,⟨Z2047,Z5939,Z2047,Z2047⟩,⟨(R u127 Z2850 127),Z6456,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z386,Z3765,(R (R Z7213 u82 82) u88 88),Z386⟩,⟨(R u90 Z1333 90),(R (R Z5159 u38 38) u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6062,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3036 63),Z6632,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4146,Z7359,(R u108 (R u76 Z611 76) 108)⟩,⟨(R u86 Z1528 86),Z5650,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2479 u44 44),(R Z6176 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3210,(R Z6753 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z757 79),(R Z4568 u100 100),(R Z7565 u88 88),(R u79 Z757 79)⟩,⟨Z1783,(R (R Z5771 u100 100) u106 106),Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z6314,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3317,Z6855,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,Z6891,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4610 u38 38) u102 102),Z7669,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1830,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1830,Z1830⟩,⟨(R u49 Z2705 49),(R Z6363 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3661,Z7125,(R u65 Z233 65)⟩,⟨Z1130,(R Z4886 u106 106),Z7827,Z1130⟩,⟨Z2084,Z5983,Z2084,Z2084⟩,⟨Z2896,Z6536,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z447 65),Z3832,(R Z7261 u82 82),(R u65 Z447 65)⟩,⟨Z1390,(R (R Z5434 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2342,Z6096,Z2342,Z2342⟩,⟨(R Z3097 u44 44),Z6692,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z688,Z4356,(R Z7502 u88 88),Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5704,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6210 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3235 63),Z6783,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3514,Z6972,(R u1 Z36 1)⟩,⟨(R Z967 u84 84),Z4678,Z7702,(R Z967 u84 84)⟩,⟨(R Z1919 u102 102),(R Z5818 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2775 u22 22),(R Z6391 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z295 u102 102),Z3701,Z7157,(R Z295 u102 102)⟩,⟨Z1192,(R (R Z5118 u38 38) u102 102),Z1192,Z1192⟩,⟨(R Z2133 u106 106),Z6015,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2940 113),Z6568,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z3873,(R Z7288 u82 82),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u76 Z1439 76),(R Z5470 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2369 u38 38),Z6122,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u108 Z3117 108),(R Z6714 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z716,Z4468,(R Z7520 u88 88),Z716⟩,⟨(R Z1654 u88 88),(R (R Z5723 u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2544 49),(R Z6238 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3257 127),Z6819,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3579,(R (R Z7039 u82 82) u88 88),(R Z87 u82 82)⟩,⟨(R u20 Z985 20),(R (R Z4759 u38 38) u102 102),Z7751,(R u20 Z985 20)⟩,⟨Z2024,Z5863,Z2024,Z2024⟩,⟨(R u63 Z2814 63),Z6428,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z365,Z3745,(R Z7186 u82 82),Z365⟩,⟨(R u90 Z1268 90),Z5146,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2210 u44 44),(R Z6036 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2991 u26 26),Z6600,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4012 u100 100),(R Z7317 u88 88),(R u76 Z599 76)⟩,⟨Z1495,Z5607,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6158,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3177,Z6739,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4520 u38 38) u102 102),(R Z7546 u88 88),(R u79 Z744 79)⟩,⟨(R Z1735 u38 38),(R (R (R (R Z5754 u38 38) u100 100) u102 102) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2596 49),Z6279,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3274 63),Z6841,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z139,Z3633,(R Z7083 u88 88),Z139⟩,⟨(R u86 Z1053 86),Z4853,Z7783,(R u86 Z1053 86)⟩,⟨(R Z2051 u38 38),Z5955,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2860,Z6468,Z2860,Z2860⟩⟩,⟨⟨Z397,Z3773,(R Z7231 u82 82),Z397⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5163 u38 38) u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2295,Z6068,Z2295,Z2295⟩,⟨(R u127 Z3050 127),Z6644,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4156 u38 38) u102 102),Z7375,(R u15 Z622 15)⟩,⟨(R u90 Z1533 90),Z5659,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2494,(R Z6182 u82 82),Z2494,Z2494⟩,⟨Z3215,(R Z6757 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z766 15),(R Z4578 u100 100),Z7633,(R u15 Z766 15)⟩,⟨Z1789,(R Z5779 u100 100),Z1789,Z1789⟩,⟨Z2655,Z6328,Z2655,Z2655⟩,⟨Z3324,Z6863,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R Z6911 u82 82),(R u65 Z23 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4620 u38 38) u102 102),Z7675,(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1843 u44 44),(R (R Z5805 u38 38) u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2719 49),(R Z6368 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3668,Z7131,Z247⟩,⟨Z1168,Z4894,Z7839,Z1168⟩,⟨Z2096,Z5991,Z2096,Z2096⟩,⟨Z2906,Z6544,Z2906,Z2906⟩⟩,⟨⟨Z455,Z3848,(R Z7268 u82 82),Z455⟩,⟨(R u20 Z1399 20),(R Z5447 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2347,(R Z6103 u82 82),Z2347,Z2347⟩,⟨(R u108 Z3105 108),Z6697,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z694,Z4422,(R Z7506 u88 88),Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5710 u100 100) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6219 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3242 63),(R Z6794 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,Z6997,(R u1 Z40 1)⟩,⟨(R u20 Z973 20),Z4696,Z7727,(R u20 Z973 20)⟩,⟨Z1977,(R Z5839 u106 106),Z1977,Z1977⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6398 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3710,Z7167,(R u15 Z320 15)⟩,⟨Z1202,(R (R Z5129 u38 38) u102 102),Z1202,Z1202⟩,⟨Z2142,Z6020,Z2142,Z2142⟩,⟨(R u113 Z2952 113),Z6576,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3878,(R Z7292 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1470,(R (R Z5478 u38 38) u102 102),Z1470,Z1470⟩,⟨Z2377,Z6131,Z2377,Z2377⟩,⟨(R u63 Z3128 63),Z6721,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z720,(R (R Z4478 u38 38) u102 102),(R Z7524 u88 88),Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5735 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),Z6250,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3261 127),Z6823,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,(R Z7045 u82 82),(R u1 Z101 1)⟩,⟨(R u20 Z989 20),Z4802,Z7758,(R u20 Z989 20)⟩,⟨Z2029,Z5883,Z2029,Z2029⟩,⟨(R u63 Z2826 63),Z6438,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z374,Z3756,(R (R Z7204 u82 82) u88 88),Z374⟩,⟨(R u90 Z1317 90),(R (R Z5150 u100 100) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2218 108),Z6043,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3002,Z6615,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z603 76),(R Z4024 u106 106),Z7334,(R u76 Z603 76)⟩,⟨Z1500,(R Z5615 u100 100),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6163,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3196,Z6744,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z748 79),Z4544,(R Z7551 u88 88),(R u79 Z748 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z5758 u38 38) u100 100) u102 102),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2621 113),Z6287,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3294 127),Z6846,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3641,(R Z7088 u88 88),(R u76 Z172 76)⟩,⟨Z1075,(R (R Z4861 u100 100) u106 106),Z7793,Z1075⟩,⟨(R Z2056 u38 38),(R Z5962 u82 82),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2872,Z6487,Z2872,Z2872⟩⟩,⟨⟨(R Z403 u88 88),Z3810,(R Z7236 u82 82),(R Z403 u88 88)⟩,⟨Z1343,(R Z5173 u106 106),Z1343,Z1343⟩,⟨Z2318,Z6075,Z2318,Z2318⟩,⟨(R u127 Z3061 127),Z6652,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4172,Z7395,(R u79 Z647 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5668 u100 100),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2504,(R Z6188 u82 82),Z2504,Z2504⟩,⟨Z3220,(R Z6762 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4592 u38 38) u102 102),Z7645,(R u79 Z786 79)⟩,⟨Z1810,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1810,Z1810⟩,⟨(R u20 Z2667 20),Z6339,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3359,Z6870,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,Z6880,(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z4598 u38 38) u102 102),Z7651,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1817,(R (R Z5794 u38 38) u102 102),Z1817,Z1817⟩,⟨(R Z2695 u84 84),(R Z6350 u88 88),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3649,(R Z7094 u88 88),(R u1 Z201 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z4871 u38 38) u102 102),Z7805,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5968,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2882,Z6512,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z415 1),Z3817,(R Z7250 u82 82),(R u1 Z415 1)⟩,⟨Z1371,Z5188,Z1371,Z1371⟩,⟨Z2329,Z6087,Z2329,Z2329⟩,⟨Z3073,Z6664,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z659 79),Z4320,Z7450,(R u79 Z659 79)⟩,⟨Z1542,(R (R Z5677 u38 38) u102 102),Z1542,Z1542⟩,⟨(R u49 Z2514 49),(R Z6198 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3225,Z6769,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R Z6948 u88 88),(R u65 Z28 65)⟩,⟨Z960,Z4638,Z7688,Z960⟩,⟨(R Z1893 u38 38),(R (R Z5811 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2738 113),(R Z6378 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3690,Z7139,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z5093 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2109,Z5998,Z2109,Z2109⟩,⟨(R Z2911 u88 88),Z6558,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3860,(R Z7275 u82 82),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1424 90),(R Z5457 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2354,Z6110,Z2354,Z2354⟩,⟨Z3110,Z6704,Z3110,Z3110⟩⟩,⟨⟨Z706,(R (R Z4436 u38 38) u102 102),(R Z7512 u88 88),Z706⟩,⟨Z1624,(R Z5716 u100 100),Z1624,Z1624⟩,⟨(R u113 Z2537 113),(R Z6226 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3250 127),(R Z6799 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,Z7019,(R u1 Z45 1)⟩,⟨(R u20 Z978 20),Z4716,Z7737,(R u20 Z978 20)⟩,⟨Z2006,(R Z5848 u106 106),Z2006,Z2006⟩,⟨(R u86 Z2792 86),Z6411,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u79 Z340 79),Z3733,(R Z7176 u82 82),(R u79 Z340 79)⟩,⟨(R Z1256 u26 26),(R Z5138 u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2153,Z6027,Z2153,Z2153⟩,⟨Z2961,Z6588,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z551 79),Z3883,(R Z7308 u88 88),(R u79 Z551 79)⟩,⟨Z1481,Z5587,Z1481,Z1481⟩,⟨(R (R Z2396 u102 102) u106 106),Z6140,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3154 127),Z6730,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4504,(R Z7530 u88 88),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5743,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),Z6262,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3267 63),Z6829,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R Z7051 u82 82),(R u65 Z117 65)⟩,⟨Z1023,Z4810,Z7768,Z1023⟩,⟨Z2038,Z5915,Z2038,Z2038⟩,⟨(R u127 Z2846 127),Z6448,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z379,Z3762,(R (R Z7209 u82 82) u88 88),Z379⟩,⟨(R u90 Z1326 90),(R Z5156 u100 100),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2230,Z6052,Z2230,Z2230⟩,⟨Z3018,Z6624,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z608 76),Z4040,Z7352,(R u76 Z608 76)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5636 u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2476 u44 44),(R Z6172 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3203,(R (R Z6750 u82 82) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z753 79),(R Z4560 u100 100),(R Z7562 u88 88),(R u79 Z753 79)⟩,⟨Z1770,(R (R Z5768 u100 100) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2633 113),(R Z6295 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3299 127),Z6852,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R Z6884 u82 82),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4604 u38 38) u102 102),Z7658,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1824,(R (R (R Z5798 u38 38) u102 102) u106 106),Z1824,Z1824⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6360 u88 88),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3656,Z7114,(R u65 Z226 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4875 u38 38) u102 102),Z7819,(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2081 u100 100),Z5978,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2886,Z6531,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R Z7255 u82 82),(R u65 Z440 65)⟩,⟨Z1382,Z5192,Z1382,Z1382⟩,⟨Z2339,Z6092,Z2339,Z2339⟩,⟨(R Z3094 u44 44),Z6671,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z676,(R (R Z4336 u38 38) u102 102),(R Z7498 u88 88),Z676⟩,⟨(R u86 Z1546 86),Z5693,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2525 113),(R Z6203 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3229,Z6776,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R Z6955 u88 88),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z4660 u106 106),Z7694,(R Z964 u84 84)⟩,⟨Z1911,(R (R Z5815 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u113 Z2745 113),(R Z6387 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3696,Z7152,(R u86 Z285 86)⟩,⟨(R u20 Z1189 20),Z5115,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2128,Z6007,Z2128,Z2128⟩,⟨(R u49 Z2926 49),Z6564,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3864,(R Z7281 u82 82),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5463,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2361,Z6118,Z2361,Z2361⟩,⟨(R u108 Z3114 108),Z6711,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z712,Z4454,(R Z7516 u88 88),Z712⟩,⟨Z1630,(R (R Z5720 u38 38) u102 102),Z1630,Z1630⟩,⟨Z2541,(R Z6231 u82 82),Z2541,Z2541⟩,⟨(R u127 Z3254 127),(R Z6804 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3561,Z7034,(R u65 Z66 65)⟩,⟨(R u20 Z982 20),Z4724,Z7744,(R u20 Z982 20)⟩,⟨Z2013,Z5856,Z2013,Z2013⟩,⟨Z2806,Z6422,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3739,(R Z7181 u82 82),(R u79 Z346 79)⟩,⟨(R u90 Z1264 90),Z5142,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2157 u44 44),Z6032,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2987 u26 26),Z6595,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u76 Z593 76),Z3980,(R Z7312 u88 88),(R u76 Z593 76)⟩,⟨Z1492,(R (R Z5599 u38 38) u102 102),Z1492,Z1492⟩,⟨(R (R Z2400 u102 102) u106 106),Z6148,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3165 127),Z6736,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4517 u38 38) u102 102),(R Z7536 u88 88),(R u15 Z741 15)⟩,⟨Z1727,Z5751,Z1727,Z1727⟩,⟨(R u113 Z2575 113),Z6270,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3271 63),Z6836,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,Z7058,(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R Z4849 u100 100),Z7776,(R Z1048 u22 22)⟩,⟨Z2048,Z5943,Z2048,Z2048⟩,⟨(R u127 Z2852 127),Z6459,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z390,Z3767,(R (R Z7214 u82 82) u88 88),Z390⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5160 u38 38) u102 102),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6063,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3037 63),Z6639,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4150 u100 100),Z7361,(R u76 Z612 76)⟩,⟨Z1529,(R Z5653 u100 100),Z1529,Z1529⟩,⟨(R u108 Z2491 108),(R (R Z6178 u82 82) u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3211,(R Z6754 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z760 15),(R Z4572 u100 100),(R Z7566 u88 88),(R u15 Z760 15)⟩,⟨Z1786,(R (R Z5772 u100 100) u106 106),Z1786,Z1786⟩,⟨Z2645,Z6316,Z2645,Z2645⟩,⟨Z3318,Z6857,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,Z6898,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4612 u38 38) u102 102),Z7670,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1831,(R (R Z5802 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u49 Z2706 49),(R Z6364 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3663,Z7127,(R u65 Z237 65)⟩,⟨Z1133,(R Z4888 u106 106),Z7829,Z1133⟩,⟨Z2086,Z5984,Z2086,Z2086⟩,⟨Z2897,Z6539,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z449 65),Z3842,(R Z7262 u82 82),(R u65 Z449 65)⟩,⟨Z1392,Z5437,Z1392,Z1392⟩,⟨Z2343,Z6099,Z2343,Z2343⟩,⟨Z3099,Z6694,Z3099,Z3099⟩⟩,⟨⟨Z689,Z4360,(R Z7503 u88 88),Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5706,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6211 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3238 63),Z6784,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3515,Z6978,(R u1 Z37 1)⟩,⟨Z969,Z4680,Z7715,Z969⟩,⟨(R Z1920 u102 102),Z5824,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6392 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z300,Z3703,Z7159,Z300⟩,⟨(R u20 Z1199 20),Z5123,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2134 u106 106),Z6016,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2943 113),Z6571,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z3874,(R Z7289 u82 82),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1447,(R Z5471 u100 100),Z1447,Z1447⟩,⟨(R Z2370 u38 38),Z6123,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3119,(R Z6717 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z717,Z4470,(R Z7521 u88 88),Z717⟩,⟨Z1655,(R (R Z5724 u38 38) u102 102),Z1655,Z1655⟩,⟨(R u49 Z2545 49),Z6242,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3258 127),Z6820,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7042 u82 82),Z88⟩,⟨(R u20 Z986 20),(R Z4761 u106 106),Z7753,(R u20 Z986 20)⟩,⟨Z2025,Z5865,Z2025,Z2025⟩,⟨(R u63 Z2815 63),Z6434,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z366,Z3746,(R (R Z7188 u82 82) u88 88),Z366⟩,⟨(R u90 Z1271 90),Z5147,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2212 u44 44),Z6038,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2992,Z6603,Z2992,Z2992⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4014 u38 38) u102 102),(R Z7319 u88 88),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1496,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6159,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3187,Z6740,Z3187,Z3187⟩⟩,⟨⟨(R u79 Z745 79),(R Z4526 u106 106),(R Z7548 u88 88),(R u79 Z745 79)⟩,⟨Z1736,(R (R (R Z5755 u38 38) u100 100) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2597 49),Z6282,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3291 127),Z6842,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z141,Z3635,(R Z7084 u88 88),Z141⟩,⟨(R u86 Z1057 86),Z4855,Z7784,(R u86 Z1057 86)⟩,⟨(R Z2052 u38 38),Z5958,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2865,Z6472,Z2865,Z2865⟩⟩,⟨⟨(R Z400 u88 88),Z3774,(R Z7232 u82 82),(R Z400 u88 88)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5164 u38 38) u102 102),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2300,Z6070,Z2300,Z2300⟩,⟨(R u127 Z3051 127),Z6646,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4162 u106 106),Z7380,(R u15 Z634 15)⟩,⟨(R u86 Z1534 86),Z5660,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u108 Z2497 108),(R Z6184 u82 82),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3216,(R Z6758 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z767 15),(R Z4580 u100 100),Z7637,(R u15 Z767 15)⟩,⟨Z1791,(R Z5783 u100 100),Z1791,Z1791⟩,⟨Z2664,Z6334,Z2664,Z2664⟩,⟨Z3325,Z6865,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R Z6913 u82 82),(R u65 Z24 65)⟩,⟨Z917,(R Z4624 u106 106),Z7677,Z917⟩,⟨(R Z1844 u44 44),(R (R Z5806 u38 38) u102 102),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2727 113),(R Z6371 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3670,Z7133,(R Z269 u38 38)⟩,⟨Z1174,Z4902,Z7840,Z1174⟩,⟨Z2104,Z5992,Z2104,Z2104⟩,⟨(R Z2907 u88 88),Z6547,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z459,Z3849,(R Z7269 u82 82),Z459⟩,⟨Z1401,Z5452,Z1401,Z1401⟩,⟨Z2348,(R Z6104 u82 82),Z2348,Z2348⟩,⟨Z3106,Z6699,Z3106,Z3106⟩⟩,⟨⟨Z695,Z4424,(R Z7508 u88 88),Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5711 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6220 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3244 63),(R Z6795 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z6998,(R u1 Z41 1)⟩,⟨(R u20 Z974 20),Z4700,Z7731,(R u20 Z974 20)⟩,⟨Z1978,(R Z5840 u106 106),Z1978,Z1978⟩,⟨Z2781,(R Z6399 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z328 79),Z3713,Z7169,(R u79 Z328 79)⟩,⟨Z1235,(R Z5131 u106 106),Z1235,Z1235⟩,⟨Z2143,Z6022,Z2143,Z2143⟩,⟨(R u113 Z2953 113),Z6577,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3879,(R Z7293 u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,(R (R Z5479 u38 38) u102 102),Z1471,Z1471⟩,⟨Z2378,Z6132,Z2378,Z2378⟩,⟨(R u63 Z3140 63),Z6722,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z721,(R (R Z4480 u38 38) u102 102),(R Z7525 u88 88),Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6254,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3263 127),Z6825,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3601,(R Z7046 u82 82),(R u1 Z103 1)⟩,⟨(R u20 Z990 20),(R Z4803 u100 100),Z7763,(R u20 Z990 20)⟩,⟨Z2030,(R Z5886 u82 82),Z2030,Z2030⟩,⟨(R u127 Z2834 127),Z6439,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z375,Z3758,(R (R Z7205 u82 82) u88 88),Z375⟩,⟨(R u90 Z1318 90),(R Z5152 u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2219 108),Z6044,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u90 Z3004 90),Z6616,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4032,Z7336,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1503,(R (R Z5617 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6164,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3197,Z6745,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z749 79),Z4546,(R Z7553 u88 88),(R u79 Z749 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5759 u38 38) u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2622 113),Z6288,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3295 127),Z6847,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3642,(R Z7089 u88 88),(R u76 Z178 76)⟩,⟨(R u86 Z1110 86),(R Z4865 u100 100),Z7794,(R u86 Z1110 86)⟩,⟨Z2064,(R Z5963 u82 82),Z2064,Z2064⟩,⟨Z2875,Z6491,Z2875,Z2875⟩⟩,⟨⟨(R Z404 u88 88),Z3811,(R Z7244 u82 82),(R Z404 u88 88)⟩,⟨Z1356,(R Z5176 u106 106),Z1356,Z1356⟩,⟨Z2319,Z6078,Z2319,Z2319⟩,⟨(R u127 Z3062 127),Z6659,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4176,(R Z7400 u88 88),(R u79 Z648 79)⟩,⟨(R u90 Z1538 90),(R Z5671 u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2509 49),(R Z6190 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3221,(R Z6763 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4593 u38 38) u102 102) u106 106),Z7646,(R u79 Z787 79)⟩,⟨(R Z1812 u100 100),(R (R Z5790 u38 38) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2668,Z6340,Z2668,Z2668⟩,⟨Z3372,Z6871,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3395,Z6881,(R u1 Z6 1)⟩,⟨(R u79 Z792 79),(R (R Z4600 u38 38) u102 102),Z7653,(R u79 Z792 79)⟩,⟨Z1819,(R (R Z5795 u38 38) u102 102),Z1819,Z1819⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6354 u88 88),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3651,Z7107,(R u1 Z213 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z4872 u38 38) u102 102),Z7812,(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5970,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2883,Z6519,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z426 1),Z3823,(R Z7251 u82 82),(R u1 Z426 1)⟩,⟨Z1375,Z5189,Z1375,Z1375⟩,⟨Z2330,Z6088,Z2330,Z2330⟩,⟨Z3082,Z6667,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z660 79),Z4328,Z7458,(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5678 u38 38) u102 102),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2515 49),(R Z6199 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3226,Z6770,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R Z6949 u88 88),(R u65 Z29 65)⟩,⟨Z961,Z4640,Z7690,Z961⟩,⟨(R Z1894 u38 38),(R (R Z5812 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6379 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z275,Z3691,Z7141,Z275⟩,⟨Z1181,(R Z5095 u106 106),Z1181,Z1181⟩,⟨Z2121,Z5999,Z2121,Z2121⟩,⟨Z2912,Z6559,Z2912,Z2912⟩⟩,⟨⟨(R Z484 u26 26),Z3861,(R Z7277 u82 82),(R Z484 u26 26)⟩,⟨(R u76 Z1426 76),Z5458,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2355,(R Z6114 u88 88),Z2355,Z2355⟩,⟨(R u108 Z3111 108),Z6706,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z707,Z4440,(R Z7513 u88 88),Z707⟩,⟨Z1627,(R (R Z5717 u38 38) u102 102),Z1627,Z1627⟩,⟨(R u113 Z2538 113),(R Z6227 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3251 127),(R Z6800 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3557,Z7024,(R u65 Z62 65)⟩,⟨(R u20 Z979 20),Z4718,Z7738,(R u20 Z979 20)⟩,⟨Z2007,(R Z5849 u106 106),Z2007,Z2007⟩,⟨(R u86 Z2794 86),Z6415,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u79 Z341 79),Z3735,(R Z7177 u82 82),(R u79 Z341 79)⟩,⟨(R Z1259 u26 26),(R (R Z5139 u38 38) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2154,Z6028,Z2154,Z2154⟩,⟨Z2965,Z6591,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z555 79),Z3885,(R Z7309 u88 88),(R u79 Z555 79)⟩,⟨Z1482,(R (R Z5589 u38 38) u102 102),Z1482,Z1482⟩,⟨(R Z2397 u106 106),Z6143,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3162 127),(R Z6731 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4510,(R Z7532 u88 88),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5748,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),Z6266,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3268 63),Z6830,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R Z7052 u82 82),(R u65 Z118 65)⟩,⟨(R Z1044 u22 22),(R (R Z4829 u38 38) u102 102),Z7770,(R Z1044 u22 22)⟩,⟨Z2039,Z5931,Z2039,Z2039⟩,⟨(R u127 Z2847 127),Z6454,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z380,Z3763,(R (R Z7211 u82 82) u88 88),Z380⟩,⟨(R u90 Z1327 90),(R (R Z5157 u38 38) u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2241,Z6055,Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z6628,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4138,Z7353,(R u108 (R u76 Z609 76) 108)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5638,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2477 u44 44),(R Z6174 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3208,(R Z6751 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4562 u100 100) u106 106),(R Z7563 u88 88),(R u79 Z754 79)⟩,⟨Z1773,(R (R Z5769 u100 100) u106 106),Z1773,Z1773⟩,⟨(R u113 Z2634 113),Z6300,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3300 127),Z6853,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,(R Z6887 u88 88),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4606 u38 38) u102 102),Z7659,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1825,(R (R (R Z5799 u38 38) u102 102) u106 106),Z1825,Z1825⟩,⟨Z2700,(R Z6361 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z227 65),Z3658,Z7115,(R u65 Z227 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z4884 u106 106),Z7820,(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5979,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2888,Z6534,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R Z7256 u82 82),(R u65 Z441 65)⟩,⟨Z1388,Z5431,Z1388,Z1388⟩,⟨Z2340,Z6094,Z2340,Z2340⟩,⟨(R Z3095 u44 44),Z6672,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z682,Z4340,(R Z7499 u88 88),Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5694,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6204 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3233 63),Z6777,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R Z6956 u88 88),(R u65 Z34 65)⟩,⟨(R Z965 u84 84),(R Z4664 u106 106),Z7696,(R Z965 u84 84)⟩,⟨Z1912,(R (R Z5816 u38 38) u102 102),Z1912,Z1912⟩,⟨Z2753,(R Z6388 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u86 Z287 86),Z3697,Z7154,(R u86 Z287 86)⟩,⟨Z1190,Z5116,Z1190,Z1190⟩,⟨(R Z2130 u106 106),Z6008,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2929 49),Z6566,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3866,(R Z7282 u82 82),(R u90 Z491 90)⟩,⟨(R u90 Z1433 90),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2364,Z6119,Z2364,Z2364⟩,⟨Z3115,Z6712,Z3115,Z3115⟩⟩,⟨⟨Z713,Z4456,(R Z7518 u88 88),Z713⟩,⟨Z1631,(R (R Z5721 u38 38) u102 102),Z1631,Z1631⟩,⟨(R u49 Z2542 49),(R Z6232 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3255 127),(R Z6805 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,Z7035,(R u65 Z68 65)⟩,⟨(R u20 Z983 20),Z4728,Z7745,(R u20 Z983 20)⟩,⟨Z2015,Z5857,Z2015,Z2015⟩,⟨(R u63 Z2808 63),Z6424,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z349,Z3741,(R Z7184 u82 82),Z349⟩,⟨(R u90 Z1265 90),Z5144,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2159 u44 44),(R Z6034 u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2989 u26 26),Z6596,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u76 Z594 76),Z3992,(R Z7313 u88 88),(R u76 Z594 76)⟩,⟨Z1493,(R Z5601 u106 106),Z1493,Z1493⟩,⟨Z2401,Z6155,Z2401,Z2401⟩,⟨(R u127 Z3166 127),Z6737,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4518 u38 38) u102 102),(R Z7539 u88 88),(R u79 Z742 79)⟩,⟨(R Z1733 u38 38),Z5752,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2593 u82 82),Z6272,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3272 63),Z6839,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,Z7062,(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),(R (R Z4850 u38 38) u102 102),Z7779,(R u86 Z1051 86)⟩,⟨Z2049,Z5947,Z2049,Z2049⟩,⟨Z2855,Z6460,Z2855,Z2855⟩⟩,⟨⟨Z392,Z3769,(R Z7228 u82 82),Z392⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R Z5161 u38 38) u102 102),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6064,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3045 127),Z6640,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z618,(R Z4152 u100 100),Z7367,Z618⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5654 u38 38) u102 102),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u108 Z2492 108),(R (R Z6179 u82 82) u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3213,(R Z6755 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z761 15),(R Z4574 u100 100),Z7588,(R u15 Z761 15)⟩,⟨Z1787,(R (R Z5773 u100 100) u106 106),Z1787,Z1787⟩,⟨Z2647,Z6318,Z2647,Z2647⟩,⟨Z3320,Z6860,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R (R Z6903 u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4616 u38 38) u102 102),Z7672,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1834,(R (R Z5803 u38 38) u102 102),Z1834,Z1834⟩,⟨(R u49 Z2707 49),(R Z6366 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3665,Z7128,(R u65 Z238 65)⟩,⟨Z1154,Z4890,Z7831,Z1154⟩,⟨Z2089,Z5987,Z2089,Z2089⟩,⟨Z2899,Z6540,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z450 65),Z3845,(R Z7264 u82 82),(R u65 Z450 65)⟩,⟨Z1393,Z5443,Z1393,Z1393⟩,⟨Z2344,Z6100,Z2344,Z2344⟩,⟨(R u108 Z3100 108),Z6695,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z690,Z4362,(R Z7504 u88 88),Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5707,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6212 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3239 63),Z6790,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,Z6979,(R u1 Z38 1)⟩,⟨(R u20 Z971 20),Z4684,Z7720,(R u20 Z971 20)⟩,⟨(R Z1922 u102 102),Z5834,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6395 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3704,Z7160,(R u15 Z308 15)⟩,⟨(R u20 Z1200 20),Z5125,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2135,Z6018,Z2135,Z2135⟩,⟨(R u113 Z2946 113),Z6572,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3875,(R Z7290 u82 82),(R u90 Z502 90)⟩,⟨Z1452,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1452,Z1452⟩,⟨Z2371,Z6124,Z2371,Z2371⟩,⟨Z3124,Z6719,Z3124,Z3124⟩⟩,⟨⟨Z718,(R Z4474 u100 100),(R Z7522 u88 88),Z718⟩,⟨(R Z1656 u88 88),Z5728,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2546 49),Z6246,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),Z6821,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R Z7043 u82 82),(R u1 Z91 1)⟩,⟨(R u20 Z987 20),Z4764,Z7755,(R u20 Z987 20)⟩,⟨Z2027,Z5869,Z2027,Z2027⟩,⟨(R u63 Z2821 63),Z6435,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z369,Z3747,(R (R Z7202 u82 82) u88 88),Z369⟩,⟨Z1287,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1287,Z1287⟩,⟨(R Z2214 u44 44),Z6040,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u90 Z2995 90),Z6607,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4016 u38 38) u102 102),Z7324,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1497,(R (R Z5610 u100 100) u106 106),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6160,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3194,Z6741,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z746 79),Z4538,(R Z7549 u88 88),(R u79 Z746 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2598 49),Z6283,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3292 127),Z6844,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3637,(R Z7085 u88 88),(R u20 Z160 20)⟩,⟨(R u86 Z1058 86),Z4856,Z7786,(R u86 Z1058 86)⟩,⟨(R Z2053 u38 38),Z5959,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2870,Z6479,Z2870,Z2870⟩⟩,⟨⟨Z401,Z3793,(R Z7234 u82 82),Z401⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5166,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2303,Z6071,Z2303,Z2303⟩,⟨(R u127 Z3056 127),Z6647,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4164 u106 106),Z7387,(R u79 Z645 79)⟩,⟨(R u86 Z1535 86),Z5661,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u108 Z2498 108),(R Z6186 u82 82),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3217,(R Z6760 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z768 15),(R Z4588 u100 100),Z7639,(R u15 Z768 15)⟩,⟨Z1808,(R Z5784 u100 100),Z1808,Z1808⟩,⟨(R u20 Z2665 20),Z6336,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3326,Z6866,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R Z6914 u82 82),(R u65 Z25 65)⟩,⟨(R u20 Z922 20),Z4628,Z7682,(R u20 Z922 20)⟩,⟨Z1871,(R (R Z5807 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R Z6372 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3683,Z7134,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),Z5090,Z7841,(R Z1176 u88 88)⟩,⟨Z2105,Z5994,Z2105,Z2105⟩,⟨(R Z2908 u88 88),Z6548,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3854,(R Z7271 u82 82),(R (R Z480 u12 12) u26 26)⟩,⟨(R u20 Z1403 20),Z5453,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2349,Z6106,Z2349,Z2349⟩,⟨(R u108 Z3107 108),Z6700,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z702,Z4426,(R Z7509 u88 88),Z702⟩,⟨Z1606,(R Z5713 u100 100),Z1606,Z1606⟩,⟨(R u113 Z2534 113),(R Z6222 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3247 63),(R Z6796 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,Z7006,(R u1 Z42 1)⟩,⟨(R u20 Z975 20),Z4708,Z7733,(R u20 Z975 20)⟩,⟨Z1989,(R Z5843 u106 106),Z1989,Z1989⟩,⟨(R u86 Z2783 86),(R Z6400 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3718,Z7170,(R u79 Z331 79)⟩,⟨Z1248,Z5134,Z1248,Z1248⟩,⟨Z2144,Z6023,Z2144,Z2144⟩,⟨(R u113 Z2955 113),Z6579,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3880,Z7296,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1478,(R Z5491 u106 106),Z1478,Z1478⟩,⟨Z2384,Z6135,Z2384,Z2384⟩,⟨(R u127 Z3151 127),Z6725,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z722,(R Z4488 u106 106),(R Z7527 u88 88),Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5737 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z6255,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3264,Z6826,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3602,(R Z7047 u82 82),(R u1 Z104 1)⟩,⟨(R u20 Z992 20),(R (R Z4804 u38 38) u102 102),Z7765,(R u20 Z992 20)⟩,⟨Z2035,Z5903,Z2035,Z2035⟩,⟨(R u127 Z2837 127),Z6440,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z376,Z3759,(R (R Z7206 u82 82) u88 88),Z376⟩,⟨(R u90 Z1320 90),(R Z5153 u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2223 108),(R Z6047 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u90 Z3006 90),Z6619,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u76 Z605 76),Z4034,Z7339,(R u76 Z605 76)⟩,⟨Z1504,(R (R Z5619 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6167,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3198,Z6746,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z750 79),Z4550,(R Z7554 u88 88),(R u79 Z750 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5760 u38 38) u100 100) u102 102),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2623 113),Z6290,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3296 127),Z6848,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3644,(R Z7091 u88 88),(R (R Z190 u84 84) u100 100)⟩,⟨(R u86 Z1111 86),(R (R Z4868 u38 38) u102 102),Z7795,(R u86 Z1111 86)⟩,⟨Z2065,(R Z5964 u82 82),Z2065,Z2065⟩,⟨Z2878,Z6492,Z2878,Z2878⟩⟩,⟨⟨(R Z405 u88 88),Z3813,(R Z7245 u82 82),(R Z405 u88 88)⟩,⟨Z1363,(R Z5177 u106 106),Z1363,Z1363⟩,⟨Z2326,Z6079,Z2326,Z2326⟩,⟨(R u127 Z3063 127),Z6660,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4180,(R Z7401 u88 88),(R u79 Z656 79)⟩,⟨(R u90 Z1539 90),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2510 49),(R Z6194 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3222,(R Z6765 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4594 u38 38) u102 102) u106 106),Z7648,(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),(R (R Z5791 u38 38) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2678,Z6342,Z2678,Z2678⟩,⟨Z3373,Z6872,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37818 ok37818)
