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
private def s17489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864793389479493690) (lf 57349) (lf 57349)) (node (lf 15906201741) (lf 7305757404690416893960) (lf 15906201741) (lf 15906201741)) (lf 942187) (lf 3162419)) (node (node (lf 11476770955) (lf 1004393985495842824) (lf 11476770955) (lf 11476770955)) (node (lf 12953526455) (lf 93461709930532) (lf 12953526455) (lf 12953526455)) (lf 16846266603) (lf 3309941)) (node (node (lf 5838659591) (lf 860285396503117862) (lf 5838659591) (lf 5838659591)) (node (lf 1614019) (lf 990885382684278826) (lf 1614019) (lf 1614019)) (lf 16309182643) (lf 105564055797824)) (node (node (lf 6509830173) (lf 1099005867393450088) (lf 6509830173) (lf 6509830173)) (node (lf 53331750363153) (lf 8560181070686570725444) (lf 53331750363153) (lf 53331750363153)) (lf 2105583) (lf 7084369465202851627036))) (node (node (node (lf 1204363) (lf 113262583201856) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 8560199052099731406856) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1876069) (lf 3473729)) (node (node (lf 1171471) (lf 122604942032908) (lf 1171471) (lf 1171471)) (node (lf 9224227824150620029098) (lf 990893079265738788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16980484331) (lf 3539327)) (node (node (lf 3959660571) (lf 115461539381296) (lf 3959660571) (lf 3959660571)) (node (lf 126457663250626) (lf 1044936275599491120) (lf 126457663250626) (lf 126457663250626)) (lf 7986798647) (lf 1597536)) (node (node (lf 1315106069256880132) (lf 936823494652624904) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1810643) (lf 8658034785) (lf 927827290380369948))) (node (node (node (lf 9463472261) (lf 786504) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 7305793435686459179020) (lf 12282388627) (lf 12282388627)) (lf 16443547845) (lf 3359055)) (node (node (lf 44533509398541) (lf 122608700391444) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953559197) (lf 1062977062656868388) (lf 12953559197) (lf 12953559197)) (lf 16040943791) (lf 927848736091652124)) (node (node (lf 33537050976269) (lf 1004410481660166204) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663051) (lf 1098986069003108400) (lf 1663051) (lf 1663051)) (lf 16846315739) (lf 138551552344184)) (node (node (lf 2617548809) (lf 1044909887320260616) (lf 2617548809) (lf 2617548809)) (lf 138003407855819) (lf 3457287) (lf 819750796135940142))) (node (node (node (lf 11208417415) (lf 16912449632) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407757334) (lf 127550328537108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 66528037642313) (lf 3514795)) (node (node (lf 1204243) (lf 122608700391460) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 7231952430489609371686) (lf 1581121) (lf 1581121)) (lf 141303419314385) (lf 981884785264377910)) (node (node (lf 86441664369572614215221262) (lf 1004418178912763974) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 114912858300559) (lf 8560172056890246201400) (lf 114912858300559) (lf 114912858300559)) (lf 141304224719085) (lf 864770299735310352)) (node (node (lf 7046832137) (lf 8707628889501600137224) (lf 7046832137) (lf 7046832137)) (lf 138553297944732) (lf 3359007) (lf 102266795671606)))) (node (node (node (node (lf 155655) (lf 131953878499386) (lf 155655) (lf 155655)) (node (lf 15839084684) (lf 7305793433487435923464) (lf 15839084684) (lf 15839084684)) (lf 1990885) (lf 3326259)) (node (node (lf 11476885643) (lf 891817738707189768) (lf 11476885643) (lf 11476885643)) (node (lf 32439015923739) (lf 107756703318052) (lf 32439015923739) (lf 32439015923739)) (lf 16846250187) (lf 3449251)) (node (node (lf 1499287) (lf 1004418176765280294) (lf 1499287) (lf 1499287)) (node (lf 1613893) (lf 8560172049193664806954) (lf 1613893) (lf 1613893)) (lf 16980549875) (lf 1597512)) (node (node (lf 1319069) (lf 7305541231908302716936) (lf 1319069) (lf 1319069)) (node (lf 132505178595473) (lf 9002947964452679057476) (lf 132505178595473) (lf 132505178595473)) (lf 2056431) (lf 102265050841116))) (node (node (node (lf 1597587) (lf 131954281152576) (lf 1597587) (lf 1597587)) (node (lf 7583703087) (lf 8117513223126915891208) (lf 7583703087) (lf 7583703087)) (lf 7047258149) (lf 3178821)) (node (node (lf 5301985295) (lf 1004410478438940684) (lf 5301985295) (lf 5301985295)) (node (lf 1548349) (lf 891820483057057828) (lf 1548349) (lf 1548349)) (lf 16980484325) (lf 13087408144)) (node (node (lf 10537361547) (lf 1004403883919212594) (lf 10537361547) (lf 10537361547)) (node (lf 1035941177349128326) (lf 909830483788398640) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 135805928259766) (lf 16913031292)) (node (node (lf 56628003266567) (lf 1098953083653881864) (lf 56628003266567) (lf 56628003266567)) (lf 1810629) (lf 8657838145) (lf 10469687324))) (node (node (node (lf 1105927) (lf 119853210615880) (lf 1105927) (lf 1105927)) (node (lf 8929061901273685835922) (lf 8560226075896518934540) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 6912794663) (lf 3162451)) (node (node (lf 82209907429036952849072136) (lf 129757338238996) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1548445) (lf 801731996492890150) (lf 1548445) (lf 1548445)) (lf 8855513644349823500462) (lf 107212853674012)) (node (node (lf 85837127537679366701088780) (lf 1004411581708681284) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129207314800843) (lf 945870276460675120) (lf 129207314800843) (lf 129207314800843)) (lf 2072701) (lf 702640713149677584)) (node (node (lf 7046832167) (lf 6789149491433807593480) (lf 7046832167) (lf 7046832167)) (lf 8191345281055680184474) (lf 3326221) (lf 864786790799114286))) (node (node (node (lf 1122313) (lf 113257751511118) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 1044942872669356052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 108807751488355205487820872) (lf 3309923)) (node (node (lf 5570453523) (lf 122609103093796) (lf 5570453523) (lf 5570453523)) (node (lf 96718788228421268288241696) (lf 7674692302657953431590) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1153054011731804368) (lf 864793393975787578)) (node (node (lf 1564833) (lf 1004418179181199434) (lf 1564833) (lf 1564833)) (node (lf 8191291231262545068174) (lf 8560235107285029503032) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664527037) (lf 1080943082922901520)) (node (node (lf 1400875) (lf 846751500763267080) (lf 1400875) (lf 1400875)) (lf 778319) (lf 3195173) (lf 9298023804341949300790)))) (node (node (node (node (lf 1138821) (lf 1135009369001230394) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 8560172030501967134728) (lf 1433647) (lf 1433647)) (lf 1990887) (lf 3359035)) (node (node (lf 1206973497100812292) (lf 1004418174752014344) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103916399648923) (lf 115454224236580) (lf 103916399648923) (lf 103916399648923)) (lf 13429788193594314408036) (lf 3391869)) (node (node (lf 1237129) (lf 1004418177033715754) (lf 1237129) (lf 1237129)) (node (lf 1459221259480481796) (lf 1044932977064558640) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16980549861) (lf 131952334995528)) (node (node (lf 12953329809) (lf 765686706262409224) (lf 12953329809) (lf 12953329809)) (node (lf 131955422773392) (lf 9003074065242245660740) (lf 131955422773392) (lf 131955422773392)) (lf 1958111) (lf 837755300651417628))) (node (node (node (lf 2483101701) (lf 9298086860234290741312) (lf 2483101701) (lf 2483101701)) (node (lf 4362477585) (lf 9003056017858387312648) (lf 4362477585) (lf 4362477585)) (lf 7852564549) (lf 3293509)) (node (node (lf 13892722831) (lf 1044957718492545036) (lf 13892722831) (lf 13892722831)) (node (lf 68723839311901) (lf 1062957271447273508) (lf 68723839311901) (lf 68723839311901)) (lf 7449960495) (lf 107212048367632)) (node (node (lf 14698111123) (lf 1004413779524010034) (lf 14698111123) (lf 14698111123)) (node (lf 57729796874311) (lf 1062952873400696880) (lf 57729796874311) (lf 57729796874311)) (lf 2056315) (lf 1135020368882270286)) (node (node (lf 127005875298439) (lf 801715503818375176) (lf 127005875298439) (lf 127005875298439)) (lf 12618104422856248573974) (lf 141304157569216) (lf 10469965852))) (node (node (node (lf 4765048839) (lf 131955220676686) (lf 4765048839) (lf 4765048839)) (node (lf 16443220153) (lf 107756703219732) (lf 16443220153) (lf 16443220153)) (lf 15638257831) (lf 3424599)) (node (node (lf 114908697043081) (lf 122606955348004) (lf 114908697043081) (lf 114908697043081)) (node (lf 532543) (lf 891803990382477350) (lf 532543) (lf 532543)) (lf 111225898279995991998988336) (lf 11678277678)) (node (node (lf 121506840682637) (lf 1004423676336767044) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053955576127045770) (lf 990907372917112880) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 68726792364093) (lf 95667175669776)) (node (node (lf 3825606693) (lf 8117315064743311228936) (lf 3825606693) (lf 3825606693)) (lf 1810525) (lf 3178773) (lf 9298023799943902789678))) (node (node (node (lf 9731907717) (lf 74771018711048) (lf 9731907717) (lf 9731907717)) (node (lf 9076653868811560468630) (lf 828753594659684388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638249700) (lf 3244397)) (node (node (lf 14161436819) (lf 120959097602084) (lf 14161436819) (lf 14161436819)) (node (lf 1153027620231151800) (lf 8707773021182350671910) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7852679219) (lf 107214866939962)) (node (node (lf 1564827) (lf 1004418179583852624) (lf 1564827) (lf 1564827)) (node (lf 1712209) (lf 7674737350748855124028) (lf 1712209) (lf 1712209)) (lf 9445872513900345000124) (lf 9664462864)) (node (node (lf 10994736881380117200906) (lf 936823494652854280) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 53332555735073) (lf 3326245) (lf 1135007169977581622)))) (node (node (node (node (lf 1138823) (lf 105559559307328) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 7674737322161552801800) (lf 131403384971431) (lf 131403384971431)) (lf 1925283) (lf 3350935)) (node (node (lf 9731940485) (lf 1098953083654496264) (lf 9731940485) (lf 9731940485)) (node (lf 138001260109995) (lf 134148203610148) (lf 138001260109995) (lf 138001260109995)) (lf 1639378441399517284) (lf 3383707)) (node (node (lf 1515681) (lf 107764957872176) (lf 1515681) (lf 1515681)) (node (lf 47834058006599) (lf 909828284765110320) (lf 47834058006599) (lf 47834058006599)) (lf 8121147495) (lf 13826023502)) (node (node (lf 417827) (lf 846751500763037704) (lf 417827) (lf 417827)) (node (lf 12470512453668770955282) (lf 8707908146763358076998) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8658067577) (lf 864776896133988380))) (node (node (node (lf 4630618117) (lf 1135012667535917120) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 76969035464716) (lf 1466419) (lf 1466419)) (lf 16443580645) (lf 3424585)) (node (node (lf 13892706439) (lf 14965571604) (lf 13892706439) (lf 13892706439)) (node (lf 16980091067) (lf 990906273405468708) (lf 16980091067) (lf 16980091067)) (lf 16175194343) (lf 864780749122306076)) (node (node (lf 8043618171440365453450) (lf 882810542673657912) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 44535120437257) (lf 936856480001851440) (lf 44535120437257) (lf 44535120437257)) (lf 16980599027) (lf 131952334995552)) (node (node (lf 1035927981061849222) (lf 891787497707962376) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 121510733439179) (lf 3227907) (lf 1080949679992864796))) (node (node (node (lf 11208302727) (lf 131956025983066) (lf 11208302727) (lf 11208302727)) (node (lf 16376103090) (lf 103358119936020) (lf 16376103090) (lf 16376103090)) (lf 16577781927) (lf 3408225)) (node (node (lf 936828446616682632) (lf 122607492284452) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1581247) (lf 990883183661023270) (lf 1581247) (lf 1581247)) (lf 132507192074449) (lf 837769597188259894)) (node (node (lf 990895282853224602) (lf 1098986074036666436) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 44535523139655) (lf 1099008059235991600) (lf 44535523139655) (lf 44535523139655)) (lf 114852675792886373586534460) (lf 102264245534736)) (node (node (lf 7046897701) (lf 7231889363602151653384) (lf 7046897701) (lf 7046897701)) (lf 68725987057693) (lf 3326229) (lf 1135002771931070510))) (node (node (node (lf 5033271307) (lf 105012487553032) (lf 5033271307) (lf 5033271307)) (node (lf 8120639543) (lf 936839987327189028) (lf 8120639543) (lf 8120639543)) (lf 7315742795) (lf 3482023)) (node (node (lf 151734483853330) (lf 129757338239012) (lf 151734483853330) (lf 151734483853330)) (node (lf 565315) (lf 8707908129171172032550) (lf 565315) (lf 565315)) (lf 16846332147) (lf 12885426211)) (node (node (lf 1826959) (lf 1062972121699680338) (lf 1826959) (lf 1826959)) (node (lf 62128917192783) (lf 9002947960054632546364) (lf 62128917192783) (lf 62128917192783)) (lf 974959) (lf 6862972507520915324956)) (node (node (lf 12550758539) (lf 1098953083654111240) (lf 12550758539) (lf 12550758539)) (lf 12987084341976450596896) (lf 3244331) (lf 927841585239539766))))) (node (node (node (node (node (lf 90117) (lf 12482838586) (lf 90117) (lf 90117)) (node (lf 15906349197) (lf 7674692286165279014920) (lf 15906349197) (lf 15906349197)) (lf 106994141370981130044981282) (lf 3227955)) (node (node (lf 13624254603) (lf 105012487651336) (lf 13624254603) (lf 13624254603)) (node (lf 1581241) (lf 97859890708516) (lf 1581241) (lf 1581241)) (lf 15906726091) (lf 3252619)) (node (node (lf 5838921751) (lf 1004403883113906214) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 1098971775351783466) (lf 1630403) (lf 1630403)) (lf 2007157) (lf 1080971125838446656)) (node (node (lf 4362346513) (lf 1099008066416705644) (lf 4362346513) (lf 4362346513)) (node (lf 62127843385361) (lf 8707755023276515573828) (lf 62127843385361) (lf 62127843385361)) (lf 2105567) (lf 100066027552796))) (node (node (node (lf 1335435) (lf 12885606464) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 9002920909869565952008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7315726437) (lf 3506497)) (node (node (lf 3154255887) (lf 1004393985764278284) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150620029082) (lf 1044936275599491108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 139104396091621) (lf 102265520676922)) (node (node (lf 6107144219) (lf 122609640030256) (lf 6107144219) (lf 6107144219)) (node (lf 113263053914246) (lf 1062950674377408560) (lf 113263053914246) (lf 113263053914246)) (lf 7986667575) (lf 16912449571)) (node (node (lf 1368103) (lf 990866690986377224) (lf 1368103) (lf 1368103)) (lf 1728709) (lf 8658034753) (lf 85768350007324))) (node (node (node (lf 13221568645) (lf 16107044936) (lf 13221568645) (lf 13221568645)) (node (lf 16308953267) (lf 8560172032700990390284) (lf 16308953267) (lf 16308953267)) (lf 1099008067021611204) (lf 3440975)) (node (node (lf 44533509398537) (lf 122608834625556) (lf 44533509398537) (lf 44533509398537)) (node (lf 16980123837) (lf 1099008059235991588) (lf 16980123837) (lf 16980123837)) (lf 16040911055) (lf 89620667351068)) (node (node (lf 51129237020685) (lf 1004418178241675324) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175256455500754599946) (lf 936857579513495600) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16846250203) (lf 6862891436130552741904)) (node (node (lf 7046750245) (lf 1062924286098178056) (lf 7046750245) (lf 7046750245)) (lf 120410684874907) (lf 3211529) (lf 7084387489496965791790))) (node (node (node (lf 13355901063) (lf 16107110512) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957927) (lf 1044936275599491092) (lf 101717107957927) (lf 101717107957927)) (lf 8121098345) (lf 3539297)) (node (node (lf 3422724115) (lf 108864469516324) (lf 3422724115) (lf 3422724115)) (node (lf 35738222010417) (lf 7305739406784581795878) (lf 35738222010417) (lf 35738222010417)) (lf 1153054011731837160) (lf 100066497658934)) (node (node (lf 1319067) (lf 1044957722384859206) (lf 1319067) (lf 1319067)) (node (lf 131405666967751) (lf 7674737348549831868472) (lf 131405666967751) (lf 131405666967751)) (lf 141304224719069) (lf 8855301925681393827856)) (node (node (lf 7046897673) (lf 9002776794681489833992) (lf 7046897673) (lf 7046897673)) (lf 794719) (lf 3473695) (lf 864791188845625398)))) (node (node (node (node (lf 155659) (lf 12483231802) (lf 155659) (lf 155659)) (node (lf 129754989936780) (lf 7453367386077380771848) (lf 129754989936780) (lf 129754989936780)) (lf 1876163) (lf 3359031)) (node (node (lf 13624369291) (lf 1004411577682149384) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550665754) (lf 108856349163556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16846250155) (lf 3539321)) (node (node (lf 12282159251) (lf 1062972118746890278) (lf 12282159251) (lf 12282159251)) (node (lf 1459205866317692932) (lf 8560181056392919564330) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 16980549875) (lf 13086933064)) (node (node (lf 12953329821) (lf 8117197971152999383048) (lf 12953329821) (lf 12953329821)) (node (lf 16107839694) (lf 8560280149878373056580) (lf 16107839694) (lf 16107839694)) (lf 2056415) (lf 7600896313666168111132))) (node (node (node (lf 7158066364012550996100) (lf 12885884992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622097) (lf 8560280116893024223240) (lf 35737416622097) (lf 35737416622097)) (lf 7852630117) (lf 3195205)) (node (node (lf 9731956875) (lf 1004411577950584844) (lf 9731956875) (lf 9731956875)) (node (lf 35738222026781) (lf 936856480001851428) (lf 35738222026781) (lf 35738222026781)) (lf 1135039063399416036) (lf 927831143100301328)) (node (node (lf 12550643867) (lf 1004406082942500914) (lf 12550643867) (lf 12550643867)) (node (lf 44535120453701) (lf 936852081955274800) (lf 44535120453701) (lf 44535120453701)) (lf 66528306077753) (lf 113260637192270)) (node (node (lf 100617059360903) (lf 747672307484622856) (lf 100617059360903) (lf 100617059360903)) (lf 2007261) (lf 17249050865) (lf 119857237147676))) (node (node (node (lf 4764803079) (lf 8053850184) (lf 4764803079) (lf 4764803079)) (node (lf 12685090995) (lf 9002947933666353479692) (lf 12685090995) (lf 12685090995)) (lf 16040927463) (lf 3227987)) (node (node (lf 79724190736521) (lf 105014500835364) (lf 79724190736521) (lf 79724190736521)) (node (lf 2072765) (lf 828753594659766310) (lf 2072765) (lf 2072765)) (lf 1974385) (lf 1134996726765027356)) (node (node (lf 85837127663781805736280084) (lf 1004413780731969604) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 120410416439435) (lf 990906273405468720) (lf 120410416439435) (lf 120410416439435)) (lf 68727329366109) (lf 9297861653864642740240)) (node (node (lf 3825524745) (lf 6936723444023752441864) (lf 3825524745) (lf 3825524745)) (lf 9224371956933029675162) (lf 3457297) (lf 105564793733166))) (node (node (node (lf 4899086345) (lf 8053850198) (lf 4899086345) (lf 4899086345)) (node (lf 9076653869361651925158) (lf 1044943972181000212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 131957033582820) (lf 3342691)) (node (node (lf 12013723795) (lf 122609505796132) (lf 12013723795) (lf 12013723795)) (node (lf 96718788228421268288176160) (lf 8560136018197622521894) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1153054011597586640) (lf 107214866546746)) (node (node (lf 1826977) (lf 1044957722653294666) (lf 1826977) (lf 1826977)) (node (lf 8781650092566125297806) (lf 7305793462074738245692) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104127525053) (lf 113259361976336)) (node (node (lf 10994520702000933650442) (lf 882780298319101960) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1827035) (lf 3227941) (lf 12214403126)))) (node (node (node (node (lf 1204357) (lf 12885491776) (lf 1204357) (lf 1204357)) (node (lf 26941189349415) (lf 8707745983091911983112) (lf 26941189349415) (lf 26941189349415)) (lf 1892547) (lf 3391803)) (node (node (lf 1206980094170578948) (lf 1004423672310235144) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103916399583387) (lf 120952453464100) (lf 103916399583387) (lf 103916399583387)) (lf 13429788193594314408036) (lf 3416479)) (node (node (lf 1515671) (lf 1062972119015325738) (lf 1515671) (lf 1515671)) (node (lf 15369543813) (lf 846777889042399280) (lf 15369543813) (lf 15369543813)) (lf 2072821) (lf 131954482479176)) (node (node (lf 303139) (lf 74770012078088) (lf 303139) (lf 303139)) (node (lf 16107839632) (lf 8560199086184591867974) (lf 16107839632) (lf 16107839632)) (lf 1958079) (lf 864776895194464284))) (node (node (node (lf 4630585349) (lf 105559559422016) (lf 4630585349) (lf 4630585349)) (node (lf 7583834161) (lf 9003074032256896827400) (lf 7583834161) (lf 7583834161)) (lf 7852564517) (lf 3342661)) (node (node (lf 11745222795) (lf 1062972117002059788) (lf 11745222795) (lf 11745222795)) (node (lf 12953559227) (lf 1098986069003108388) (lf 12953559227) (lf 12953559227)) (lf 7449927727) (lf 1135014318145765392)) (node (node (lf 12550627467) (lf 1004417078058942514) (lf 12550627467) (lf 12550627467)) (node (lf 44535120453641) (lf 1098981670956531760) (lf 44535120453641) (lf 44535120453641)) (lf 8389615707) (lf 13087211606)) (node (node (lf 819750800901554310) (lf 828737101985251336) (lf 819750800901554310) (lf 819750800901554310)) (lf 1794139) (lf 3162371) (lf 138548935098396))) (node (node (node (lf 79187223900077411688054791) (lf 138552290541646) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12617973938) (lf 120952453365780) (lf 12617973938) (lf 12617973938)) (lf 16040911047) (lf 3490139)) (node (node (lf 114909770817677) (lf 12818186276) (lf 114909770817677) (lf 114909770817677)) (node (lf 516155) (lf 909818389160394790) (lf 516155) (lf 516155)) (lf 111225898279995991730552880) (lf 1080971124630487086)) (node (node (lf 121508719730829) (lf 1044942878508122180) (lf 121508719730829) (lf 121508719730829)) (node (lf 1053962173196812426) (lf 1044956066809086000) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 114852675792889672658419804) (lf 8855220860888101011472)) (node (node (lf 3288637449) (lf 8560036922513145774088) (lf 3288637449) (lf 3288637449)) (lf 68725987057755) (lf 3227925) (lf 11677532206))) (node (node (node (lf 79174032212100) (lf 74773166194696) (lf 79174032212100) (lf 79174032212100)) (node (lf 1515577) (lf 846767993437601828) (lf 1515577) (lf 1515577)) (lf 16108036326) (lf 3285391)) (node (node (lf 945853788618670227) (lf 122610311200804) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9445602264933595545760) (lf 9002920926362240368678) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8255332435) (lf 1135009371618508858)) (node (node (lf 1826971) (lf 990906280049344592) (lf 1826971) (lf 1826971)) (node (lf 53331750412361) (lf 8560181066288524214332) (lf 53331750412361) (lf 53331750412361)) (lf 9445872513899808129212) (lf 131951059927056)) (node (node (lf 12550791339) (lf 990866690986606600) (lf 12550791339) (lf 12550791339)) (lf 12987084341976450695248) (lf 3424553) (lf 113261912113206)))) (node (node (node (node (lf 1204359) (lf 1080969471201968192) (lf 1204359) (lf 1204359)) (node (lf 855780147877691534) (lf 8560181037701221892104) (lf 855780147877691534) (lf 855780147877691534)) (lf 1990851) (lf 3375425)) (node (node (lf 10537279629) (lf 1099000913752653832) (lf 10537279629) (lf 10537279629)) (node (lf 138001260109979) (lf 882806686598234148) (lf 138001260109979) (lf 138001260109979)) (lf 1639378441600868452) (lf 3408255)) (node (node (lf 1515657) (lf 122608700391472) (lf 1515657) (lf 1515657)) (node (lf 56630687883271) (lf 936849882931986480) (lf 56630687883271) (lf 56630687883271)) (lf 8121147479) (lf 1597526)) (node (node (lf 1368227) (lf 882780298318872584) (lf 1368227) (lf 1368227)) (node (lf 16309248211) (lf 9003056051943247773766) (lf 16309248211) (lf 16309248211)) (lf 8658067553) (lf 864776896805077020))) (node (node (node (lf 2483200005) (lf 13825065032) (lf 2483200005) (lf 2483200005)) (node (lf 11289920813158002606098) (lf 828739301008605196) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 15638241477) (lf 3457353)) (node (node (lf 13892968591) (lf 105014500835348) (lf 13892968591) (lf 13892968591)) (node (lf 12685107357) (lf 1044949469739221028) (lf 12685107357) (lf 12685107357)) (lf 16175194319) (lf 107212853280796)) (node (node (lf 1286173) (lf 1004410481391730744) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 990899676335603760) (lf 57729259970569) (lf 57729259970569)) (lf 16980599019) (lf 13087211616)) (node (node (lf 8486322024707295297670) (lf 909801896485879816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 138003542139083) (lf 3285391) (lf 85769960816668))) (node (node (node (lf 13355786375) (lf 138553095848026) (lf 13355786375) (lf 13355786375)) (node (lf 16376103096) (lf 107756703318036) (lf 16376103096) (lf 16376103096)) (lf 15503777959) (lf 3440993)) (node (node (lf 936836693155233932) (lf 105015708942372) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1564859) (lf 1044926379994775590) (lf 1564859) (lf 1564859)) (lf 141303419347177) (lf 864791194952532022)) (node (node (lf 990895282651873420) (lf 1099000917779185732) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 100949364644900102929432590) (lf 7305793459875714990136) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139105067245805) (lf 9297996761853464100880)) (node (node (lf 7046733833) (lf 7305676339897124077576) (lf 7046733833) (lf 7046733833)) (lf 14832853149) (lf 3391773) (lf 11677728814))) (node (node (node (lf 5033517067) (lf 74773166325768) (lf 5033517067) (lf 5033517067)) (node (lf 8120705081) (lf 990883183660941348) (lf 8120705081) (lf 8120705081)) (lf 7315742763) (lf 3539313)) (node (node (lf 151734014066692) (lf 134153237332004) (lf 151734014066692) (lf 151734014066692)) (node (lf 581699) (lf 801734195516145706) (lf 581699) (lf 581699)) (lf 16443662515) (lf 12886237248)) (node (node (lf 8191210140627507527822) (lf 1098993770618060882) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 53331750412305) (lf 7453376426261984362564) (lf 53331750412305) (lf 53331750412305)) (lf 115457138689183988937637950) (lf 7084333436405832597532)) (node (node (lf 8633913991695749628042) (lf 7231952413996934955016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 876645) (lf 3260715) (lf 100062001283126))))) (node (node (node (node (node (lf 155653) (lf 1135009369000837178) (lf 155653) (lf 155653)) (node (lf 12617859212) (lf 8560136001704948105224) (lf 12617859212) (lf 12617859212)) (lf 1892581) (lf 3277107)) (node (node (lf 11476787339) (lf 882810539452432392) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 101158828245028) (lf 1531963) (lf 1531963)) (lf 15906726059) (lf 3375481)) (node (node (lf 1237139) (lf 882810541465698342) (lf 1237139) (lf 1237139)) (node (lf 1663171) (lf 7674692304856976687146) (lf 1663171) (lf 1663171)) (lf 1675405039932162148) (lf 105564055994432)) (node (node (lf 6509830161) (lf 630578717843881992) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192721) (lf 9002902928456405270596) (lf 62128917192721) (lf 62128917192721)) (lf 2105535) (lf 819740900531290140))) (node (node (node (lf 1597579) (lf 119859653066816) (lf 1597579) (lf 1597579)) (node (lf 4362477615) (lf 8117504215927661133832) (lf 4362477615) (lf 4362477615)) (lf 7852597349) (lf 3522881)) (node (node (lf 5301739535) (lf 1004396184787566604) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150619963546) (lf 936852081955274788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16175177957) (lf 107212047974416)) (node (node (lf 6107389979) (lf 122610311200816) (lf 6107389979) (lf 6107389979)) (node (lf 1035941177349128326) (lf 1098979471933243440) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16577880247) (lf 16912769148)) (node (node (lf 3691372583) (lf 1044909887320129544) (lf 3691372583) (lf 3691372583)) (lf 2007251) (lf 8657969249) (lf 1080949679992668188))) (node (node (node (lf 13221601413) (lf 983112) (lf 13221601413) (lf 13221601413)) (node (lf 12550824083) (lf 8560181039900245147660) (lf 12550824083) (lf 12550824083)) (lf 7047274567) (lf 3457359)) (node (node (lf 82208726765350394861289480) (lf 122609505796116) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16980123837) (lf 765703199339659302) (lf 16980123837) (lf 16980123837)) (lf 16040911023) (lf 107212853395484)) (node (node (lf 51131384569877) (lf 1044957721713770556) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175328513094792527882) (lf 990900775847247920) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16846119099) (lf 7084252365015470014480)) (node (node (lf 3825606695) (lf 1098953083654012936) (lf 3825606695) (lf 3825606695)) (lf 138003407790235) (lf 3260685) (lf 837765193034842158))) (node (node (node (lf 13356032135) (lf 138554572243056) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669479) (lf 936852081955274772) (lf 135802102669479) (lf 135802102669479)) (lf 7584161865) (lf 3162467)) (node (node (lf 5570207763) (lf 122608834625572) (lf 5570207763) (lf 5570207763)) (node (lf 96716463925156082222497824) (lf 7674674288259443916838) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1085498367919587536) (lf 107214598504502)) (node (node (lf 1319063) (lf 1062972120894373958) (lf 1319063) (lf 1319063)) (node (lf 113813078204559) (lf 8560181064089500958776) (lf 113813078204559) (lf 113813078204559)) (lf 141304224719037) (lf 9298023783451228373008)) (node (node (lf 10920940896786848202788) (lf 801715503818473480) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 778331) (lf 3490079) (lf 105565330604086)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138550948364346) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129754989936780) (lf 7674728314962298044424) (lf 129754989936780) (lf 129754989936780)) (lf 1876131) (lf 3424567)) (node (node (lf 13624500363) (lf 1004413776705437704) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 111055640854564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15772246187) (lf 3187075)) (node (node (lf 12282159239) (lf 1004400584847409194) (lf 12282159239) (lf 12282159239)) (node (lf 11953940559313576148996) (lf 882803388063301680) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2007283) (lf 119859854393416)) (node (node (lf 1319057) (lf 8559919828922833928200) (lf 1319057) (lf 1319057)) (node (lf 14027440272) (lf 8707908145663846449220) (lf 14027440272) (lf 14027440272)) (lf 2056383) (lf 837755298369716252))) (node (node (node (lf 1089541) (lf 138551351017536) (lf 1089541) (lf 1089541)) (node (lf 62126769446959) (lf 9003001974662858768392) (lf 62126769446959) (lf 62126769446959)) (lf 7315693637) (lf 3227973)) (node (node (lf 9731956871) (lf 1004413776973873164) (lf 9731956871) (lf 9731956871)) (node (lf 68723839311931) (lf 990899676335603748) (lf 68723839311931) (lf 68723839311931)) (lf 7584211023) (lf 89619862126608)) (node (node (lf 14698127515) (lf 1004410480989077554) (lf 14698127515) (lf 14698127515)) (node (lf 57729259987013) (lf 990895278289027120) (lf 57729259987013) (lf 57729259987013)) (lf 13872528070710259515448) (lf 1080977171206242382)) (node (node (lf 127005875364007) (lf 765686706262540296) (lf 127005875364007) (lf 127005875364007)) (lf 2007237) (lf 17249050817) (lf 10469769244))) (node (node (node (lf 4764852231) (lf 138546787385416) (lf 4764852231) (lf 4764852231)) (node (lf 16443187379) (lf 91262015537172) (lf 16443187379) (lf 16443187379)) (lf 16577798375) (lf 3293523)) (node (node (lf 114908697059469) (lf 122606686879780) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980091037) (lf 846767993437683750) (lf 16980091037) (lf 16980091037)) (lf 62129722695761) (lf 1135014318951071772)) (node (node (lf 85837127663781805736280076) (lf 1004417079266902084) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1053962173398212802) (lf 1044949469739221040) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 68727329366077) (lf 7084333429808762830864)) (node (node (lf 7046897703) (lf 7231871349203642138632) (lf 7046897703) (lf 7046897703)) (lf 9224371956933029609626) (lf 3490065) (lf 864786792409727022))) (node (node (node (lf 9740205138888510980100) (lf 14965792804) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651925142) (lf 990906273405468692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 131957033582820) (lf 3211625)) (node (node (lf 12013756563) (lf 115461539381284) (lf 12013756563) (lf 12013756563)) (node (lf 96718788228421268019740704) (lf 7748542329347709157414) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1990771) (lf 12483584058)) (node (node (lf 1269911) (lf 1062972121162809418) (lf 1269911) (lf 1269911)) (node (lf 8781650092566125265038) (lf 7674728343549600366652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445872513900345131228) (lf 9664380944)) (node (node (lf 10994736881380318601250) (lf 891787497708060680) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1827023) (lf 3260709) (lf 100062001168438)))) (node (node (node (node (lf 1335429) (lf 927847081589669952) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122137102) (lf 9002893888271801679880) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1892515) (lf 3506491)) (node (node (lf 9731940491) (lf 1044940126038065160) (lf 9731940491) (lf 9731940491)) (node (lf 138001394393259) (lf 127550328537124) (lf 138001394393259) (lf 138001394393259)) (lf 1639371844329750628) (lf 3506557)) (node (node (lf 12416458889) (lf 1099000916034355242) (lf 12416458889) (lf 12416458889)) (node (lf 125357547602052) (lf 882806686598234160) (lf 125357547602052) (lf 125357547602052)) (lf 2007269) (lf 13087211592)) (node (node (lf 319523) (lf 801715503818244104) (lf 319523) (lf 319523)) (node (lf 12470404365078690807826) (lf 8560226107782356140102) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 9445859000902036996286) (lf 105563585773596))) (node (node (node (lf 1409392645) (lf 1135012667535835200) (lf 1409392645) (lf 1409392645)) (node (lf 7583703057) (lf 76969035333644) (lf 7583703057) (lf 7583703057)) (lf 6778560549) (lf 3162439)) (node (node (lf 13892706443) (lf 1099000914021089292) (lf 13892706443) (lf 13892706443)) (node (lf 1548475) (lf 936857579513495588) (lf 1548475) (lf 1548475)) (lf 7449731119) (lf 819744752848519196)) (node (node (lf 14698111115) (lf 1044957721042681906) (lf 14698111115) (lf 14698111115)) (node (lf 57729259986953) (lf 891820483057057840) (lf 57729259986953) (lf 57729259986953)) (lf 8389615675) (lf 138551552344150)) (node (node (lf 1035927981531652258) (lf 846751500763168776) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 51133398278219) (lf 3187075) (lf 927827291588378652))) (node (node (node (lf 9597689991) (lf 786518) (lf 9597689991) (lf 9597689991)) (node (lf 134153036562610) (lf 91262686642196) (lf 134153036562610) (lf 134153036562610)) (lf 16040911015) (lf 3318163)) (node (node (lf 114909770817673) (lf 14965669924) (lf 114909770817673) (lf 114909770817673)) (node (lf 516151) (lf 936839987327270950) (lf 516151) (lf 516151)) (lf 132507192107241) (lf 95668451344430)) (node (node (lf 846764701413228684) (lf 1044957722250641476) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8634058124478159274122) (lf 1062970465587003440) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 114852675792889672658288700) (lf 100065222246416)) (node (node (lf 7046832165) (lf 8707610875103090622472) (lf 7046832165) (lf 7046832165)) (lf 53332555816989) (lf 3277077) (lf 95663954657326))) (node (node (node (lf 1138699) (lf 122604673466376) (lf 1138699) (lf 1138699)) (node (lf 4362543159) (lf 882796790993436708) (lf 4362543159) (lf 4362543159)) (lf 16108036324) (lf 3375473)) (node (node (lf 1243008891726479364) (lf 127556167467044) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1153027620231151776) (lf 8560226090190170095654) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 7718199347) (lf 105564055601216)) (node (node (lf 1237135) (lf 1099000918584492112) (lf 1237135) (lf 1237135)) (node (lf 62127843434569) (lf 7674755365147364638780) (lf 62127843434569) (lf 62127843434569)) (lf 9335178535360133824700) (lf 9664659472)) (node (node (lf 11745452171) (lf 1044909887320358920) (lf 11745452171) (lf 11745452171)) (lf 12987084341976450695200) (lf 3506473) (lf 12214599734)))) (node (node (node (node (lf 1335431) (lf 105561169920064) (lf 1335431) (lf 1335431)) (node (lf 1071961176664260774) (lf 8707754990291166740488) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1990819) (lf 3408193)) (node (node (lf 10537246853) (lf 122604941901836) (lf 10537246853) (lf 10537246853)) (node (lf 138001260044443) (lf 891813885987192868) (lf 138001260044443) (lf 138001260044443)) (lf 139104396091627) (lf 3441023)) (node (node (lf 101165808402568) (lf 122608834625584) (lf 101165808402568) (lf 101165808402568)) (node (lf 98531217785703672605851654) (lf 945857082320945200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147447) (lf 14631067738)) (node (node (lf 1400995) (lf 891787497707831304) (lf 1400995) (lf 1400995)) (node (lf 14698569875) (lf 8560235120479169036368) (lf 14698569875) (lf 14698569875)) (lf 8658067521) (lf 8855301932278463594524))) (node (node (node (lf 4630683653) (lf 704584) (lf 4630683653) (lf 4630683653)) (node (lf 11289920815357025861650) (lf 846753699786522636) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 16443613413) (lf 3162443)) (node (node (lf 7600842263877932630150) (lf 12818186260) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16980091067) (lf 990907372917112868) (lf 16980091067) (lf 16980091067)) (lf 16175194287) (lf 10940022812)) (node (node (lf 15944730714125) (lf 1004411580903374904) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874249) (lf 1044942872669356080) (lf 57729796874249) (lf 57729796874249)) (lf 16980599003) (lf 131952335061104)) (node (node (lf 3288653861) (lf 936823494652755976) (lf 3288653861) (lf 3288653861)) (lf 121510733373595) (lf 3293443) (lf 1134992876326617116))) (node (node (node (lf 11208351879) (lf 16107044960) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 114354578391060) (lf 1499191) (lf 1499191)) (lf 1908841) (lf 3473761)) (node (node (lf 936836693155233928) (lf 105015977410596) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1564855) (lf 1098969576328527910) (lf 1564855) (lf 1564855)) (lf 132507057856721) (lf 13087719478)) (node (node (lf 990895282853224588) (lf 1004413780866187334) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 114912858300615) (lf 7674728341350577111096) (lf 114912858300615) (lf 114912858300615)) (lf 139105067245789) (lf 864770298124697616)) (node (node (lf 3825606665) (lf 8117333079141820743688) (lf 3825606665) (lf 3825606665)) (lf 139103053766813) (lf 3490077) (lf 131953073193006))) (node (node (node (lf 9597722763) (lf 122604673597448) (lf 9597722763) (lf 9597722763)) (node (lf 12953526455) (lf 1044926379994693668) (lf 12953526455) (lf 12953526455)) (lf 7181262891) (lf 3178869)) (node (node (lf 1243008891726479364) (lf 134155384815652) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 614467) (lf 846770192460939306) (lf 614467) (lf 614467)) (lf 16577880243) (lf 12885450816)) (node (node (lf 2214830097) (lf 1044957723861254236) (lf 2214830097) (lf 2214830097)) (node (lf 62127843434513) (lf 7674737355146901635140) (lf 62127843434513) (lf 62127843434513)) (lf 2105595) (lf 783712103512260636)) (node (node (lf 12684976269) (lf 8560117987306438590472) (lf 12684976269) (lf 12684976269)) (lf 942181) (lf 3309867) (lf 864793387868880954))))) (node (node (node (node (node (lf 90119) (lf 12483035194) (lf 90119) (lf 90119)) (node (lf 15839232170) (lf 9002857859474782650376) (lf 15839232170) (lf 15839232170)) (lf 1925349) (lf 3309875)) (node (node (lf 13624270987) (lf 1004410478170505224) (lf 13624270987) (lf 13624270987)) (node (lf 33539064487979) (lf 103358119936036) (lf 33539064487979) (lf 33539064487979)) (lf 16040943787) (lf 3424633)) (node (node (lf 1237127) (lf 945860936248999974) (lf 1237127) (lf 1237127)) (node (lf 1728707) (lf 7305793452179133595690) (lf 1728707) (lf 1728707)) (lf 1675407238955417700) (lf 1135012670153392192)) (node (node (lf 6510092321) (lf 7231754255613330292744) (lf 6510092321) (lf 6510092321)) (node (lf 12396716473473078771784) (lf 8560226106682844512324) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 2056439) (lf 837755297430192156))) (node (node (node (lf 1335443) (lf 12885688384) (lf 1335443) (lf 1335443)) (node (lf 3288719377) (lf 8560226073697495678984) (lf 3288719377) (lf 3288719377)) (lf 7047258181) (lf 3547567)) (node (node (lf 3154239495) (lf 1004400582834143244) (lf 3154239495) (lf 3154239495)) (node (lf 9224227823600260169882) (lf 1044938474622779428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16980517101) (lf 10939924496)) (node (node (lf 10537361555) (lf 127556167467056) (lf 10537361555) (lf 10537361555)) (node (lf 126457193447558) (lf 891816085010481200) (lf 126457193447558) (lf 126457193447558)) (lf 16577781943) (lf 16912449603)) (node (node (lf 6912663591) (lf 1062924286098046984) (lf 6912663591) (lf 6912663591)) (lf 16443482323) (lf 8657969217) (lf 1134992876326420508))) (node (node (node (lf 107761535877253) (lf 16912449608) (lf 107761535877253) (lf 107761535877253)) (node (lf 16308920467) (lf 8117504218126684389388) (lf 16308920467) (lf 16308920467)) (lf 7047274535) (lf 3211601)) (node (node (lf 82209907429036952849072140) (lf 127558314950676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 139101174472861) (lf 7453250308979743342630) (lf 139101174472861) (lf 139101174472861)) (lf 16040714415) (lf 1080971123422527516)) (node (node (lf 51131384569869) (lf 891820491177246788) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328519691862294538) (lf 1044943972181000240) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 9298289549712696230074) (lf 85771570872336)) (node (node (lf 3288653833) (lf 747672308155727880) (lf 3288653833) (lf 3288653833)) (lf 9224371956933029675210) (lf 3293453) (lf 9297996778346138517550))) (node (node (node (lf 7305658333200028598407) (lf 16912449656) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135801968418983) (lf 891820483057057812) (lf 135801968418983) (lf 135801968418983)) (lf 8121032777) (lf 3228003)) (node (node (lf 5570256915) (lf 111063492804644) (lf 5570256915) (lf 5570256915)) (node (lf 96718788228421268288241712) (lf 8560118003799113007142) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1153054011731837136) (lf 1135014320695902262)) (node (node (lf 1319055) (lf 1099000917913403462) (lf 1319055) (lf 1319055)) (node (lf 8781650092566125297862) (lf 8560226100085774745656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104664527069) (lf 9664266256)) (node (node (lf 10920940896786848202760) (lf 828737101985349640) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 778327) (lf 3178789) (lf 864791190456238134)))) (node (node (node (node (lf 1106053) (lf 1135009369001033786) (lf 1106053) (lf 1106053)) (node (lf 15839232140) (lf 8117450172732132589576) (lf 15839232140) (lf 15839232140)) (lf 1925351) (lf 3522871)) (node (node (lf 1155085) (lf 1004417075240370184) (lf 1155085) (lf 1155085)) (node (lf 103916399648939) (lf 114354578391076) (lf 103916399648939) (lf 103916399648939)) (lf 1941613) (lf 3219847)) (node (node (lf 12416376969) (lf 1004411579963850794) (lf 12416376969) (lf 12416376969)) (node (lf 11953940559313576148996) (lf 990889780730806320) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980549861) (lf 13087014984)) (node (node (lf 1581217) (lf 74769206771720) (lf 1581217) (lf 1581217)) (node (lf 131955422773392) (lf 9003056050843736145988) (lf 131955422773392) (lf 131955422773392)) (lf 2023663) (lf 837755299040804892))) (node (node (node (lf 1409359877) (lf 927847082797678656) (lf 1409359877) (lf 1409359877)) (node (lf 62125695688721) (lf 8707908112678497615880) (lf 62125695688721) (lf 62125695688721)) (lf 7315693605) (lf 3260741)) (node (node (lf 11745239183) (lf 1004418175020449804) (lf 11745239183) (lf 11745239183)) (node (lf 68723570860061) (lf 1044942872669356068) (lf 68723570860061) (lf 68723570860061)) (lf 7584210991) (lf 1080953530431176720)) (node (node (lf 12550627475) (lf 1004411580500721714) (lf 12550627475) (lf 12550627475)) (node (lf 40136939708425) (lf 1044938474622779440) (lf 40136939708425) (lf 40136939708425)) (lf 13872528070710259417144) (lf 113262784872526)) (node (node (lf 127005338427527) (lf 74770012209160) (lf 127005338427527) (lf 127005338427527)) (lf 134155184259268) (lf 17248952513) (lf 131951865233436))) (node (node (node (lf 4764917767) (lf 13825212494) (lf 4764917767) (lf 4764917767)) (node (lf 16443220147) (lf 3221520404) (lf 16443220147) (lf 16443220147)) (lf 15638257863) (lf 3342675)) (node (node (lf 114908697059465) (lf 105014769303588) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091037) (lf 882796790993518630) (lf 16980091037) (lf 16980091037)) (lf 62129722499121) (lf 878307492130979886)) (node (node (lf 121506572230797) (lf 1004418178778546244) (lf 121506572230797) (lf 121506572230797)) (node (lf 981897982089117834) (lf 1098992666072973360) (lf 981897982089117834) (lf 981897982089117834)) (lf 68727329235005) (lf 783705504831881232)) (node (node (lf 7046750217) (lf 7674593206973476683784) (lf 7046750217) (lf 7046750217)) (lf 9224371956382669815962) (lf 3522833) (lf 8855301942174068244526))) (node (node (node (lf 9731907719) (lf 1004379691844468744) (lf 9731907719) (lf 9731907719)) (node (lf 9076653869361651826838) (lf 91262686642212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 131957033582820) (lf 3178861)) (node (node (lf 14161240211) (lf 122609640030244) (lf 14161240211) (lf 14161240211)) (node (lf 869299194305118368) (lf 8117477210822571278374) (lf 869299194305118368) (lf 869299194305118368)) (lf 7852679251) (lf 102265520914490)) (node (node (lf 1269903) (lf 1099000918181838922) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 8560172059089269456956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445872513900345131196) (lf 119856431841296)) (node (node (lf 10994736874783047434250) (lf 909801896485978120) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 70925010313297) (lf 3309861) (lf 100063611781174)))) (node (node (node (node (lf 1597573) (lf 105558888218688) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 7453376393276635529224) (lf 96218744414351) (lf 96218744414351)) (lf 1990891) (lf 3522875)) (node (node (lf 10537246859) (lf 1098953083654234120) (lf 10537246859) (lf 10537246859)) (node (lf 102816351084699) (lf 129749620228132) (lf 102816351084699) (lf 102816351084699)) (lf 1639378441600868458) (lf 3359103)) (node (node (lf 1319049) (lf 105015708942384) (lf 1319049) (lf 1319049)) (node (lf 1630279) (lf 891813885987192880) (lf 1630279) (lf 1630279)) (lf 8121147507) (lf 138551552344136)) (node (node (lf 352291) (lf 828737101985120264) (lf 352291) (lf 352291)) (node (lf 12470512451469747699730) (lf 9002947965552190685254) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2105473) (lf 7600923335263932383260))) (node (node (node (lf 2483134469) (lf 105561170116672) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446929) (lf 936825693675880460) (lf 62126769446929) (lf 62126769446929)) (lf 15906709733) (lf 3211591)) (node (node (lf 11745222791) (lf 12818087956) (lf 11745222791) (lf 11745222791)) (node (lf 12685107357) (lf 1044943972181000228) (lf 12685107357) (lf 12685107357)) (lf 16175194347) (lf 837759151358033948)) (node (node (lf 14698373275) (lf 1062972119552196658) (lf 14698373275) (lf 14698373275)) (node (lf 57729796874309) (lf 909834881834975280) (lf 57729796874309) (lf 57729796874309)) (lf 8255135803) (lf 119859854639194)) (node (node (lf 1035923583015338118) (lf 882780298319003656) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 104576584825608357357895706) (lf 3219847) (lf 8855364982673246896156))) (node (node (node (lf 10134560903) (lf 14630518874) (lf 10134560903) (lf 10134560903)) (node (lf 16376070322) (lf 101158828245012) (lf 16376070322) (lf 16376070322)) (lf 16577781959) (lf 3375457)) (node (node (lf 720655664502898824) (lf 105015306240036) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516143) (lf 945847186716229670) (lf 516143) (lf 516143)) (lf 132507192107217) (lf 107214061633582)) (node (node (lf 990879889489084556) (lf 1062972120760156228) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1695823) (lf 1098999263142838320) (lf 1695823) (lf 1695823)) (lf 114852675792889672121417788) (lf 7084387473004291375120)) (node (node (lf 3825508361) (lf 9002758780282980319240) (lf 3825508361) (lf 3825508361)) (lf 68725718605853) (lf 3293461) (lf 1080959575597318190))) (node (node (node (lf 2885787659) (lf 74771018842120) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023607) (lf 909818389160312868) (lf 66524816023607) (lf 66524816023607)) (lf 1925227) (lf 3457393)) (node (node (lf 1243008891726479364) (lf 129755190755364) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1153027620231119008) (lf 8560280133385698639910) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16577896691) (lf 107215269199936)) (node (node (lf 1564815) (lf 1044957723190165586) (lf 1564815) (lf 1564815)) (node (lf 44535523123217) (lf 8117504244514963456060) (lf 44535523123217) (lf 44535523123217)) (lf 9445872510601273245884) (lf 138548129792016)) (node (node (lf 15772016811) (lf 1062924286098276360) (lf 15772016811) (lf 15772016811)) (lf 106390194929471084095471648) (lf 3162411) (lf 12214796342)))) (node (node (node (node (lf 1597575) (lf 1135012667535720512) (lf 1597575) (lf 1597575)) (node (lf 1071961176664260750) (lf 9002902895471056437256) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 8929278100447367282850) (lf 3440961)) (node (node (lf 702640716170477700) (lf 105012755988492) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7010609527555859234970) (lf 936849882931986468) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16175177963) (lf 3473791)) (node (node (lf 1269787) (lf 122609103093808) (lf 1269787) (lf 1269787)) (node (lf 127007486173319) (lf 990893079265738800) (lf 127007486173319) (lf 127007486173319)) (lf 7986798679) (lf 1335392)) (node (node (lf 1466531) (lf 909801896485748744) (lf 1466531) (lf 1466531)) (node (lf 1089990970752647314) (lf 9003056057440805912656) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8658034801) (lf 10469572636))) (node (node (node (lf 4630814725) (lf 14630469704) (lf 4630814725) (lf 4630814725)) (node (lf 12550856883) (lf 7674692288364302270476) (lf 12550856883) (lf 12550856883)) (lf 15906676933) (lf 3195211)) (node (node (lf 1187857) (lf 14965669908) (lf 1187857) (lf 1187857)) (node (lf 1581245) (lf 1044956066809085988) (lf 1581245) (lf 1581245)) (lf 16040943823) (lf 13087506460)) (node (node (lf 18143888187405) (lf 1004418177973239864) (lf 18143888187405) (lf 18143888187405)) (node (lf 12101532530700077023240) (lf 1062957271447273520) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 16980598971) (lf 131954482544752)) (node (node (lf 3825524773) (lf 990866690986508296) (lf 3825524773) (lf 3825524773)) (lf 138003542139035) (lf 3408135) (lf 1134992876326813724))) (node (node (node (lf 13355835527) (lf 983136) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855654) (lf 120952453464084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 62129454227529) (lf 3490145)) (node (node (lf 936836693155217544) (lf 107764957872164) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1564847) (lf 7453286337776762372134) (lf 1564847) (lf 1564847)) (lf 141303419347153) (lf 107214598225974)) (node (node (lf 270359) (lf 1004417079401119814) (lf 270359) (lf 270359)) (node (lf 131405666967755) (lf 8117450199120411656248) (lf 131405666967755) (lf 131405666967755)) (lf 139105067245757) (lf 105562780467216)) (node (node (lf 7046897713) (lf 8560054936911655288840) (lf 7046897713) (lf 7046897713)) (lf 16980353181) (lf 3522845) (lf 95665565466670))) (node (node (node (lf 10403029131) (lf 860278797419986952) (lf 10403029131) (lf 10403029131)) (node (lf 1515703) (lf 1062940778772611108) (lf 1515703) (lf 1515703)) (lf 16040960235) (lf 3277173)) (node (node (lf 151734483853316) (lf 105014500917286) (lf 151734483853316) (lf 151734483853316)) (node (lf 680003) (lf 882798990016774186) (lf 680003) (lf 680003)) (lf 16846315699) (lf 13087801408)) (node (node (lf 4362346525) (lf 1062977070374420584) (lf 4362346525) (lf 4362346525)) (node (lf 62128917192777) (lf 8117459212916736180292) (lf 62128917192777) (lf 62128917192777)) (lf 2105591) (lf 8855220867485170778140)) (node (node (lf 15906349227) (lf 7231970428395444469768) (lf 15906349227) (lf 15906349227)) (lf 827459) (lf 3359023) (lf 105565599039546))))))
set_option maxRecDepth 524288 in
private def p17489 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb20f6c19703d907c60cb81f083df065c0f7465383062ec21fbc3e307ed098616a8260868b0bf41a2425f85aa097a0f5c19703d508f60cc823c8c4f0b445d042e985a20ba2173c2d105cd0b9616882e486230be4188439785fe0e5a18ec2fb06390e5617f8394876f0f941db46258c4e189230bc6270c2d183e313860e8b9f189c2e741618cc205822eec6610bb9186633086528b9b19842e645f18c3217c22e4c6190b91182630c8608801b195400645c78caa171a326c6550c9916f633c85bc8cef19e433b46458cf2191231dc6790c75194634486508c731a2431c467f8d261a42309c6930c25199634c86648c831a6432046118d321842305c6990c1519ce339867e8c8f1a3c32345e58d1a17922d9c68d0b65192634686488af71a7c2bd466b8d4215ea334c69b0af5199e34e857a8ccb1a5c2bd44038cce100a2f2c6650805178e33584028b8319a420141618bca05822dfc5e302c1014e2df80528b7b1704029400d8b7a00322dcc5b9001916ce2d9800c8343064c21581a085170b4c145428d85a60a321d8c3e707610d6e1f4835a86870bf41a1434785fa0d1a1ccc2ff07310fd61f183f487e70f8c1f94c43830e310a24dc3eb0935308e0cd8c229853067461442f385060bca5f1c5a917c52fee1828bfa97fb0c145fe45c38a02170a5f6c30517d92f2617c8bc897ab10bc5ea4bd985a62f625f7c30517dd2fae1f58bea89d70b7c2754c59808a2eda10ec2df0439088e16f822286df0fb41b743c787d60f1a1aac30506a90d3e182834e869b0c141a6436987da0da21b3c3ed06cd0db61f6836c84d70b74135426f85ba09ba138c2dd04e10a9e16d82a685430b6c150429f85b60a7a0dcc19b037106d60cd81b48377066c0dd439f860e0e7a0d9c19b03650c9e181832684d30b74134426d85ba09b2124c19f049107ee0ce81fa864b0c0c192432186060c82191c30306450d46182835086a70c141a942f185b20bc2177c2d905dd0f3e1f583ce87970fac1e543c987d60f221e6c3eb07992eae1828baa86530c0c19442c783160b1a62bc0450629315625e84e898a7037402e81b6843f06cc0dc8455043d17ce34485f28c1b1a243064c51897a138a627c18d01b93136282830f189718c43404c4981c630c2623c18f05e90ca6032845b065114e60cf853f0a720922622c0b7016600aa187c2f9061d310e1f185a907e9310616f80af09d530fe09a80ab02f530f621b84708bbf189c2ef4c2b830e30aa61dc18d02390fe61f183f89873114423844b7897212dc20f4c3785ba04241344c358cb61a1e34486869867026c0ad4c3185f200f407d8c0b061d30be094809702a930b62d584a70add30ae1f185a907ea2f941754c29860a123420f42a385b60a8a613c18902da0562612cc21184701640dc4c2188b211542ca423b833208ea60fc1890239307641587b10556202a60dc10904dd3066181844f064918de0cd845103690bce16c818f05860bca2ffc6370bfd08560518214854b0b6c1524c1785b614fc152422185be088260ac2d903160bba262c21d09831314260841e86170be41854c13832e01dc0f8486590b221941e9885c982300e4607c42d062118c632a8630981b039401d8bc5177f2efc07d45d78caa175a605c6330bb318642ec4c09881e10442a34bad88b62eb2163c2c7180f16b417a4c0583220bd2601c42f08f6065c03b8bd503de30062fb85e697230c0c1f683288c0301ec0f740df8d1a180206cc0df02ce03623a6c22904661d32559cab3086610bc5c84ab3956210ac5594a7583a6071c53a4bff9512070456745c381e20e7a186c033061a01b42e1862a97c70b445f14bfd81060d3a5fdc12d02520d3a5fcc6990bfd2fde52781c114a905261f183f702922fd632c85db8d26176a29dc53b0a72107a5f9c0af01b92fc65478ad5038227c20dbc19b036d2fbe0418350975b066c5d642f785b20bda1eec53d07ba15ca1b5c3ed01760daa5f6c08306a52fae2a0839b07952fa6167857497cf0f8c0c38be307ee2f96311865f8cc2197a5f1c18705d92f6629b8125051505761f582db0a8a16520adc15b02c6057224cc40317b212622f4c5e90b871a3c2e14be1897a139a5efc5ab0ad92f7633885ea97b7152c24c4bd98cde1a343324bd78a96141a5eac193006e06825e9c47909292f460c981a0979f11ec24a4bcd89321a0e31686718d0619c25e5c54d0a0d2f26218803d06212f1e07280fc978b10cc0d045e1830205841fa85e10d32195a5e1c2ff09de03941cc4bc181fa2efe2f685d58ce617525dec4bb09cd13ae25e8220893714f41e54497860a2ef21fdc49b07f6125a272c4e50b0213aa5dec48d011a0d4233ac6010d1a19f21b5c4c706d519b616f821e8aef0fb4263836e8aeb15d42be85768c7f042413f811c8c7b0fb41b546378d3219d231ac68d0c7916d62da86348bef1a342fb46058c6e18fa2dbc5b70cd916ee2dd86048c6f16dc31b4bbb89322ee631e868d0cdd0c56180843b0629086e16f821a976f0c0418a4bb58c0617e634185f88b971974086c6790b95042e086810b00552ece083810500550bd616c82f49763028c11580c8975f139c21b84e8975b01940dc42eb85a20baa5d5c129025a0d4a5d2cba5174e2ea642083850ecd2e9e1bf8375109d2e9642e87730702210a5d1c05d00c205ea5d0c18705d1) (ReplayFast.packedGroup 6 0x153446e824b11b6234c0e2842091c7084c46943ff917a0ffc21888de87ff22f467c82db05ba237c47d84fb0492038447688b7007a109c21683fd07fe10840ca82db05ba13ec124801b049e237447a889f11ee340446789390ba219241cc83b3120e239c03d85b300a233bc471493981fa05141d588f0917b108445e8435086624e24acc2c904b5254e1888683092924860708952917b22f448c46318c622f2245ec421037a22f421081bd007e33e45e8892101ca2efa49cc959049a24e248cc421037a24625e5c4ef179524e60df89389a230b6c16f8d0e9a1314ac2824d0185b60b7c2428d0e99f70ed41a3488597ba1252001c2870005181630283448843108416e82df0c6e22124bdc41703f5254e07282db05ba33e412484fb12f5249e07180e511ae33e44764895841e081424281fa910b340444288950852109c46f489592a610d447a48859a021084688888519d6249c44a4947881e12aa444c2cb095522162108d0119f622144448947066a342268bc0e501f5222667d832d067633ac4444885884234046888885007e2402442cd01110a10822ffc22f197e17fc10a4d1191be23d467d88e3065a344446b8c49116d345631784f10ce61412442cceb03b62212689c6310d11344616d82dd05be06cc00d8249082206d2687c08103f5249e0e989269a1b054c1034d0b80ee0242684cceb1109341e16d82df1a0b123404681fa9a03108468082df05ba10140da4d0388fa0d12680c42105ba0b7c5db800f036533fe1ac876a99fb1044124458d8b1a05c41d183a9079533ee16e82df1957116c03281ba920f120c5f649058032027a45dc03f086a0c4431985f117a1108621088ba920332ac5e848cb87722fb243fc05b064d108648088cb00762efc465803b17a2108421a890519a621fa480c0e501c6241c4808cf985b60b74078c0f10a02092267bc483095523fe21d8cd2892719c42494003800600140f88bb5047921fe47f88cb03a621fa67ac38901b933ce23d8c1299e30a1c11e4cef889e0c9a676cbd10a0a19cc2f64cd380862eda2e5c5cb19a533ae16e82df19d301640d94cbf895e32fa673c389178913fe0ce819b043913f627f84fc99cb14d42ab42f58056311417a4ce388823162670c57f0b1e138a66fc18f05dd337609b8545079515562cd855499b702ac056802a99b304a40938cd780e201bc0154c6d98da0bb215ec2bd182d3356293827099a706141c083f899a3148c0818260999f0f640a64ccd8506301a665cb47065e2cf2664c50304b1301e0c88c06998f075c54a49fd93fa331c55181d31641331e0f081db150927f64f389fd03aa26ca662c2bf1809042e085802b048209b23dbc37f06e61eda3d2c3790f49319e63383f4980f0afc17742c38586301a661c12b056e0552634c2db025605ea29bc4c701760db223ac18718d1049629b812488e711cc2028474998302dc0d582209913061464480c8996f131c65b4cbf845e134265ec85f07b21ec2322c6450cb919ae09381568aab0fd45ff85548c1f183c3354c0d8b36303265dcc45044132e61838305079132de05d8220991b04ac0ac4643991a190a65ac13102f50f361e6816f0c790bd60fa866c85670acc17a4c1b8176306a659c5c90c6532c60b780dc98c7061c6314caf8156036a656ca27137a070c4e742eb85d605342ee86229957322c1874c938b56129c5f042f5992e07cc17a816302ce324a602c5af18090a36090828c9953049c094802a851b0abc1464c078322301a27ec4fd0b29062e0c58ca78b5e0bd2652cbab06dd32560958c949947122c0fd4ca18b66327e2f38bd08b9f028c25785ce993b0ac42ce82ea993705f464c814b855e052a64cc3d90b360fda64bc1f30afa1604152816f076d32560f98c93876e1624152428d8a6a0a32647c59d191d32462d784e8991f0bac2ab867f0c3918ee31d865c991b19441d84c8b8be218ca644c5cb07f1321e0ba811c990b042c1374c8381520d6a350c545079d1996272820301b11486252841e87c7026404a802a85a7148c08183b0829714d409082d307b2166c0c083e30cae196430885db0cfe0a34145814b029a155c2aa86a100ee11ec27880e3092a19bc2fb80df0bca07bc11d852109661992640c18d01ad31fe084826c98fb02b406e43b783e619b2092c125076d31ee0fd820898f301640db4c0d981a0fda63bc451036d31d625d80b109d22ebc607836c98e7116c1934c718312055a637cc690cbf188c32f83f898db17343114c6b815e19b2634c5a905d5319e5fa814c98cb02bc6124c638b520bac630cbe507ed317e21c847098bb19dc2694c5b895a0c641ad4c4d86320cfa02bc05700e530fe05781f3184b12f43364c1b898e19b2607c44f08e130362ab8bff8cfe19625f3c1cf15292f6e311865f1885015e02a805702f52f5e00685c08cf7063c17b45cf818e13442e7867a978b12ec1b64bb1886231325d0ca8908622a6253ac59b07b20fd23a6c4bd0439185e30b86628d43155421585568bc30f8c2f0421f8336087a34fc2dd1835131616f84c48d3b066c612414983020522186c2f906191a6e53a8bfe8d3310ac5eb469788662f2a349c42b17b50b461688be68d230fac61f421585ae0852347c2350e991a360c98c0c8d130be4607460188fa180233cc5af09cd198601d8bc48cab10cc5e842ed85a2)) (q (ReplayFast.packedGroup 6 0xd44634395806a050c07f40f781ee25dc1aac3eb07da0d3c1a68021082e0e7a17fc8e30c6503de1f583ed01ee2ff445840f781ee231a17dc3eb07da0234246835481ef03dc0b0897e81ef0bec07b8955075a0ea44c0848f011e162c2c1816b02e625f40ab856d0a961eca07bc03501ca0bfc07b8c1085f7050c4be813b09da050c4be82fb072913b61f584038a920f821f2c3a907420eac463895512ee260401e8bc901ca03da1ccc6870a5d0e561d48954868f0fac0d442fb87d60fb45fe834d069e05844588477081e00644bf8b9112c60bec2168bcd18210c6e0d483ae81ef302c07b431385da3174310428b801e10145db428987d6038407280e3115e229c280839e847b22bc45381a9860e170a0b0c3eb07da04fe241834c827b016c19141018b361562074c545026e0a92073c479085a254a029c06518e500363db87a50f41002e09e800d0016010c4c780e509de00b4008805313760d4c1d983990c9e176407340538086263c016805281cf2f1c0a18160801704f4346800b027a10cc00684ef008600b40088bd10bce19241cc83b306a6267c1da8100814f114444f400b801a04f402180e5086613bc0168bd10bda19cc283800b0a9e0402005c4ef086600b402180e517a217b433985070a9214142f785c700160c4c05389970a5626941d489a30a96269c25584dd132626840608090814f010c07280e9132a092c4cc400d827a010c0168477001a029c072898f133e19542f3863501ce04061d489a2814f04f400684ef008600b400780a7131e267c0c9843300f2327c207847705fe19242f285b3072e0c6c67840a7827a0034021802d014e1a3409e40e780f233ea053c9bb00a70d1c0b0400d88ee13bc021802d001e0bfc241848d027e08e4073898f138626b4072842b032e01dc45b800d182607bc05380530bc9029e021866f0729014e17f86490b660e641cb8101014e06a418d8bd90c26014a073c13f047200b4021848d090611dc27782ff032610cc11e8bd101ca039c2f385ed10e621c44d389910bee179433986971806304c2838505096614d42cc85190cd2184c145413f808604fc11e80e901ca265211ec433001e00b402184ef090612345e885ed0ce6141428385990bd619c40c9847705fe179c2f28649081e0e641cb83e50a660c9c11e869305120ea44ee42898a3e064c03b8c030b660b5c2598101014e06a418d85bd0af508f64f08a1d00ee0c6c2d9413f801e00b4021848d090611dc277887b131e21dc4e189ad13620394215819700ee08f4144800d03de04fc33883958d2605861d489be827f039427782ff0c96174c20185b9072e2f1c08080a703520c6c09f85be801b103c23b82ff0bfa17e4326800d08060e5c18d8160847b08f45da8cf282c30c9c4dc413d808600b44d480e5138a04f45198cf9178104f60218a2d144627140c989a901ca225c44c8313005a0054008830105fe120c1a983b31a0217dc3248399072a10041fe84ed1776107c50381ff13c601dc60981ef0b66029c4eb810114622efc2f785d701fa04fc09e81610c2a13ca680c0431352039401685d119f203f2516c043135200b4516834780f203940a183b501fa174431a8649068e10041cc44f389e613d41454cf9828628b61d48a2c93af114422789d700a2287a2dfc5bd0b7d2f065e08bd499e30c9c4ce4bcb82822f1a5dfc42917a12eee0a0893997822f4247bc48306a123b620781b691cf12341a948dd89960e2a46bc209041e0ad40fd48cf8232044c0bd434580f211e41a248b79796050434085d7178d227e13181b88f8f092c10745fb8a2215ba2ddc07908f22eec1a2428781d208f444f8bd083e300ec14380e303e217ec2fb85bb0bce08f41fe8bd081eb03d445d87c6913f037c2f347c7923203d2175c17f05d51f0e08d82568c1310d401f8bd083d7189434540f583d6237c44f8bbf116e237446b816902e2038c01e82590f8604ec0ac80f50ba2037c1d387c711da233c27a8cf08bc708f430485e28f87038c46e842105b60b7c3e388cf050e1f0c27a88ed11a6084c473877891e3123c10347c391ba038c3e388cf050e00f411e86070c12175c3e180fd11da239e0a283a711e11f1e68088f7085a24e23e1c8dd0c66193c1cc87c30f8e1a2447b47c78766159c48388f1076a239a3e1c42105b60b7c16c868911ee340446788d3050e084c3e3877905621f0a5dfc1eb11be227c46b88b7007a080c47b89218fc218cc34448fb886200f43f0863306211f8607188e28f071e0c3f282ab0fc122f6227887e87ff071446941eb917a0ffc46f81eb11f6093c45b88dd124224e601e83110c66176449c46318c621a02493c39911eb193c471c5d901f507ae45e83ff113e237c0f588b705b60b7412480e10cfb00f420dc41b0baa03ea20dc62f179107ae67c88ed09de105c68888cf11ea23dc49381eb0a0e19f4324839907662fb4473807b08fa238a0f5c4171a22233c123841b08420b6c16f88d30406084c46e854f11e207ac03d88e7120e2efc15682b107b61de25dfc2db05be0b643e182af07b61dea0f5c42104260be40cf819505b60b7c16c81eb0f860abc3bd8097013a22dc015803d01fa01242d985d083d7108410982ad056207ac2fe88b70bae00f407e4927924e22da471c5f71a22233c21088e303dd23d645b8cf911da13bc31886810a0e) (ReplayFast.packedGroup 6 0x1d3a117c237045e1f2240dc0150046027a3ebc00f120908ae3eb822b1035287e3908a1f0e3129f6165820e8b33166441c47c585561f124b5c43d09551cf62c9859101d625aa382c2c9041d182e0448a7c867f182c19f46d58e7a1c1411686d496fb168c1744b7b8f362004157883896cf2d9c3d98789855a1e225b3c995055620325b1c5130ae12ade1568786945b28b44094ab5873a0f3a555c0b106d124862d18920955302b40334a7d890e07ea525c5f70715240e229832082cb05944814a498596142c6164a0782ca281a519c19d041128c64ca8852945b210c11687d2944f082c15181fa944710dc2f24a1f86e61c2250dc0b10715286603f807d02f5285602f832482c7058c6584a0d904e20841b9881293c705944f145e187aa048c2f0499787b2265c43d43fd933e146c1fe4981939e074c53c435b86e60c641fc8645190502a6054837306b5192e325898094130aac46649dd84fe27724c9c5131325281e0ba80dc93c705d406d426b8336067c13545e5889611aa1d8c4c30bc9040e08183b087370e6c1e349e184fe31fa4eec24318fd275e55b832f155d274e0ce819b113d1a4e34981dd13f9271650b8b9306762dea4ddc9a109c926c60c0874490a7211c1b988528a4702a41adc1030632148c1ad49ad83aa06f44e949ab96ce2d8c1968b5c8c97192c5c783311709269e4d38abb037a2bd24d4cc7918a5269e0ea81c914f1268e0f081c703a629f24d0c4bb0719267e2d083f893330e841e7418b8582062a33dc2830cf5265e5fa83f48c1f29242958a4a85ab0b54291860f19a1190e11f825886b7190c1ad499587b20ac4466499387be15c24c8c277116126063258b8892ff2abc0e98a1092ef25dc0f081d5137925f60b6827092ef2aec0e98a268c4f16a463086268a2b0cec19a8aa888871454221496b81da05ea4b1ca2f171a0cbc5cc4493892617aa4afc43904b517ee2c485810bf5255619280b70435019649a8065098e193a4a9c1df038a29f24a2c061037124f60ee81c5135524d603281b6924f26ac0e489c08d0b26f43428aaa8d13287c518832d142918ee54d863b13651a0e3418688924732cc3d2468b8c1a3342342c32f156918ee1978a9c8c1718ec1fc4261805e26da0afc6850d16182c312826102be0ba2490c2e907330e6430f4915830e22da487c181116d0ec618c83b0918f061c463490382ea035a471c33506762e0a466cc4317ca189a463c5a90cbe189a45fc19105ed22de1fe83f89163147429748a780b6306244fc0af043522660b1816f01ad08ee071823a912f10242028263113e006c124428789ea0a1a441c03717810bd627f82f48b9f08bc2e74425884a3422440c42b116d17fe25785fe90f70604667469d99d61a7243bc035179521ce01c831090e30aec64a484f86ea316a2dfc4350b7d1f860bf8c9c8f6f060464c47a585f23042300c1970c01189e2d486268f4302c467342f38b5a0bca383c16302de036a365c7070f421bcc15586ca8f430ab415886b68e0f1ba438382af0d711a4e4fe81d103be2702337c439187119a6225844d0b29199e040807d0cd9198609683ca8cab104c205846a8c9f114c192464980be05ea1bbc6490ee20ddc427464987020dcc3b546158c2a0e041bf87728c2b1dc41c1885c83c707740f18cc68c27193c3098649066a1852309c64f0c2628341988a108c9f1954324864f0c2919563098a088c9f192419e8b7c8c2b18545c3464986721922325c64b065a0cac5cf464b97360cdc5cb464986760cbc5ca4615867a0ccc5c046138c26289c1968a188c270cdc1958a1a8bfb10840e081bd110517de1f680b102f5179625f841e85a316a416845d581160ef41a945d3831a1a4466b85c787d632d22e2c35910a1147e4b782fb122908ee278823a872f19241cb440387da100a17fc2ff075a147a17fc3a505fe17140ef89228b8b0bfc1d2893f0b8a078408d88908b8b0e9449142ff88ba1404072845d0a0200f4223832d084e0bfc187457b832619846008600888f111c1f6857a888f111c0ed85c48b87342c48745b387da0e32223c39511ca075448e4445888a111c2e1811b0b8a076c2d945c3888e11142e181d90b6517161f6888b065222022e1c3ed127a0ca448145b387da16ca2dfc03f061d140645c8501012516f60bc816b01b915ae2b583e088370d6420d45b9884e0c3c19d832d066e257c1ca888e8b67111c222857b919a0ca44724559830e16a45ed82ec8a670dec0528c888a3f23840ea891a8a03075445f44f387d60fb45fe448d8d0e199a20dc05108920c72201c0d107190ff661a852e876b141c07bc13b0805024e46380f712aa0ff44bb8093007a03941da43fd812603dc4aa83eb060e170c49a88c7007a24821dac2ff0d1103de1d18977075a260407b896b0126123c2c5858307d60ea44be856d076a152c42d439587da04f2049c093072a0eb44aa4395812603dc4b583a5075625dc463897d01ca00f41da839506220ff4493439581260e944bb88c7007a039417f4093812625f41d088c712ee0394049897d0752255401e841b1301024e04988b112fe0e544aa83e5887e31621cac3d1061225544c083eb118e0ebc01e8bc9060e170c31987e11269024e4bf809312fa231c1f283eb027605041f0856b1289024e07b896b00f212344638143012617142ea8394891b))) (q (q (ReplayFast.packedGroup 6 0x2f5e022809e979b16bc2714bcb8bc602ec194455587b206042aa4bc1896e13a25d1c18118cd0c862278320826b04d45d14b0980822c225dfc19105dd2e9e09b854505452e36182843d17192e8e098802a88d711ac20f46a199a603622a1c1370d4115062a08543083d2e8625d863c973702c41b6490f81160d4a1bbc377121d2e662408483078d2e36241841e9613020c0154b078b5a0bc24ecc5a507ed189e0c38626921f243c420837b1075148624f852091cf023447349d7871202bc19484ea93832e8c0dd49b9960e2c2419a89d88a2b26e428a89d6937327044db832d13712dee207840708e12d962198cec8167125c059835096b710fc5db40b3816619b227cc451037113de27c84f70b292d0e25384e48cbf169c0c3837f0cbd24562508914948b060c63680c8931b08dc52247ef894e31421fcc5a5030a0e141fc446b80460d4a0e6c98d0fde07640e68a6e845b19a4235422b845608b2481c0530442131c4814ae7837a074457342238336088a590c10902392be602f836695ef11842974a158822285202dc07300aa016c1b6498d96422634542405f864e017c31e439987320bb2575c3df0ae92b062c4857d09c52aee68782068417023c1054aa9859615d253fc5a305ff061c32f40ff8b1215f427340f985fe024a002c0ff000a03e2539c44f08dd29660a1814714b11e3e3c78b7a93572ecc2e9433193560cc45b0832b16c9220601a88808deb10d437a4a23891e2d6a2ccc5a10b31277625a8c82926b14944ee45e388b624d20ccc1990bc5091e12382cb0a26096a40ecb21162a0cb458b47f78fee207441547f784ea09ec3fb481d84f21f923f7cadb037e2a5222ac7ef04f209ec3f1406588aa01923f7c7ef04ea20724d3c4d5144526360e18aca8be7034427242478236091a0f3c1e70be6187a404c82910120aac3d7485d934e2632428c85d174e0dcc4284a4981da04e2327c05b0c9d28e654785bf167121765d3885c8fbb08943ee4a2f887e334a508c0590da527d604583c3027126365478b4d03862b52123c247131a29f426b80d893ab0b2c616498d848e06342c9898c938702bc06b49a38556201a0e7c9a3039e076c0e08af68f2311540da44c98f2213224c6c0d911320594525470f8e1e2be456081c1145d1c3e38789c303862752387c1db0e1d26264c4832d1319272e19d832f1735264e4c98842938f01ec68149ad991618224d1c9d1137e070c51549279472293c0a18a9280a301445eb41cf957e073c53d4811976630ea3c8c9a3135a249a39ec0e5086230c2388c03301cd1c3e53f81cf1581075e0eb89c68e07039461845bf8c12322c2df45e984b6098c12c406d806201b42f48bd08def10cc5ac46f5885a109c56046d5885210bc21a8b8c8da711540db46cf974210cc21a8b4089931b3c4fa84c9135d1b3e3678be714dd1b3e0ed81c115b5159e4fa81d9135d13260ed81c3138d114e277850686c70d8c50289b50386272a1b1c363154e073c53943638382076c575433d86c62ce419e89ea86c70d8c19e832b13d90d8e5a189f0867b0ccc19c8b34848f1e442538a230596091a15ec27f021230ea123c2c30b12160415e8371019a034c1c584c706c612a404c809518b2091c19e84530ae2142c1d886d509921c4411986f48993066c23389a31421114e16184c7067a130c2b3825904b6067c39e827f176606d4554433d867a1c0c11486ce867b08cc11286d2848f130c26385890b022e7c5b182c30ace0f4412c825b033e09cc13f8113036a2aa4123870f05a21bda15ec47f0586023c2c985890b2216040b18513102215c41e884a904020af462c833d08a6184c5cc84c9184228b455d8ab51082200c2d48a4900192e660578c4e867b02c46274337866e27c45a6833b16710cde5cc8337067a27aa5ccc9f506722cf2229c45300ca2e62503ca0702c603742fb8a14977726bc5dac8bb13d52ec60ea89b69423270445d8a10973f2e7c4fa89ed065a27aa5cfcccb066a0cec59a4b99913e13225cbc27b102517ee2c485810ade17ec28584b694930aac5244b95897e2fb45554abb957632b257ac46708ca218a55dcabb039e076c53c4abb9576070457a473d833e1cf25c9c03d17612e4601d899a96b710b45594b43865e2d0a5a3cb15162e0cbc4f3480f96b6203c59e832b168d2d6e59c8b43065a2d3255ac829104e0dfc4094a4982420baa198c9ab066e0cc45ad4a458b4e0bb24c9c3791075097e28e825e89a3169c2684811859a16242c08992901f0cc419b8b348cbf197c5f147bf865e29123dec1870b5231ba3c7c7bd055a0ac43c747bd901e0aac3de42bb83e604ac15d82a48f6f023c1024791859616242c085130add091e165802b1492142c12382588c2f1edc30b828c8ecb04c455a460b8c160ab415887908c171efc155881087bb0b3c1ee44878e861d92042c5930b22121c0fd860b010a05ea3abc4a714f91d160ce82048e871d0c3a282af0ead16662d185989713010404f4743855a0ac43a14b8388fe12aa4cfc185133d2e060c383f8949311fc48ac4a9083d154e33f85528e7b1cf401548b78b12292425388b7096d0ff62d083fc921f0ddc3b349058a3a09dc49048b7859617ea3a7c1850e9d1da628d874e8ebb168c48a474f8b420e0445b422f8b420dcc4874213842615ea115c22f045508b63ae8769045a) (ReplayFast.packedGroup 6 0xff40378cd707c632ba1fec00501b2313c05683e285d308cc23182e887eb114461142e9830e0de425682e8872f02c467a435b89ae137c27b4331909a1e8c1eb88488627014c230869e860f10d42138a94860b2d245a78a5d0d1a2a3a028c44900a1050e51f8b7702862992181c18102fe05f43b042a7833e06742a282a686030f642ab42ff8ee61f3a174c5a706250b0616089ff066a2dba160c32f065a2812054c4b5015109e62d482fe83af2b2c0eb41dd88920394028410386762c2a063c59b07e9029628e82770a5901a612384e68053312c5ff8c42802f129c2714005800a00a400b80050e761c540ee840b082616a45c0865d021a09e435880690b56129c238806b18a2194c36b4069802e09e43588103000a1cec38a81dd0b522e0432e8677021a061c39985490e7e195425780a509a2134c646845f0192031c2dd8069066a271213cc017000a1cec2d4871503ba2e0420584130cba19dc17484710e7e08be2d584a7048e138a081c40b002e104c002873b0e2a07742d48b810cba19dc23882e9044a1cfc36b85ab0fdd005e00b871a804b119c13c874e802f1c840818709002e0e0435440178e12040c0028549004a005c11783df0756027c3ab82c085e712ec27142c186020c0c18386550726184c325811b0662183c2958b8717b62e72117c00506020c1c28983ae82070c0c182810306e208ba081c1030e4100a61798028820700142d082f3048e00a40c38b810cb6194416085a1031a146c38c87090632040c36e863f00d230d2160c303060a32b2117caab143d0776181830506e20e041b986b115561cba00fc23f04a500160028717000a1d0439a872108ce007c366865f03b9077e25a835a83bb060428d8303060a08bc3a783fd0e621acc1b88aaa803f1cd428d8189003e04ec16486bf1865007e233801f002e1acc039874f0c7e09e437340058e42077464180050e661cdc1e987150b360b040148c430cb6195c32e86630c72190433b862505d21cfc0ef88cd0ab20ab411882250de21ac461f86d683bf062400f8017060609cc13a86e5164201a403987a10e5e0dcc18c8c4d13ba077c36b8475015e0ab443842e988ca0dfc11984af09a50b0617086fe800b102c20982e908ce11c432f813b06020c0c1608029000a09fc1cb811b06e2184a1cbc1870eba0ff428e86de800b061c1808303060e0cc45b48a6306e20394002875d07fa174428b839685d3062432f82e9030e00a41418c988cbf09ec37f42e98e16320c0c4859b0a361c341e983f50cb6198c34386250a5e118c38982c9194e00a45f182e90d4a0ab404d8cc30dd5077639081dd0d761b2436286ff08ce061c13d865f07fa1b1c1b88373182a1b020eecc9f0e420f6465a87150e6607743978c8b0dae1bfc65cc225185507761ec859b03020fd432d86390dfe265461581df03ba313265accb50e4131361b98c4c996b1bfc658c27b1329327e15886fe99070f6c6414c8d8d621cbc0518c9e856f0adc64649c586020c0c18289c490e321c437845538aa61962656c0b106dd1ca614182528d7f1afc1ef872893cb07040de89e490e710d44394ca182e616520c9c193006e01e465045e18b3617824cbc59b132d12be25784ad0e5e327e64586d6909f161c2b741cd909e073264ec5130ae930561818305191100a6014801f004a005c5f242c185820a0c60a46ff8ec61bfa623c5af188d19ee2d7867a86c71c3c0e7855106c5326616082ee992b0abc6724c8b898e0c0c18280bb06dd322625d8366990704b465c44d1846e13422bbc0bb0aed31ce0c4815897b710c45ed4c6f824e0562636cbad196d31a60c48c6897972f2c3364281905a08c43bb418f831e16bc14082f698cf1dc4118882692a7254c09e8053196d3186128820e898310f426049538bc622f44a947518ea21f2c113875e98bb139c2748c5b889e30f2629c46104dd0e261c484e488c3115c43f433f8b4a118419f4c4b855a339261ac467067d26ae03889aa981b063406d4ae787b20604606429589160a540fd49538236213e427895315cd193e25d864e88ff11fc2408594928f10144a344c18982107c242866c956311fc2428c6a8ee708cc11887728f9f1f3c3af4aaf8592096237ac1670b0219b2211c6d50dea2ac42118aae8ec70a0c61647538eca0f82347c68f0ec61d4a3e7c23510511d4611882250ea11d8e11382250ec51d4e3a982310f9d30b615f8cde98270b0460a4c11816202ac1a84ae7909e29c40e48aa2909f07545734081841e02041034645894e081a1fcc0b109760e2431e40a5814a213c32283f8928b04244a248ed86a623b4601c8e718360d3a57bc51b15ed053609082af02993006208840908e12ff627e824897eb1024255413182620e741e4465f8466197a5f3c2cb170521e62108879038e234a091c59d02460f5c17548bf8b5e22fa5f1c23104f62f8a565c1bf0382279a0ebc1d715952f9637f86fb00552f66241835292a308944a847dd8fba1f2c11488288fbb08cc3ee446d882a10342364223833a088a52cc43b181d28f6654815492330abc3ff48df9232237a51ac27f0d3d148e25a852292a309d40d28aca91e7296451a81451479224e44988f2832b139c5d24051832a0142492c3ed0641224e44988bb12a1224e492889311fe2f62492c1d312492f6e4398c4b08a52f6604981d51249)) (q (ReplayFast.packedGroup 6 0x14040ed8346874f02fc1c6434782e6224c470842706761c0c47783a7068e23f432b88d8861b05cc44983a907da249418688e111d623942d9838b00960cbc05f84dd082a23e2186c17311260ea43118925061a0cbc0e9891c861b10d4229830d017e16cc462817311261c0c4b883a7068e25d432b893288a72494004804b1862230a186c4350619030e06184f3111a23a40e9891e81870dc42c8858307da114c06184e91749030e0b988930752030c44388e10c47074c48d45bd82a615aa061c92506e205cc44983a9018621f44458435007e188c48040c388a616f406188d5067216fa2dec92507da16f467f88e48b7b074c49285bd06b224722dec3ed0ed5114e1b885bc81ef03dc229466392860d1c495465f83b6024a32bc431189119560b9889307520e844ad8941118222a44ab8881129d194e4ea83e08c970d1c48644ed82e613b4449464982e60ea4449456b82e6224c1f5856a8c8b226c4ad832f12cd19060b983ab112518e61a389288c6306a44b046238c462534197888e8c4b00f407e8c0b0615188e1958333110d126623d84988bf713bc27885fb11dd187623c847b11d20bec468460f87d624c40d489688bfb0fac49b81a912f117ee1a388d88bbf036c5d241f183e21e9a2eec1c90386235222fc93112660d64497417382e60b2c164845e82e70f440b581730bba056422f45dd8b16160c5b144b78eee0f4c3b744b3904a0f4c41644b1803201ca22fc3eb07af1074430885707ae1eb220ec41d0f660f4c3d5441d87aa0f6442d422789de13c44a783471259085613f826e83e32adc3c94199855a2332013c5ab094e12dc273401d8492092c074401584461a9c113801d0006067c0cd8015057e0ad416486f30d461ba435b87e10c362fe420e86d912a2069422f8ac914de085456e8a55086612cc2588198802b000c16486bd002a1a9c00182bf0592177411182270552177c519848f004e14d40f88c8e8bbf000c164881a8bbb060c0be86b8804f000c1658724802b000c15f80148047060c482401d8596000a00ac027003a008c00a8be480c7018c32445d38a42055a2e8c90706a612242b945cd89ba0e2a091c0b9005503ee1ed81228003000400480fa8b9714f42b7415f8f76057c3c245bb8ef61e043cb85230f31167e3f68905109509de3fc890510d1072e43589050ff5057e2d181cb04ee14740af4505886218c4282459d859e056a002c0051355130600284c08aaf001448a4549800a32ea2a2c005161115060028540826b001409a453b800a28f2296c005178114860028ca889eb001464244d1800a1482263c0051021131600285fa896f001445b43b1800a0ec2257c0050ba512b60028cd688eb001466c42f5800a0bd2237c00519b5042e002810a87c700141f1446d800a12da235c00509891196002853a88c300145d9402b800a00aa20fc005083d117e1288002889300ec2788b64883b067c0cd841984fe30da20ac42d0619066607184f10331104e2c484e887cf05c4650438f881a1054238437b8302265a174c27b05d1009628e802486f306f456543018b3e2bda175c5fd10f10b560c1898c854f0014108822318890a1e4288840841b2e545cd420b87ce0b520e5c5a3132104860eb8a6f150a072c4d740038006104c080c46d0336031e0e680c582361322001c003018a031c39282ad0dd9031606280c786f21bea062c725018e0a1c111819b0b3a0484311861d0b9a19fc0808745011e1af404d820b0d5a028c0c180c5159a0704543420b87a20f4c38e8123825a31ca090c19f03360b9c23a827306f504062ce8003033a04044788556820314d437640c780060de4111813b0d961c9406381210dd21bbc1ec8cb8818f0de4001813b0d961c9408086230d2a082c38080c70245082e11182250fc1048e0ce86e90e0214d42cd887b04160c02080c5dd06f2000c09d86cb0e4a067408087010f6e21ea080c5dd033e067414387e10c3a19fc09186ef07b221ec047820d091e3324080412382460a1e11282228247048c0f8c3d90e3d048e3f0861d0cfe1674090819d1896082c17540038e4a067c0ce829f02560e3c1bc82230336048c22481a5050e1ae41128745000629bc5628ac908fa01ec0f88a54800700141118225054e069420e840d0832066c20a845f08d60a140cf819b033a2bc453b8ac715be15442a6842f08f62bbc5798003074e2bb222fc90715a50a1e1bc812305621bea001c4f500060a1a224c6db05621ad2091c3790446048c0d284488247067c0ce829f02560a84298838f054e088c36d86e10d6a08940bf83d70246082c647444986f2067c0ce829f0256088c22486b9044a167413a82e70c3e183466886c2889306740cf82a10a620de4111844908be1bec112817f191d117e15383d70e3911260ce88f0871f067c0cd819d05420a7c2c3897c8417123c10543858b9603221bec1c113d10dee13a8c370dc5088e368819b033a227c1114379833e1ca2111c3790da2088c1c7819b033a1d321bcc6d1033606743a686d10446274c1be838506f21abc1bd872c870b103420a819b08de21721bec6d113a6066c39c837908da21721bcc6d104460df41bc86ac86fb1b44111838506fa1caa1bcc3790d55088e05d84c70445031e2ef80c68827067432240c783020f6433180c6854f04dc153440b8b4629121fec005031a) (ReplayFast.packedGroup 6 0xb041a38b6a874f022c47b439584ba08ea1c3c0030b5613142714375887209621adc16f06ab059c0ac415182a2053c01a434f8122014412c434796e60cec500434383aa074c502434196e2280c1978b6c864b1584048410f822a043c049431d8222045c01a430f8a4200d2186c54b0aa22cca185c2db048a024c01541cb839620ca13bc277105d04d609a83ca861305a40bb80da85fb15fc2c784e685f7103c0fd42f78b761e4a149c2090526083a171ca9d15c606f458b428999ba3412121ca9f163606f457241c5838a074453c423d8d3e1134238422d86ea1ed2113c471089a28d20f3c1e705d9078e2388b7b00ee0b6c0fd41dd8f8e289c099c2b518f504be099812f0055070e25d85e4835306a42728c5711fe03620d4c3e5087e1a820c9c167190d05ee16e8109006905e60c680af006905ce21b8a7280c3018402e803482d705bc5fd8bab097e0db2032c0651796178a0b0c535055e1552031c351069e12241e540018002018a0a9c00106b504f6000847e81f3000463440f78002233a073c00117f9030e000822c8127000450c4091800213da03cc0011381015e000805680ef00043344051800213f2027c00118410136000869c807300042ca4035800205ea004c27303c61a4c2b340078002018c1924001800e000445c4007917600d2000c641006a00f40288001061618cc2f884f30682001c03b88b517aa23f2000c00707da030c00088a700a200e4320896f12ce0d6441d4007800e013401a843100a200f418786330be218a400480790c122362004c6350b6a0fb40618001114e014401c83eb033e08e40d485fd12c204fc21b860f0122106c0048909090a0fd42288243083d013601a843100a200f418786290c6a0fb40618001114e0fac0268007009e01e404884f30479024601c837107d6183c4e3845f06b218c203cc03500a2195a027c03500a2195c00380350862014401e830f0c5a19c4000800905f6183c23c804f0922132c239404f800e013401a805102e6224c2a6866309da04ec0a982890c49001e01a8431000d0136028804d091e00e41b885910b06139c421404d811e00e41b8817902d60fb426585de8013192c4884001806a00f401c8371012616e4316867100020bec0b08009038600d4213803911a2013447c4009800205841a0803906e200d401e80930b7218b4338842701f200244c1851f009b13345e74009801200e41b88035007a024c2dc862f0ce614ac21284ef0099002601a80510186002408d86570c7224fa026c00102c200e41b88035007a024c2dc862b0b6e109c222805108d2141426684f10bf9002601a8093084e001e0288702800301e400080930bba21b401c8371006a00f404985b90c56191c31786730c5218d42da8427088a014422380f906b223f418e85fb000e0024027804d1726141c1a1862508c617841c3400180720dc401a803d012616e431985d90c5216d422280510386111c1ac8001063901e6474809303aa247a03bc3eb07da260c09f896e80a300d401e803901860fac1f6832b027a19044b38bc911f618cc49785d90352345c4b04039807200d40c9809307da030c09e832d0a0205cc44983ab0742259c4b080e50cf900e601c88c502e6224c1d089710c8225d434688ea8073030c1f6803505f216440bc83eb01ee1904073809100f201444b688b31192260c17d80390862244c3368355069a01dc060897908ee242c27781dc80a300d445d861d006a03dc32083ed01ce024403c80510f4a18b4338842d11ba1252028c035085a0be4061859102f20fac1f688b5113a0a24456803d05f622943368355069e11ec06088af00ea228c277805080f303dc1138079006a22ec4504079806a248c03c422781ee00d445988c9130601e46598bc881230fb42e64079806a01e401c83ed074e02420c9c17311260eac1d08035032616fc45c4193806a064c2df803481cf00d41f680c3114e03dc4558039071a0e2c05f84cb09ba25943d280e70c6625742e482fb0b85030602c8c76806b192432081731126162c1f583ed018203dc1c580350caa0b243294035818203dc45488c1006a05cc44983a1129e089c34085d710ee2f1c4a0813b0ad5089e06080c307da0e2c26e80930c82256c1138425023624ea0cacbdd17a503060ca894b129a0b8c45480c3072a25241ac817902d60fb406d891b01821daa171c2fd129a030c0b988930b0605ac1f6891b023624ec17b8a0d05c616f44a042fd8b22160c273894d12ae0bf4267891a85fb25341f680c3072a25240ca85c5129506562798161129a16440bc858302d60fb406d819481ef100c061c0c301ee192447040f7818621f407b8093124a239419788b902e6224c1d583a1032723f439e88ee81ef22e41848346818703dc06185bf061205cc449833b065e024c1d583a1124a19144b0868d1185030e06186491181030e07b80c302e6224c186864911520eac1d0895b129e10cc072865f07da0fac09f894b05fa24944a4804b03250c360b9889307d60eac1d483a11152255c4ad8ab3129e2f5411380e50bda220c33983b481ef05cc44980f70752221a07bc0c310de26b443940c382e6224c1f583a9018621f44438435007e21d41d583a111362244072830d0bde17b42eb867301ee03f2186c0c302e6224c1d488870c1221f2061c0c3061a05cc44983a90126)))) (q (q (q (ReplayFast.packedGroup 6 0x108c1a385150206109401d8bd10bd619c45e7414d8f1e0b044204149826608046328203180a000c24f8099012a026c014814d18ae18dc26e811b08c2058c1f6818d07fa313c2fb801b182230640a4878f048a0a7a0a4c33302910536099820118ca080c60284a5013600a40a68c5901a2210441381610f5a0ac443041618582057665584c8829b04cc1008c65031a046c0b183ed0a4505263ea8819044a150a099c13302363204055889902d206344e1846911ae2dec26441338236036426e85c281e303c412c411f877e0f82070c2ab1009012663281ff18a100a601485ab094e038404d809501320124001822f0572047c6208403187213e421c801b0b9604e208fcb7b094e0ae455d40e18052129c1078049859600a6024838f01c2047c04a809908c200a4036c4e109ba315c04a808f040e03d422f806d187e310461c8439009501b65bd8d0f053a0a5c1ba81e2805301241c7811f023606341cb8b7b17de315c04d80e1180a09cc627816307da0ff42da80af08d200a41e88131083900a65f780a90b76111c1d580ff1a1e123c0148bf104260de4036402990a628342cd8029132a061c3c687790f0e077c3c5411f8236038402480d909ba083a070c049031a046c1cb80e1011e026c62b81fd18ca04cc1b880cd055209cc33d80f501ee047c17b4133809203840fe8c650c6e0e3c101811b031a0e5c5bd8bef01360ff407f87530eca107405440e1823606340248b7b01b232044e184dd015604ca05fc08903f502a626689f315b207045494049823601240cd84c880db16dc0f880a9055e1ff2024c11b0b92025404c8461031a0e5c13985cd00da30fc620804919c63164025c89704b101260368c3f0b92319410084bd09c6165c08d80af189e0dc404a809908c2063404d8273072e173416f84971582012c201811f1882068c481804880970f4420e839b078e171c12483a504b1012626581951582301404d808f017e0fcc32d86590c1a176c0ae81f10302052402583e3009217141d58259047203843fe814d103d03863058cb104be1fc2025c195084603843a98c310b8a2dfc0258a0e82bb231c5d1879280db09cc08d818d072e172404a809908c2173403681a907ca338c62c80cd076a081c12c840701ee0a5c0fd406d84e6046c0c683970b92025404c84610b9a301404d808f017e03d42eb852302c613240d181b3036a1e44024801b08b2103c1a88411011e047c1b882f701ea132c0ae8207084606540fd8137088e10741cf806d155a294c3818abc82bb0dc424784df07ce058420e815d16ce0dea0b0c53102c20a6c22382590a0616f41fb80a9102e1f243f188150b3612d4105416181ce302412c83bf0a0616f42db81f1103e05843fe45d7865213222e6c09b011e0aa40fe82030cca31941da837108be047c66282f68b93046c2e1c18d02d2170a2e2c423032a01b454989bf03c22afa036c06d145607544f945c393862264291c46909910dee3f287cb1046204c291882085ef231c054837b05ed16f65cf851503aa074c51543f7830e0b441fb82250fb116ee4cc83e08b73074c55f455381ce07fc12c43f78b36154c1fb45b785c2189c16881f1044a1f121cdc3d1073610722dacc19114e31f22d9c0d5019e00d2282c27f03650ae615c853f0a2614122cac945031a01840bc81b686fb074454289b3038e29c21bcc685037a074c4e741d7950e0df45664195884614545cf8425068e07540e9803b144206545e841d183ae0de40e981d1139116460cd8587082a01322c2c917037a236a23ec8ff0b0a0cac121ca9b037a2b820e2c243038a11f22c5c061036d133626689d1037a26fa109cb2b160a2dd45748aa516f2084c53242e7825a0b9a2c2c8ff114e160e58a832b162d15ae0ea85bf16c1159e29f850488ff16242b942e782e20f9c095847e85b7168c173412f85b604ba2aac5e318a5124e2498bd08aa3068c0da804f8842013a2a1cafd16562b34593807b165104be097831c8153207c41887e9106a02a43e8452d847e2782004c00913f9149e29387d28a5712f450845298fa625443f5447d951e2b540df8b1a88371a6c4f5435981120c7203dc47d00f60d64302841a8a4f06943f54525972e2112220c441176d0a2e0da828b0365148642088470f3e0f644208c631025147e5438b2f03b627a2283c44d0a5114162d5856e8a0326bc19c8a888663107419840698b5601a2251c5ab094614b227ec03d149d13de21786f689e7204c13c884089db105413644cf882a31fa266c1d3038e29ea21acc3919a910c6218843514462b0a25fc08306dd125612580f2892319d434c4489848211ba078c0f1075d11fe09e854688ef16ac271416982d205dc06b44138afa104a234c061036501e6027807888bf034c0668034843b0b7c10e866d00ba1112213c42713120cec3df445380020c8a223c3e10742150a111c21104460b7c01c8221082a11640dc4445809e06e2219c039009e10540dc44279482290c19a8986884b109453489a5065e29aa212c42506760cb44ce442593360cd453344158a4e149420f434195362a8c1968a9c86670d041998a01065627fa199c33306722daa201c2df08c205e21f6c16902ee03721f5c0dd02ee281a0aac18902a90ed62c2859309c50d1e4b188e314260cb450e410393720d1c08189da868f0cb419789de8583) (ReplayFast.packedGroup 6 0x27cc1978b44842b16ac10a84e680cf118403343f3882a1a7a1f4c68307f50efe2308c1e876b00143a8439f9376138a1cec36100690d6614c835887372ccc598854b16590e5e03e84be871f27c454781db16990e26043835286970d2c015437d810e00d21bdc39d0cc10de6284850f083d0dd6217888517a10a4625e829086e7206413d884a864330e411e405f80be0c821acc48b0a8d0606002838c8297052c0c041d186da02e463b412182420df40e8893c869f01dc20f4343882a09ba1a0c84710260ac43cf433f971622ec55f4333901a20b415587b2866321042ac8812865714e42b8401d97b2007467b4319856a190a185c807055a218209ec96b0b6204f200ec40900390a9624185d483f707ec15288bb09f9057e2af807681d703ac0af4309912a0a5c102429d95ea0a72116c85104590bf61b483670a6e059c0ba8084854b1b3c15242f796ee291c0a08a6c845331b429b4225844a08cc11442f5852e25ec12442e387860eba13bc1f704ed0b5e15f820e854b07ec45d8311153234545414225844a1e72116c9931081003600687a3045a1ee2151c2b10ff90a861d8836c853f0afc102429d908a118c4214293956231ac12384aa8523330417a4225844a1dfa114c2290ef50a3e202840f1111082e0ec892680f7082c2df8b35166e2b3c59c807b15fd097e0d6825e843f33ac02c8ce9015e087a13bc1ad083d09d620b8bf484e32cf445d8a9484d73074231880884bf085c12ac22f0981090e001853a847f15fc2c840a58b46029211cc4ff0a910696117846a832b06940ca4181830229d20bcc2df02f108be4e98014809f068c027422386fe0cfa085c26b0215085600184c4842708c413c420b95162a345378a8f00f62a020fdcb41161a2a242248a5a83f3160c58d41df808206fe04f80d5802212c2060c231102501a628f8343136a078455340058182000c002806901aa127c252841513c10306060820301ab001403481bf000a01a413f810901aa072e21c825683532d2c51281d31571058641683d90f2903060608161000a127c0b28069094a09fc0d440c1800a030403481bf99c227820d4c4ed033609a20b0c161094a127c00280690352066c08d8c368353046c2674161800a03040348ce1023631fa060c069000a0b74060889902ca035420285950831035621a84708183001406084dd019e03545bd817b02c2082414980be82c301a46208c3908721f0a060c16113c601a400281a90182335461e41a982c2129461c8c4082c300144f1806905fa09c416e84510e0e1652036c20902ba07ea034c161000a042403482dd039601b4002816101a206fc13f800880db01a40df8ce102c2001408482dd041201b40d4840f1132165410a41bf82c201a40028b7b02120b740df81cb82ba117c1488297040d06fe0c6810905ba01b4068863e80db063410481a91902270c03641a9833e033c2d984af011211d45244161833e0ff4120800482bb0824147820e8167125c1044069800a063408484a5033e127c20a84a705ba24d413f8241047e11b41fe84df0072151c34884ad187501260d684ea805309ac27a4005800a129c01480690596000c02480950132034426340498eae001602480b31882001427c801b08a231940fe8c3f00523004238824908720952059c029117e1fdc0028637009200a445f837d01a223fc0ae88bd0165057e0768034809300a4024816102be083a099c205026622520b0c161005222fc3fb41a5884206fc1ff4161800a23fc014815f000a0fd46208161019e2dec104819506b2235a0cac5850841058601488bf04120fd4620815d02c20fe415a8d0482c3229c059c1c501660cac171415f82be001426e83f5188200a445f816107f20714506815d04ea1fd41b987f282c3137424f816082bf001426e84db09aa0fd46208029117e317463a815e82c33044606415f87ea0714171847d02b902ce1218b14800b00140af80b30be6034410182010826000c15082a501da0ff20afc0290092001401482b5000608140fc84ad029b091412941338532094a002c005016700a40044005800a00a42f9820118ca0532036c0ab03f5001601480050093059461d4005805222fc3fb804909ca033c5198ac1076a0e24382813319d22eb42958c2318ca07dc0fa80b3080a334c01484ad000a1d4c0af833100d9057e1a0881d117607545b0415d8a52204a0a4c3d9108d01260148009094a127c037814909ae137c067815d05be274c63281f504460124002834f0a8d0576014814d99d207320a4c18d02220c24383817908d204ce01481cc80db2c7c2b58aa0805300a4253814902260b2c034806d026505261178029998a053408d8149026600a40018113031a315c04c8095011e081c07a8b7b00da03fc0b18c4f02f202b40fd830b054500a60a6811b031a0e5c22e8133013600a413982a903fa0ad4632815d106e1f3441c87e7105e20042cc88b105ae12d429a851d07d212320aec45d0c6e05740bf827703960c842cf831902be08943e089050fbd057e4f68ad103822a2a0aec7850efa06940af414d82c204cc0a485f3029a338c62c81a904b230fc44b8c40829b058460280290266026c0a483890be61394265815d187e275c0a6415d840e125c420815d0329058609981490be600a426581fd18ca06a4420815d02c106a614584c882c3)) (q (ReplayFast.packedGroup 6 0x3d40c6800500f22fcc0b18469015711cc264407985960ad41288283031a0184006808f01ea07f400280cd01ee16c4239838b1836132408f812301de0eba006c07902ea035c0068003015630ec25680af029a225203cc18d01b601e4640800d0006001406785130716251c43f80d2819f035c006825a80f3083c006c08501ae003403c80cf015e05d4038818d01b203c4079c26904da11644d440f1833e122206cc00508e607fc10f81cc80f3021406c80d7032a0c72006c0d7180e021406c818d001a044416e85f70b66035c1898179000a018423987dd101e01e2006c0d7180e021406c811102f201bc0d9800500c206340798177019e00343ee80f081e7021406c800501ae063418e859301b60e2c079895306de341c10440f188e6203c07840f38fee245a06cc89901ae001423980d9051e07fc383838b183631e40e640d9800a22640b6847302e205bc0308a33095e29f41eb83e1053a0cfa06bc11b010b0634036c00501ae0362030c06d01360182036c10500c20344065800500de03cc1d6818d0752334c202840d10fe041c1f1820d045a095c14980eb05960f5c4b94061820a03cc1d6818d19a628bc203825700c2036c05580af00d901860828a2f0412033c669840d080a01c4037818d000a0444097810710fe0e2c47380610109041e088858d095d04160b2818d01e60474083810507c6103462c4165831a03cc0b2811c83ab03e41258159024e09fc124413783aa0b12079c3a30236044c0c6813701b203745f98163008a0f9462c8407081a11bc24a80f3048a2aea09bc00508e609fc08d8113075a063417e8c59019a0e2c202840705d613240918035036a2fb409b8c1b03fa012a17ec18d000a035e50d80d685ef00d4075808885eb1d7c2ac8770823f154408f8468837b106c34d89b7037a2732074c0e912fd0bc61838a8908522cf2031c06307910bbe5a68a8f03b22c6a174ccbd10cd0a9e25382a6858b16e451542c187b21dda153c2c50ad20552150c5610ab6128421e84cf07e613ec20141b18362042a149c11b04b50a1e25b8770810f021c150408981120bd2081c05d020509d61ed837a84ab020c2e8424789461392112c2f10dea0bba0a0c14105ed06ae1fe837d17b100a666081ab0b1e00a210ec1851361078624387430eb60aac3a541698752001a0aac15503fe001c21f827f059622245f3848107460e4c20a85b1060a08743474155800e28bc23984c904b2001c1f2827f000e10fc102828b176e07cc007801319fa06e2091cbad0aee048a0a3c36b0bc60e420a1c0b5076218f20a0c1470285040e10b81b2810b02141b740ad83ea0782003c11b000d01e64208843108a204c174883a800f11cc003400d8bee114a003c007001a044c1238b9f00f20804131828680f30a9c19b400788e6001c00682470c2601e44a3818d07d501e60068247000e0364100861304c60b0c3ee400788e61d8c123800704063204056889902ca05e428284c8800f01e4123800d000e08044a38095019a0504264827f036a040c28a827504222ac460d825506a20cd4212857b03a60a4a0a0c2630fb9001e123818d00f200344e18141113206340b481650bee251c0034079848e063403c87dc82831094160889902aa109c0a0822480f312a403c8246854f06340b4889914950a8e52788bb14b50a4e50b8a21065a282a123c473048d0a1e2f184c884c7306c13140b7920602dc05d832284c70a8c194840512a9091e3b1800d07260bfc19b422b95322b740e089f88437071c0de89bc8433341417e4147828a051c51b40c38ab61584061416b86da05ac1aa406780ce00aa006c47300190786153821a83ab07840ea89be801b0a0c00641bb8546178a09eca6f0b7e2b3a078c527053a2b6a074c1e1176101e614982011385018660d88e70aed00ce019803d131d0036006820100c23204058841680c3018426481a3091e1d9c4208843102610543e985a90bfd018600683930992085c10c8419174a240c1b6401d95122cf40ed89ea801b08ac20e809b012a080c139806107da058c07483ff156a132403c801d050e28c4006401d84c6251c60d80b10bc606ec1b4801b003901e612c843d12d60a4c2d8813d0902063403c40e9883a01840b1822b0136080c2548513048e305c14980e9156a132413985e30bd22e6c0788287100600341e88a0881d328b451c40618456080c1c58c1b00c2251c264813d0369034e13a8947087a2e345c1836e80c308ac20e838b1836034c06682030006023c289824701ea096407583e30992023c07a85e30bd201841b782a5120e03a4078441d8726105420cc97714710ffe1a083fe84cb025c04e802a827b068c2108265027a17a220bc38b01b108ae11580d902ca22640b4811914950e461b4836701721b4a151cc1b0652069450a821a84570e4c1518c1b0456105451c438f87be16720dbc947036d0a8e1c88ba5050b25dc1c741f195262d4c0ed89f281c307c407082a3050a0abc0f841238bc606cc3c8805d06dd02d605a8122882b18545d4884288230db405a8bd886370c6c12c4403809e155a1cec5d507390ffe55285bf16d90386070881e81df03bc4fa43fd8906243a1fcc3410a410fde41389a30f590cd634489cb170a0cd45c743cf8a820f3a179cb43094e16ac00282f307190fd634f87f682bf057c62f432f9676) (ReplayFast.packedGroup 6 0xf1418e4049897a00141bb80d318aa2ebc61c814b0389005e08e8005035612f4117801706ee034c62a8be1175e2dec61e8c39009205d41a1814b8236024a00bc27f000a06ac60d81f301e202ec0248cb718ce04740c38371002e06ac25e84cb045e24d40b0817909a2138c21c825b12b20aa446386f90dfa06644164017835602ec0248cb7183612f408e8017045e09ec49a8161105a05e4268814b09c6099c0e54187897a31545d7832082c324d464984a705960e1c0698c1b196e257c0bc411d802e058413d811c82c316ac2bf882d0296047600b81870239052e37e86f9000a319c26581ab045e09cc3fb869f18fe24d429681ad048203c42688291029605843ca4187830e00140c58c668333052c3ca418b800a1d7c0c280c11046119c3b44187800a319c2d5857d035609ec118877719621d1c15d80f103320f441438275025a0a4404e8c7082c30274382411d802e1fdc0028c67023a0584118876c823b16ac2be8005023a05863af87e5004a030208ec1ab030e08c43bb875519621d1c15d80f1055a2df4482861f03921a2a078c19d0ffd01e60b08826802f005c03c8775046a08c4431867b1055005e0d5801710ce07343ba82350462218c41584bd192203c4159818b06e2123c42f880b023a1ec20e6c00510c608cc666882a802f07440e685ab002d07460d584bd039b218c119823510560b0c3ba41ab8ec60ed43ee419f819a0dba0cac4bb0a6e0742060c0c10ecd0606006841480bf12ec02f8c8881cb119c0c040db82360cda066c0db0725031606680c50329033606688ff05d5033607282df001a0332072c8df1176234a027c55d0ac6013a037c0e500dd06761188758832319cc34b40ed885a2f4a044c0ed011102c625280b0831b061c006821c82bf15940af405f889e017a0bcc19d04ed05c6274806109c505ae0028376810f0d4c043834c828332dc0694101816212aa074c06d094e0b2c289825b001a0552047c3ad000d01b615f8c4700da1d9c15f848f108603a44208415072606142d281410202023c10085cf044a1f4a080c3d10201051642383d3107d050642085a5030a276432c865d0cfe19dc65f87d30566304c58388030f3e3254423410182b605043cf40e9800e02c41f2806d057e081420a8393090a12ac080879f07520502036c2bf000a06445df8007016203a462c806c8157130c1b3844f08b6046c0e6409b873602ac04d40fd81c603be0a2803d01fa302c18840c3887a03bc06140b7816e14da0a6c16b02f20aac0a6827f0f0600343af8c1d10260094413414d829a05c20b2c38102c905360a68513066505e60bc83f68303168c13d8231073105e64018c1d001a1d643ff838104f6084a0bbc1450ab105c6154825a82d705ac006874682d71ec43ca816b06e208c413d8a7f0f5905ae0a68333055205ac253821482d71e540b5816d84f61ec20b5c795101208dc2d382d50c4219dc60e826b02d6134c1c1879e82d715e42d384cb04d609ec29781eb05a905962d0806b0709058e0068392829b05343c48794829b0ac448c413f882204fa097c4db086e01dc238411f98720482039c059008201ca08ec535055e2b9a080c101075a044e1678aea812b025423b410782d62fba082c57f109d03d607a847282030f941c740f5800a03d41c684a7059e085207ac3df0976129c2d583dd059e000c2ba85730b3a10e42328255089e0d6c1b740f3887630e2068c04101a2015a01bc03700622612078c5af18a103be2d584390ab6127426a8325069d03ae54189e51591024e0498bf081d328bc00340dd8b0211fa06dc0051341036600c801100e7003403940d786ce0db40ba81aa81a706041c5406180c2033e26e847280c30184062c42103460312066c2d90ea1018603084dd0725006e009801b00e5032e2538006817b0cac12c405580aa02f2030c11b01960184671800709be054c26b838d19c6001c25383ab0402306c00a84d1093e094413f80cd013a31cc09380b517560b9c22b836e819b1f5c0d984c880c3032c00a839309be054c24f84d104a208141c6827f09921164091810300c203da065c393093e032c13f8119022613241c6812306c20e740d582e301ed032e1c98b5b001e09fc1c684c90a0a02ec065400b9452002c4c540cb89ae137c5ad828b00260edc2a98c24816310fc00340ab8a9e0c345ac409b96aa15345ab409980a20d6401c40958b0216242b7409384362602045c003174e0bec1e7401d81d20072030c35f00c102161b78061811601841f34079800a11ca038c431156501be47a8bc280c30f141a9402b81d60a5c073400d801a00ac037818d00e2026c16482428057003404d8084801b0014239800d00f20344065807100de0184084818d05ba024c08d81cd033600ac075826d01e6163c33681fd04a501e615e8061801a0254065806f00f2000c0478061031a02641f180f501d6094a04cc11b012b003404c809500f2000c263818d000a11cc05580dd07da2fcc0b180b108d208b442e40ab801a00141c580cd08e60184003809500f2000c04c8461011e063410380f5006a033c3b184430a1a144c2d880ab0246239c1e2804f185102ae00280aa819f00d40578123196e0bdc12c40af91ce0ef4171407980f2003404a8099015e00340fe821f00f2001423981cc815f001408084c680f3046c030800d011e))) (q (q (ReplayFast.packedGroup 6 0xfc41e8837101ba0e0442383d9023a069405c8131062e000433c8273002e204c176861f0ca20b4c13f87ea80030c5c1398015025a005c036881305da187c32882d30fd60624638817b0002050a098c37101e2005420a812d0976054205cc37101e2005420a812d097604c457c81350a6e0db40b380b9028a055c2a2817d024104c61b880f1002a105409684bb026205461b681670172055c0a1c14504c904c62028015025a014c18f8121028605fc0984143825a2fac0a1804118e1050e1a58142828b059c1ad866b04ea080c07f413590fe014c09040dd81ba03d416480fa81eb051409a80f5000a0a1a0a2c175000a05441bf814510b105d60a88381028a1dba0a8c83f028b0f540ba4135828a0dfc4324043824632da005c0cf002e01e40088009001a071c005804514660eb400b80430752054408b83a3072633845608bdf0396174c09a811d07ae249c5ab8b510d1a297a0e5c05907e9071e33d83928017002c5178011038e00140308008838f00341c9800a838b23cc0ad811c8017005c005807880af01b402b41c381e201e20dfca89135e0cec54a419f952e22ec59f40ab81720d940558326833b005c4f3418186e21054644837682eb012408e40f38bc61e441b640cf86e2002a049c01700f3033c142809301e601e2067c11b00f223fc177408780aa11ca03ccb3911762a3a03bc18d06061e6a01ec00d019900ce01f8032807700f401d8260804f302403b401198ae10ec5db80110026033c0138473075a1364270820f041201e40a08587187208840ba826f010e095a0a0c07708e101e614a81e2804f058c0678c5718c2009c21d847109c201dc61c80cf176e004462b820902820a52005c0f10302005c1d483a3075a026425d853706da02e40ce807f02de126c022816702ae001447f831518ee0484139867b00160ba406e805700f20694072c51b01c9002e005805700d60bd20cec099030212ec1b68c890712103c20384710302026464484bb027e139203fc4e508260f1c1e5816f178a0e9a022c00d033a01fc02281be833b01fc0228441033d01fe62b8009001a067203ec07f00fa03da0cec3e5008a315c04c819d0592027c0e1839f09ca16040e241c387261054142419d98b210241d48045088206bc1ad8c27031206720dac3ad04b506963b6883d0702215204cca5900a6031a013cc57041e10ec2398c3914b2003400a8c57134e137401384db187a0ea45db83a300ee1134102825900220a640d28ca3013213ac0b78062835f011404f83e50101069629b821882db070c1b3415d953222ec5a0415182ba0eb40a8415d82920e8c0ae868d002e2a120aec0171639054600b8b248293005c52b408582de021208ec11d0f621ea428d80050e8e05243ca80e50f3d052633d811d802e04743b187950f62168c006874703060bb430f86870f521ebc180879e823b05b43b18794806300c45c84113800a040e00a802681eb0e040a240dd8e8e0b043b8408782ba039a02ac055000a0b240ef851300aa0eb43378c5f0cf6001406a8b7b010e13740a088d6810f0b24227844d0236005c08e81f900ad017e55088bb16bd015e0a4833080ab300421c851302360e9462f866f047a001400d83ab04a6092466e811b04a6113425c8b7b1802015427084dd0132081a02ac11b047a001400d82530492113c02a81f30349015608d823d000a006c1298249022e035400a805700820c240bc8055010e017a02bc00500ae0a5c14d812f040d02fe2808a8e812f074c0e38a4c809f013c27e8a88809f00fc01d8a5a8093005c04b82cf041e0b3c04b8207013a013c0fb83df059e103c07a800d002a0624617846106b60124063809580b218fc0da404f801a00541678189185e02742308097012a142c288841f009e03741ad815918de0adc02480bf035e08e2027c00d002a02542858511083e03d402780c6812f129c006841501ea0e4c14e8b4c812b256404a82cd041e129c00682c702aa044a04ac09d012e129c16680f50129025e16382cd039607340e8800d02aa081c07a8097002a11840a88103018d07460e6800d058e2fa42538154839b0b3412d41cb859a09fc12d4149908205243cf41c989ba00220e2c39701a5024621c8091083d06c603980c6835b10e460741ab973e2102076c345177203b20cfc11b12b106760ea8258833300ec49c418b9a1a0822072c18301c9030e2b480030185061e0bc82a5174105fe1b28178818b034c2ea819e8187031406140d1818a0342097c0c5025d035e06280d6805703140154099818a02620bec0c50b15057e062815e82a303140a84179818a0c720b8c0c5088905ae0628468800303140004153818a054a07bc0c501ed039e06280e6812303140484057818a015a03bc0c500ed014606280508073031401c4035818a00d20b0c0c50865052e06285ab0a7a01da08eca350fed043e22c81b081e305ac11640c1818a043c5c4402180220082056c17d02fe0136006875e809303140c4830e804300840564017802e00343b182fe802f19ec0d584bd000a047463380170fee012460d8cb7045207a40f9837101e201340b88c39112e10e412c82a905920b2c46382810c2e1e52026c04d002e06ac002811d009232dc5d687f70182002461c843b0c76074c45d89fa809b03140d5811d0092306c0fa8017196e048c60180bb009a) (ReplayFast.packedGroup 6 0x195c0314023803a00fc52781fd1502008c075804f0742315c54482f914de001c54b842b08f6065c5278a9109de00bc30385c1034e08ec031c24b150500be54489af005e344a027c45d000e2a5c23d83d104e6068c63b80a709f207941088a8304ba17d411d86190c0e180c32685f90c0207bc0f68a8d024a01d44768bc307722a4200ec045004609440fe80eb007e001c27b8bb5038201642f380df009e04f42df801d14b62d0405384f9072a2c32027c0eb007e2ed40ed806301a6306c1d0800318ee09c2001c1c10006013c115406380f2036c19e833908e6306413180630379013e3468ad6804700fc0fe80eb0552001c022824b04a20afc554800700e209cc08e8017015a07ec0ae82a30186013c22e8cef00ce152c3918727105a033449080230a2e146424c80c080cf2cec1978657161d013e00b815d009e09c414e84cb003a02ac2a583e8801b00345eb4015802a019a03bc00d00ed03e600681ae81eb005413240c5801a0312048c015012103c600a83be816b005405a40ef801a0782075c00d0fad03a600a8460813f003404f40e7801a1dc206bc00d0ee90356006874881a300343ac40cd801a1dda065c4bb1799005600680148187001c0cf40c196022bec58184f1092208ea02ec05d05e502f613f80bc8173063c40980b9108102f6084808f183d02e600b82e10a4a09e2058c001177902a61468802814b011458a408f8592256400d83ab0362056a02dc01b180209245574005808212ec002805a811703c40454049834201242f684010321000600384a5011e000408f408f80da000400b8079000e0722045c0d3012501262a68048810b005c3f287bd0fe902060038a7c80ff068c65b87da80f7005c5cf407385b6187c34380a480b300c45e84055800e083a024c42f092500ee0038704804f00ec5284021800e081a00dc00d0042094400d84728043009c62f844b16f60eac228844d035a10e4010839309c2034c26e80550036021465b807f049a0e94103808100b2022c1eb80a88043008420a809280430eac0d6801b000e00841d2820700b201ca013cc5f16f60eac0d6807b0092309c0ad80fb01f22fb4239802703021384049407b87560d6a00dcc5f08a2006a02ec4730027001400981028037015409040138026006c008845d00aa057c02e81208037004c00284d909ba16ac03d812100360b2c0828567146a039c12b407b859601fa02ec01700f5004e26e8a7d08a2317c02480050fae06e416585e8800f001c02e808e800f017400680b90162001c0aa82a7176e16b4009827d02d202f205cc05d001a001c08083e502aa121414f40ab826e07c2036c37100c3139402e84e50002002202ec017001a0184055805d09ba070a02ec119094a12ec02e845d09ba04bc62d816d00da01e406b83bb078202e202ec00d00c20172055c1c300bb031c13f822900b9025e0b78ca480bb06cc02e80f2810f003420a801702c601e2031c5e30329012e03184dd040e07cc01080d3196e012c61c40638042018c65b85e90451018e0788092804301fc21c8c39004232dc275816f02360eac1d2835b01a6018c07883d7035101fe0898b7b0b56129c0698a7d0572081c03f8d0f0872096444b8cb680ff083c1038b7b028230e429f8cb71a1d01ee03d8005087201b402485ab00fe15cc61c80ff0a7e14f41268087022a035400d813901a1021e07581d7037a02a45dd800301c603bc45d842d152d01fe2d584390aba050203dcc6100db10f41d683ab011e021c061825100fe071426e8c5b02360cf4036820118b6046c19e8c3903ae269c5bd807b020e0d02043c251049a0eb41d58b53167a2cbc5888a6105e203f203fcc5b168a2a4c18b807f00020cba03fc5bf167501be0fe825a80cb30ac06e87bc80bf09fc08540598512239a02bc18502c9014612883ae8053003c014403f801a0302018c03f006100b600b83f88057005c2794003812e2fda000c7630002005c08d8a2f150a22ec58a40018002003400184a50725000e08d800304b62564101802b002e0004517800d0726137408e820b04e100ae08d800304ae096c15a82cb12b204440008a2f001a035400d801507c20e4c06683a10766137c26e849f00a2039c2688343021e00b400b82a302ba09c40ec806f1521000651780030236003401584a500ae005c000801b04b6095c15a82a900f2016426a8c3909b6089c0734059901e0dcc06e8c2b1025015e015864f094a003400d81110236000c12d8257056a07fc13181bb0aaa031c26d80e6805700ac0b9811b0006096c0ff8065018d00ae2398017001a01e440780e9174a031c02c8537036d0006517811b001a000c02b802b00be00043b88841104e2154072885e8057003408d8057082a0ddc0c380ab0055015e5ae88bb153d00ae00b825b12b20b2c0fc80568007021c21e800300a60e941d5800d0cde00ac03f80cb0a562e0a03fc07f173225aa065c13f00e70604049402b8236016421e800d01aa01cc0cd8393019a137c0698153093e058411f802b03fe093c60d8c7f036500ae08b811b040a04cc129821704be00ac0bc40038ab601642b081710ad2000c51780cb0541021e04380c681bb003400040b9819e0eba000c0f501e20f441b88415000214f425d83cd01720d2400a850906f2052c12340b98b56129c2b6400181e2105425d80f507de)) (q (ReplayFast.packedGroup 5 0x53200ec009023a046c0a48033002e007442f884101ce039442a401d82ee019200ac27b10bd003e33d87f6801b004c00b808b10be2104073800d08ce168c051807f03cd003600b885f0816039a001c0030082036404f8003001300140474003801a000c27084d90012006c6008b7b002a003c0108d0f04b20c6414c850700710056004801d001a012c0044003801a315c0078009001a009c5bd80930036017400084cb0042012c6878017007e00540eb822b037a000c42380bf067201244fb40038456075c04d80310a9a111c465800313ed00c654b8a870a9a2a62007c01d00110036004801d000a03e4000800908460014006827f0cf6017400780590bd619c40188341068e2eb438740318996004c08e82b107f5003e004800501d6003400e827f0cf601740638bad0366145401e8c9701c10036004801d00d1002600084cb0062067400b8b230012015c0418b190e220292004c00d001e048463b8008801b12f4333805b0062003400b8044801b12f4333800c808b12f40ce867b00ba2c540c983b70cda07f45428b1301de01ac2df40318062048402284e109b22dec2288091128a307c0758c77011601bc60d4045808a048433d852500a601ea018c0610062048202dc09d01e1015e078809e809b0f0c07b40338cf6004a012c3d11939004e413804d1026005c41585a100d6015c01285330066028405187e5104212ec3e58013017a0472009c4cb009a0e0437c86fd076e004c3ff8c9b105900ce026882710260e044cf865d021a061400b80c901461f2c2d08533104220a411183170065013e02782d6808700040654029803200a201ec00118a100d600084e2800f001c0ee402382de031200ac087000b0b240028015029e062407b808b04fe02ec0b58c2f009e062c063801b006a096200ac04f0e09001605e8023000a0052011c2c918e604a40968022800b0b24031837118e6049c0ad805d06b6013c045800501e6016c0e7836301ba218200ac67b059231cc094812d024e056c02e8063009e04ec0118017002a209c25982071526297c044804500b61b540cc80e3161d008e0458c0300850056049867b059231cc096805d00c609cc00b82790116005404c831b0a060c2c0118084802b00f40ad8c73024e03d404e812906b6062404b840f012a046c00a4063831204ac0ac801d02ad00be056818d005e01da027c001010d00fe2f48636806b001c382809d01d200d45bd8d0f048a02d404540138002004c23b403382c614da018c053032a022a017c18301a9009e0198031004d008e413807310bd00761648017003a008c1288a9880470074527803f004601f40068a89037e) (q (ReplayFast.packedGroup 4 0x20415a811d015a0b9430d8611001a01ac0548846801b033414680d0801727dc4f789af08f200dc1ba4007800a002400b800b0116001c1ab80030002132c4f589f713de03b44c240078012048400680050116048c6168013000e0dc405c806b04f6035a006c00501160d5c0058017000600042658b19162a28ec0768b22800f001400381470115001e0048120800b0024002812100a6001c007819506e2003405c867b00290036003800f032a004400280090006003400c804f0fed006600b8b46801b003c0028007032a00441b0801b0012000c0068c2500520234023825704ce017a006c007000a0024001800118ee006408f840711ad001e002800d000e06d2006c00f097600d403085af06e2003405c801588aa00aa006c009001a01ea003c007001b003c1ae8060800f003c0048007002e0aa4021801300ca06aa003c00b000b001c036800f000e010c1398001000a003400b802d1082004c165802505a100360078005000e010c139802f002e004c13c80e700d60032003c003000e003c5bd836106ba000410488e7009a005401180f6802b001c001805500220142003c093019e00040078003002a0824046857d16f6006c05780b7000d0056058800f8006000405940098236002400b801d001e30b4009801f00ca005200fc2a9003e) (ReplayFast.packedGroup 1 0x21c0048005000600042658017001619ec0018001041e0aa410481e90026005c00382730076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17489 : (runProg 6 (evenMask 217) (s17489,get4 s17489 0) p17489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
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
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u106 (R u90 (R u76 Z501 76) 90) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5659 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1112 86),Z6830,(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R u49 Z2518 49),Z3553⟩,⟨⟨(R u65 Z226 65),Z5968,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u76 Z1426 76),(R (R Z7188 u82 82) u88 88),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u113 Z2731 113),Z3848⟩,⟨⟨(R u15 Z530 15),Z6242,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7407 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2958 113),(R Z4538 u112 112)⟩,⟨⟨(R u15 Z762 15),Z6708,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2048,Z7738,Z2048,Z2048⟩,(R u127 Z3250 127),Z5116⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5717 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1180 u88 88),Z6860,(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2541,Z3617⟩,⟨⟨Z300,(R Z6036 u82 82),Z300,Z300⟩,⟨Z1495,(R Z7234 u82 82),Z1495,Z1495⟩,(R u86 Z2788 86),Z3886⟩,⟨⟨(R u15 Z621 15),(R Z6378 u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1812 u100 100) u107 107),(R Z7509 u88 88),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,(R u63 Z3036 63),(R (R (R Z4608 u38 38) u102 102) u112 112)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z6741 u74 74),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,(R u108 (R u106 Z2163 106) 108),(R u63 Z3270 63),(R Z5149 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5757 u38 38) u100 100) u102 102) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1264 90),Z6992,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2575 113),Z3680⟩,⟨⟨Z369,(R Z6132 u74 74),Z369,Z369⟩,⟨(R u90 Z1538 90),(R Z7290 u82 82),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u127 Z2847 127),Z4160⟩,⟨⟨Z688,Z6496,Z688,Z688⟩,⟨Z1871,(R Z7530 u88 88),Z1871,Z1871⟩,(R u127 Z3162 127),(R Z4732 u124 124)⟩,⟨⟨(R u20 Z973 20),(R Z6761 u82 82),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2338,Z3345,(R Z5439 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1366,(R (R Z7092 u74 74) u88 88),Z1366,Z1366⟩,Z2664,Z3763⟩,⟨⟨Z406,(R Z6196 u82 82),Z406,Z406⟩,⟨Z1606,Z7333,Z1606,Z1606⟩,Z2902,Z4450⟩,⟨⟨(R u15 Z741 15),Z6580,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2007,Z7649,Z2007,Z2007⟩,Z3214,(R Z4855 u112 112)⟩,⟨⟨(R u20 Z989 20),Z6791,(R u20 Z989 20),(R u20 Z989 20)⟩,(R (R Z2398 u102 102) u112 112),Z3460,(R (R Z5589 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5677 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z6839,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,(R u113 Z2527 113),Z3561⟩,⟨⟨(R u65 Z237 65),Z5994,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1464,(R (R Z7205 u82 82) u88 88),Z1464,Z1464⟩,(R u113 Z2743 113),Z3861⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z6272,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1712,Z7450,Z1712,Z1712⟩,(R u106 Z2997 106),(R (R (R Z4556 u38 38) u100 100) u102 102)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z6722,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2066,Z7753,Z2066,Z2066⟩,(R u127 Z3254 127),(R (R Z5129 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5722 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1189 20),Z6870,(R u20 Z1189 20),(R u20 Z1189 20)⟩,(R u49 Z2545 49),Z3632⟩,⟨⟨(R u15 Z320 15),Z6064,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1500,(R Z7248 u82 82),Z1500,Z1500⟩,(R u86 Z2797 86),(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u79 Z646 79),Z6404,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1817 u107 107),(R Z7514 u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z3068 u107 107) u124 124),(R (R Z4620 u38 38) u102 102)⟩,⟨⟨Z936,(R Z6747 u74 74),Z936,Z936⟩,(R u108 (R u106 Z2173 106) 108),(R u63 Z3274 63),(R (R (R Z5159 u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z5779 u100 100) u112 112),Z88,Z88⟩,⟨Z1287,Z7019,Z1287,Z1287⟩,(R u49 Z2610 49),Z3697⟩,⟨⟨Z378,(R Z6164 u74 74),Z378,Z378⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z7307 u88 88),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,Z2855,(R Z4184 u124 124)⟩,⟨⟨Z693,Z6536,Z693,Z693⟩,⟨Z1911,(R Z7546 u88 88),Z1911,Z1911⟩,Z3177,(R Z4764 u112 112)⟩,⟨⟨(R u20 Z977 20),Z6767,(R u20 Z977 20),(R u20 Z977 20)⟩,Z2343,Z3380,(R Z5454 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5833 u112 112) u124 124),Z141,Z141⟩,⟨Z1388,(R Z7134 u74 74),Z1388,Z1388⟩,Z2668,Z3773⟩,⟨⟨(R u1 Z426 1),(R Z6204 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1629,Z7346,Z1629,Z1629⟩,(R Z2910 u88 88),Z4470⟩,⟨⟨(R u79 Z745 79),Z6608,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2025,Z7675,Z2025,Z2025⟩,Z3221,(R Z4865 u100 100)⟩,⟨⟨Z1023,(R Z6795 u88 88),Z1023,Z1023⟩,(R u63 (R u15 Z2421 15) 63),Z3489,Z5607⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5707 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,Z6845,Z1129,Z1129⟩,(R u113 Z2531 113),Z3589⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z6008,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1479,(R (R Z7209 u82 82) u88 88),Z1479,Z1479⟩,(R Z2774 u38 38),Z3874⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z6328,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z7498 u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u90 Z3009 90),(R Z4578 u100 100)⟩,⟨⟨(R u79 Z792 79),(R Z6733 u74 74),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2081 u100 100) u112 112),Z7768,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u127 Z3260 127),(R Z5136 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5731,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1199 20),Z6882,(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R u49 Z2549 49),Z3639⟩,⟨⟨(R u79 Z335 79),Z6092,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1516,(R Z7255 u82 82),Z1516,Z1516⟩,(R u63 Z2821 63),(R Z4044 u124 124)⟩,⟨⟨(R u79 Z657 79),Z6420,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1824,(R Z7520 u88 88),Z1824,Z1824⟩,Z3124,Z4648⟩,⟨⟨Z963,(R Z6751 u82 82),Z963,Z963⟩,(R Z2214 u44 44),(R (R Z3316 u112 112) u124 124),(R (R (R Z5163 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5793 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1327 90),(R (R Z7043 u74 74) u82 82),(R u90 Z1327 90),(R u90 Z1327 90)⟩,(R u113 Z2624 113),Z3719⟩,⟨⟨Z392,(R Z6176 u82 82),Z392,Z392⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7311 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2883,(R (R Z4334 u38 38) u102 102)⟩,⟨⟨Z712,Z6556,Z712,Z712⟩,⟨(R Z1920 u102 102),(R Z7553 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3197,(R (R Z4804 u38 38) u102 102)⟩,⟨⟨(R u20 Z981 20),Z6775,(R u20 Z981 20),(R u20 Z981 20)⟩,Z2348,Z3412,Z5463⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5957 u74 74),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1393,(R Z7176 u82 82),Z1393,Z1393⟩,(R (R (R Z2697 u84 84) u100 100) u124 124),Z3813⟩,⟨⟨(R u65 Z452 65),(R Z6218 u82 82),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1654 u88 88),Z7375,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2921 49),(R Z4508 u124 124)⟩,⟨⟨(R u79 Z749 79),Z6632,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2030,Z7698,Z2030,Z2030⟩,Z3226,(R (R (R Z4872 u38 38) u102 102) u112 112)⟩,⟨⟨(R Z1048 u22 22),(R Z6799 u88 88),(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2469,Z3496,(R Z5616 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5713 u100 100) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1168,Z6849,Z1168,Z1168⟩,(R u113 Z2536 113),Z3613⟩,⟨⟨(R u86 Z285 86),Z6027,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1491,(R (R Z7214 u82 82) u88 88),Z1491,Z1491⟩,(R (R Z2778 u22 22) u38 38),Z3881⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z6362 u88 88),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1770,(R Z7504 u88 88),Z1770,Z1770⟩,(R u63 Z3023 63),(R (R Z4592 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6737 u74 74),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2108 u42 42),Z7794,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3265 63),(R Z5142 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5749 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,(R (R Z6903 u82 82) u88 88),Z1235,Z1235⟩,(R u113 Z2569 113),Z3654⟩,⟨⟨(R u79 Z344 79),(R (R Z6104 u74 74) u82 82),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1533 90),(R Z7274 u82 82),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u127 Z2837 127),Z4146⟩,⟨⟨Z669,Z6454,Z669,Z669⟩,⟨Z1831,(R Z7524 u88 88),Z1831,Z1831⟩,(R u127 Z3151 127),(R Z4710 u112 112)⟩,⟨⟨(R Z967 u84 84),(R Z6755 u82 82),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2326,Z3321,(R Z5187 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5808 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 (R (R Z1339 u74 74) u82 82) 90),(R (R Z7084 u74 74) u88 88),(R u90 (R (R Z1339 u74 74) u82 82) 90),(R u90 (R (R Z1339 u74 74) u82 82) 90)⟩,(R u113 Z2635 113),Z3759⟩,⟨⟨(R Z402 u88 88),(R Z6184 u82 82),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7316 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2891,Z4422⟩,⟨⟨(R Z720 u74 74),Z6566,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1978,(R Z7566 u88 88),Z1978,Z1978⟩,Z3203,(R (R Z4840 u38 38) u102 102)⟩,⟨⟨(R u20 Z985 20),Z6783,(R u20 Z985 20),(R u20 Z985 20)⟩,Z2364,Z3420,(R Z5472 u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5962 u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1403 20),(R Z7181 u82 82),(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u49 Z2706 49),Z3830⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R Z6228 u82 82),(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7395,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2943 113),(R (R Z4517 u38 38) u102 102)⟩,⟨⟨(R u79 Z755 79),Z6668,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2038,Z7717,Z2038,Z2038⟩,(R u63 Z3241 63),Z5090⟩,⟨⟨(R u86 Z1057 86),(R Z6805 u88 88),(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R Z2479 u44 44),Z3521,(R Z5628 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1122 86),Z6832,(R u86 Z1122 86),(R u86 Z1122 86)⟩,(R u49 Z2524 49),Z3557⟩,⟨⟨(R u65 Z227 65),(R Z5974 u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z7202 u82 82) u88 88),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R u113 Z2732 113),Z3854⟩,⟨⟨(R u15 Z531 15),Z6248,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7410 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2965,Z4544⟩,⟨⟨(R u15 Z766 15),Z6712,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2049,Z7739,Z2049,Z2049⟩,(R u127 Z3251 127),(R (R Z5118 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,Z6862,Z1181,Z1181⟩,(R u49 Z2542 49),Z3618⟩,⟨⟨(R u15 Z308 15),Z6040,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1496,(R Z7235 u82 82),Z1496,Z1496⟩,Z2790,Z3927⟩,⟨⟨(R u15 Z622 15),(R Z6380 u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7510 u88 88),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u63 Z3037 63),(R (R Z4617 u38 38) u102 102)⟩,⟨⟨Z917,(R Z6744 u74 74),Z917,Z917⟩,(R u108 (R u106 Z2164 106) 108),(R u63 Z3271 63),(R (R Z5153 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1265 90),Z6998,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R Z2593 u82 82),Z3683⟩,⟨⟨Z372,(R Z6136 u74 74),Z372,Z372⟩,⟨(R u90 Z1539 90),(R Z7292 u82 82),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u127 Z2849 127),(R Z4166 u107 107)⟩,⟨⟨Z689,Z6512,Z689,Z689⟩,⟨(R Z1893 u38 38),(R Z7532 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3164 127),Z4756⟩,⟨⟨(R u20 Z974 20),(R Z6762 u82 82),(R u20 Z974 20),(R u20 Z974 20)⟩,Z2339,Z3352,Z5443⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1369,(R Z7115 u74 74),Z1369,Z1369⟩,(R u20 Z2665 20),Z3764⟩,⟨⟨(R u1 Z414 1),(R Z6198 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1617,Z7334,Z1617,Z1617⟩,(R Z2907 u88 88),(R Z4454 u112 112)⟩,⟨⟨(R u79 Z742 79),Z6592,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2009,Z7653,Z2009,Z2009⟩,Z3215,Z4856⟩,⟨⟨(R u20 Z990 20),Z6792,(R u20 Z990 20),(R u20 Z990 20)⟩,(R u63 (R u15 Z2411 15) 63),Z3464,(R Z5598 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z6840,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,(R u113 Z2528 113),Z3572⟩,⟨⟨(R u65 Z238 65),Z5996,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1470,(R (R Z7206 u82 82) u88 88),Z1470,Z1470⟩,(R u113 Z2744 113),Z3864⟩,⟨⟨(R u79 Z550 79),Z6288,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z7458,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u90 Z2998 90),(R (R Z4568 u100 100) u107 107)⟩,⟨⟨(R u79 Z787 79),Z6727,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z7763,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,(R u127 Z3255 127),Z5130⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1190,Z6878,Z1190,Z1190⟩,(R u49 Z2546 49),Z3633⟩,⟨⟨(R u79 Z328 79),Z6068,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1503,(R Z7250 u82 82),Z1503,Z1503⟩,(R Z2800 u102 102),Z4018⟩,⟨⟨(R u79 Z647 79),Z6408,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1819,(R Z7515 u88 88),Z1819,Z1819⟩,Z3086,(R Z4634 u112 112)⟩,⟨⟨Z960,(R Z6748 u82 82),Z960,Z960⟩,(R u108 (R u106 Z2174 106) 108),(R u127 Z3292 127),(R (R Z5160 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5784 u100 100) u112 112) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1315 90),Z7021,(R u90 Z1315 90),(R u90 Z1315 90)⟩,(R u113 Z2621 113),Z3701⟩,⟨⟨Z380,(R Z6170 u82 82),Z380,Z380⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z7308 u88 88),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,Z2859,Z4186⟩,⟨⟨Z694,Z6540,Z694,Z694⟩,⟨Z1912,(R Z7548 u88 88),Z1912,Z1912⟩,Z3194,Z4767⟩,⟨⟨(R u20 Z978 20),Z6768,(R u20 Z978 20),(R u20 Z978 20)⟩,Z2344,Z3395,(R (R Z5455 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1389,(R Z7142 u74 74),Z1389,Z1389⟩,(R (R Z2694 u100 100) u124 124),Z3774⟩,⟨⟨(R u65 Z446 65),(R Z6208 u82 82),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1630,Z7350,Z1630,Z1630⟩,(R Z2911 u88 88),(R Z4476 u100 100)⟩,⟨⟨(R u79 Z746 79),Z6620,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2027,Z7688,Z2027,Z2027⟩,Z3223,(R (R Z4868 u38 38) u102 102)⟩,⟨⟨(R Z1044 u22 22),(R Z6796 u88 88),(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u127 (R u79 Z2443 79) 127),Z3491,(R (R (R Z5608 u38 38) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5708 u38 38) u100 100) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1130,Z6846,Z1130,Z1130⟩,(R u113 Z2532 113),Z3591⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z6016,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1481,(R (R Z7211 u82 82) u88 88),Z1481,Z1481⟩,(R Z2775 u22 22),Z3875⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z6344,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u106 Z1758 106),(R Z7501 u88 88),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u106 (R u90 Z3010 90) 106),(R Z4580 u100 100)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6734 u74 74) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z7773,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,(R u127 Z3261 127),(R Z5138 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5739 u107 107) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1200 20),Z6883,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R u49 Z2550 49),Z3641⟩,⟨⟨(R u79 Z340 79),Z6096,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u86 Z1528 86),(R Z7256 u82 82),(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u63 Z2824 63),Z4048⟩,⟨⟨(R u79 Z658 79),Z6424,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1825,(R Z7521 u88 88),Z1825,Z1825⟩,(R u63 Z3127 63),(R (R Z4688 u107 107) u124 124)⟩,⟨⟨(R Z964 u84 84),(R Z6752 u82 82),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2295,Z3317,(R (R Z5164 u38 38) u102 102)⟩⟩,⟨⟨⟨Z113,(R (R Z5795 u38 38) u102 102),Z113,Z113⟩,⟨(R u90 (R (R Z1335 u74 74) u82 82) 90),(R (R Z7049 u74 74) u82 82),(R u90 (R (R Z1335 u74 74) u82 82) 90),(R u90 (R (R Z1335 u74 74) u82 82) 90)⟩,(R u113 Z2632 113),Z3739⟩,⟨⟨Z394,(R (R Z6178 u82 82) u88 88),Z394,Z394⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7312 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2884,Z4360⟩,⟨⟨Z717,Z6558,Z717,Z717⟩,⟨(R Z1922 u102 102),(R Z7561 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3198,Z4810⟩,⟨⟨(R u20 Z982 20),Z6776,(R u20 Z982 20),(R u20 Z982 20)⟩,Z2351,Z3415,(R (R (R Z5464 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5959 u74 74),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1394,(R Z7177 u82 82),Z1394,Z1394⟩,(R (R (R Z2698 u84 84) u100 100) u124 124),Z3823⟩,⟨⟨(R Z455 u74 74),(R Z6220 u82 82),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1655,Z7376,Z1655,Z1655⟩,(R u49 Z2929 49),Z4510⟩,⟨⟨(R u79 Z750 79),Z6638,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2035,Z7702,Z2035,Z2035⟩,Z3227,(R (R Z4873 u38 38) u102 102)⟩,⟨⟨(R u86 Z1051 86),(R Z6802 u88 88),(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R Z2475 u44 44),Z3510,(R (R Z5617 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5714 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1176 u88 88),Z6853,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2537 113),Z3614⟩,⟨⟨(R u86 Z287 86),Z6028,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1492,(R Z7228 u82 82),Z1492,Z1492⟩,(R (R Z2779 u22 22) u38 38),Z3882⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z6364 u88 88),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1785,(R Z7505 u88 88),Z1785,Z1785⟩,(R u63 Z3024 63),(R (R (R Z4600 u38 38) u102 102) u107 107)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6738 u74 74),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2115 106),Z7795,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3267 63),(R Z5144 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1259 u26 26),(R Z6947 u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2570 113),Z3656⟩,⟨⟨(R u79 Z346 79),(R Z6106 u74 74),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u86 Z1534 86),(R Z7275 u82 82),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u127 Z2840 127),(R Z4152 u100 100)⟩,⟨⟨Z671,Z6456,Z671,Z671⟩,⟨Z1834,(R Z7527 u88 88),Z1834,Z1834⟩,(R u127 Z3152 127),(R (R Z4716 u112 112) u124 124)⟩,⟨⟨Z969,(R Z6756 u82 82),Z969,Z969⟩,Z2329,Z3324,(R (R Z5188 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5810 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 (R (R Z1340 u74 74) u82 82) 90),(R (R Z7085 u74 74) u88 88),(R u90 (R (R Z1340 u74 74) u82 82) 90),(R u90 (R (R Z1340 u74 74) u82 82) 90)⟩,(R u113 Z2636 113),Z3760⟩,⟨⟨(R Z403 u88 88),(R Z6186 u82 82),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7317 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2896,Z4426⟩,⟨⟨(R Z722 u74 74),Z6568,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z2002,Z7643,Z2002,Z2002⟩,Z3208,Z4848⟩,⟨⟨(R u20 Z986 20),Z6784,(R u20 Z986 20),(R u20 Z986 20)⟩,(R u106 Z2381 106),Z3452,(R (R (R Z5477 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5963 u82 82),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 Z1412 20),(R Z7184 u82 82),(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u49 Z2707 49),Z3832⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R Z6230 u82 82),(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7398 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2947 113),(R (R Z4518 u38 38) u102 102)⟩,⟨⟨(R u79 Z757 79),Z6670,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2039,Z7733,Z2039,Z2039⟩,(R u63 Z3247 63),Z5091⟩,⟨⟨Z1075,Z6819,Z1075,Z1075⟩,(R u49 Z2510 49),Z3522,(R (R Z5639 u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5671 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6836,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,(R u113 Z2525 113),Z3559⟩,⟨⟨(R u65 Z232 65),Z5990,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,(R (R Z7203 u82 82) u88 88),Z1447,Z1447⟩,(R u113 Z2733 113),Z3858⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6254,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7437,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2989 u26 26) u42 42),(R Z4546 u124 124)⟩,⟨⟨(R u15 Z767 15),(R Z6717 u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2050,Z7740,Z2050,Z2050⟩,(R u127 Z3252 127),(R Z5123 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5720 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1187 20),Z6865,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u49 Z2543 49),Z3619⟩,⟨⟨(R u15 Z309 15),Z6044,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1497,(R Z7241 u82 82),Z1497,Z1497⟩,(R u86 Z2792 86),(R Z4012 u100 100)⟩,⟨⟨(R u15 Z634 15),(R Z6388 u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1814 u100 100),(R Z7511 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z3057 127),(R (R Z4618 u38 38) u102 102)⟩,⟨⟨(R u20 Z922 20),(R Z6745 u74 74),(R u20 Z922 20),(R u20 Z922 20)⟩,(R u108 (R u106 Z2165 106) 108),(R u63 Z3272 63),(R Z5154 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5759 u38 38) u100 100) u102 102) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1267 90),Z7006,(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u49 Z2597 49),Z3684⟩,⟨⟨Z374,(R Z6144 u74 74),Z374,Z374⟩,⟨(R u86 Z1541 86),(R Z7293 u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u127 Z2850 127),(R Z4168 u107 107)⟩,⟨⟨Z690,Z6524,Z690,Z690⟩,⟨(R Z1894 u38 38),(R Z7535 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3166 127),Z4757⟩,⟨⟨(R u20 Z975 20),(R Z6763 u82 82),(R u20 Z975 20),(R u20 Z975 20)⟩,Z2341,Z3376,(R Z5444 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5815 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1376,(R Z7121 u74 74),Z1376,Z1376⟩,(R u20 Z2666 20),Z3765⟩,⟨⟨(R u1 Z415 1),(R Z6200 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1627,Z7336,Z1627,Z1627⟩,(R Z2908 u88 88),(R Z4464 u124 124)⟩,⟨⟨(R u79 Z743 79),Z6596,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2016,Z7657,Z2016,Z2016⟩,Z3216,Z4858⟩,⟨⟨(R u20 Z992 20),(R Z6793 u88 88),(R u20 Z992 20),(R u20 Z992 20)⟩,(R u63 (R u15 Z2417 15) 63),Z3465,(R (R Z5599 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5679 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z6841,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,(R u113 Z2529 113),Z3575⟩,⟨⟨(R u65 Z239 65),Z6000,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,(R (R Z7207 u82 82) u88 88),Z1471,Z1471⟩,(R u113 Z2745 113),Z3866⟩,⟨⟨(R u79 Z555 79),Z6300,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1735 u38 38),(R Z7491 u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u106 (R u90 Z3001 90) 106),(R Z4572 u100 100)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z6728,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z7766,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,(R u127 Z3256 127),(R Z5132 u107 107)⟩⟩,⟨⟨⟨Z35,(R (R Z5724 u38 38) u102 102),Z35,Z35⟩,⟨Z1191,Z6880,Z1191,Z1191⟩,(R u49 Z2547 49),Z3635⟩,⟨⟨(R u79 Z331 79),Z6072,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1504,(R Z7253 u82 82),Z1504,Z1504⟩,(R u63 Z2814 63),(R Z4034 u112 112)⟩,⟨⟨(R u79 Z648 79),Z6412,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1821,(R Z7518 u88 88),Z1821,Z1821⟩,(R Z3094 u44 44),Z4638⟩,⟨⟨Z961,(R Z6749 u82 82),Z961,Z961⟩,(R u108 (R u106 Z2176 106) 108),(R u127 Z3294 127),(R (R (R Z5161 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5785 u100 100) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u90 Z1318 90),(R (R Z7037 u74 74) u82 82),(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u113 Z2622 113),Z3704⟩,⟨⟨Z383,(R Z6172 u82 82),Z383,Z383⟩,⟨(R u90 Z1545 90),(R Z7309 u88 88),(R u90 Z1545 90),(R u90 Z1545 90)⟩,Z2871,Z4188⟩,⟨⟨Z695,Z6544,Z695,Z695⟩,⟨(R Z1918 u102 102),(R Z7549 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3195,Z4802⟩,⟨⟨(R u20 Z979 20),Z6769,(R u20 Z979 20),(R u20 Z979 20)⟩,Z2345,Z3397,(R Z5460 u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5886 u82 82),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1390,(R Z7154 u74 74),Z1390,Z1390⟩,(R (R Z2695 u84 84) u124 124),Z3794⟩,⟨⟨(R u65 Z449 65),(R Z6210 u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1631,Z7371,Z1631,Z1631⟩,Z2912,(R (R Z4478 u38 38) u102 102)⟩,⟨⟨(R u79 Z747 79),Z6624,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2028,Z7690,Z2028,Z2028⟩,Z3224,(R (R (R Z4870 u38 38) u102 102) u107 107)⟩,⟨⟨(R Z1045 u22 22),(R Z6797 u88 88),(R Z1045 u22 22),(R Z1045 u22 22)⟩,(R u127 (R u79 Z2447 79) 127),Z3493,(R (R Z5613 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5709 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,Z6847,Z1154,Z1154⟩,(R u113 Z2533 113),Z3595⟩,⟨⟨(R u86 Z276 86),Z6018,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1482,(R (R Z7212 u82 82) u88 88),Z1482,Z1482⟩,(R (R Z2776 u22 22) u38 38),Z3878⟩,⟨⟨(R u76 Z608 76),Z6348,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7502 u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u106 (R u90 Z3011 90) 106),(R (R Z4584 u100 100) u124 124)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6735 u74 74),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2105 u42 42),Z7779,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3263 127),(R (R Z5139 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5742 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1201 20),(R (R Z6887 u74 74) u88 88),(R u20 Z1201 20),(R u20 Z1201 20)⟩,(R u49 Z2551 49),Z3642⟩,⟨⟨(R u79 Z341 79),Z6100,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z7258 u82 82),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,(R u63 Z2826 63),Z4138⟩,⟨⟨(R u79 Z659 79),Z6440,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1828,(R Z7522 u88 88),Z1828,Z1828⟩,(R u63 Z3128 63),(R Z4692 u107 107)⟩,⟨⟨(R Z965 u84 84),(R Z6753 u82 82),(R Z965 u84 84),(R Z965 u84 84)⟩,Z2300,Z3318,(R Z5168 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R Z7054 u74 74) u88 88),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,(R u113 Z2633 113),Z3756⟩,⟨⟨Z397,(R (R Z6180 u82 82) u88 88),Z397,Z397⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7313 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2886,(R Z4362 u124 124)⟩,⟨⟨(R Z718 u74 74),Z6560,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1923,(R Z7562 u88 88),Z1923,Z1923⟩,Z3200,(R (R Z4829 u38 38) u102 102)⟩,⟨⟨(R u20 Z983 20),Z6777,(R u20 Z983 20),(R u20 Z983 20)⟩,Z2352,Z3417,(R (R Z5469 u100 100) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5960 u74 74),Z194,Z194⟩,⟨(R u20 Z1399 20),(R Z7178 u82 82),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R (R (R Z2699 u84 84) u100 100) u124 124),Z3826⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z6222 u82 82),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1656 u88 88),Z7380,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u49 Z2932 49),(R Z4514 u100 100)⟩,⟨⟨(R u79 Z751 79),Z6652,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2036,Z7705,Z2036,Z2036⟩,Z3228,(R (R (R Z4874 u38 38) u102 102) u124 124)⟩,⟨⟨(R u86 Z1052 86),(R Z6803 u88 88),(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R Z2477 u44 44),Z3514,(R (R (R Z5621 u38 38) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5715 u100 100) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1177 u88 88),Z6854,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2538 113),Z3615⟩,⟨⟨(R u86 Z290 86),(R Z6032 u74 74),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1493,(R Z7229 u82 82),Z1493,Z1493⟩,Z2781,Z3883⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z6368 u88 88),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1788,(R Z7506 u88 88),Z1788,Z1788⟩,(R u63 Z3025 63),(R (R Z4602 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6739 u74 74),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2116 106),Z7820,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3268 63),Z5145⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5755 u38 38) u100 100) u102 102) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1260 u26 26),(R Z6948 u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2572 113),Z3661⟩,⟨⟨Z349,(R (R Z6114 u74 74) u88 88),Z349,Z349⟩,⟨(R u86 Z1535 86),(R Z7279 u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u127 Z2841 127),(R (R Z4154 u38 38) u102 102)⟩,⟨⟨Z676,Z6460,Z676,Z676⟩,⟨Z1837,(R Z7528 u88 88),Z1837,Z1837⟩,(R u127 Z3153 127),(R Z4722 u124 124)⟩,⟨⟨(R u20 Z971 20),(R Z6757 u82 82),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2330,Z3325,(R Z5189 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,(R (R Z7088 u74 74) u88 88),Z1341,Z1341⟩,Z2647,Z3761⟩,⟨⟨(R Z404 u88 88),(R Z6190 u82 82),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7319 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2897,(R (R Z4436 u38 38) u102 102)⟩,⟨⟨(R Z723 u74 74),Z6572,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z2004,Z7645,Z2004,Z2004⟩,Z3209,(R Z4849 u100 100)⟩,⟨⟨(R u20 Z987 20),Z6789,(R u20 Z987 20),(R u20 Z987 20)⟩,Z2384,Z3456,(R (R Z5478 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5964 u82 82),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1421 90),(R Z7185 u82 82),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u49 Z2719 49),Z3842⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z6232 u82 82),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7400 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2953 113),(R (R Z4519 u38 38) u102 102)⟩,⟨⟨(R u15 Z760 15),Z6692,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2040,Z7734,Z2040,Z2040⟩,(R u127 Z3248 127),(R Z5098 u112 112)⟩,⟨⟨(R u86 Z1110 86),Z6826,(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R u49 Z2511 49),Z3524,(R Z5653 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z6838,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,(R u113 Z2526 113),Z3560⟩,⟨⟨(R u65 Z233 65),Z5992,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1452,(R (R Z7204 u82 82) u88 88),Z1452,Z1452⟩,(R u113 Z2739 113),Z3860⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z6270,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7444,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2990 u26 26) u42 42),Z4550⟩,⟨⟨(R u15 Z768 15),Z6721,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2051 u38 38),Z7751,(R Z2051 u38 38),(R Z2051 u38 38)⟩,(R u127 Z3253 127),(R Z5128 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5721 u38 38) u102 102) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1188 20),Z6866,(R u20 Z1188 20),(R u20 Z1188 20)⟩,(R u49 Z2544 49),Z3620⟩,⟨⟨(R u15 Z317 15),Z6052,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1499,(R Z7245 u82 82),Z1499,Z1499⟩,(R u86 Z2794 86),(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R u79 Z645 79),(R Z6390 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7513 u88 88),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u127 Z3062 127),(R (R Z4619 u38 38) u102 102)⟩,⟨⟨(R u20 Z926 20),(R Z6746 u74 74),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u106 Z2168 106),(R u63 Z3273 63),(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R (R Z5760 u38 38) u100 100) u102 102),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u90 Z1271 90),Z7018,(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u49 Z2598 49),Z3690⟩,⟨⟨Z377,(R Z6160 u74 74),Z377,Z377⟩,⟨Z1542,Z7299,Z1542,Z1542⟩,(R u127 Z2852 127),Z4180⟩,⟨⟨Z691,Z6534,Z691,Z691⟩,⟨(R Z1896 u38 38),(R Z7536 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3175,(R (R Z4759 u38 38) u102 102)⟩,⟨⟨(R u20 Z976 20),(R Z6765 u88 88),(R u20 Z976 20),(R u20 Z976 20)⟩,Z2342,Z3378,Z5453⟩⟩,⟨⟨⟨Z139,(R (R (R Z5816 u38 38) u102 102) u124 124),Z139,Z139⟩,⟨Z1382,(R Z7128 u74 74),Z1382,Z1382⟩,(R u20 Z2667 20),Z3769⟩,⟨⟨(R u1 Z424 1),(R Z6202 u82 82),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1628,Z7340,Z1628,Z1628⟩,(R Z2909 u88 88),Z4468⟩,⟨⟨(R u79 Z744 79),Z6600,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2024,Z7670,Z2024,Z2024⟩,Z3220,(R (R (R Z4859 u38 38) u100 100) u102 102)⟩,⟨⟨(R u20 Z995 20),(R Z6794 u88 88),(R u20 Z995 20),(R u20 Z995 20)⟩,(R u63 (R u15 Z2420 15) 63),Z3488,(R Z5604 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5704 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z6844,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,(R u113 Z2530 113),Z3579⟩,⟨⟨Z247,Z6004,Z247,Z247⟩,⟨Z1478,(R (R Z7208 u82 82) u88 88),Z1478,Z1478⟩,Z2753,Z3868⟩,⟨⟨(R u76 Z599 76),Z6316,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1736 u42 42),(R Z7497 u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u106 Z3008 106),(R (R Z4576 u100 100) u112 112)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z6731 u74 74) u82 82),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z2080 u102 102) u112 112),Z7767,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u127 Z3257 127),(R Z5134 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5728 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1192,Z6881,Z1192,Z1192⟩,(R u49 Z2548 49),Z3637⟩,⟨⟨(R u79 Z334 79),Z6080,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1510,(R Z7254 u82 82),Z1510,Z1510⟩,(R u63 Z2815 63),Z4038⟩,⟨⟨(R u79 Z656 79),Z6416,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1822,(R Z7519 u88 88),Z1822,Z1822⟩,(R Z3096 u44 44),(R Z4644 u124 124)⟩,⟨⟨Z962,(R (R Z6750 u82 82) u88 88),Z962,Z962⟩,(R u106 (R Z2187 u74 74) 106),(R u127 Z3299 127),(R (R Z5162 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u90 Z1321 90),(R (R (R Z7039 u74 74) u82 82) u88 88),(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u113 Z2623 113),Z3706⟩,⟨⟨Z386,(R Z6174 u82 82),Z386,Z386⟩,⟨(R u86 Z1546 86),(R Z7310 u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,Z2875,Z4328⟩,⟨⟨Z706,Z6548,Z706,Z706⟩,⟨(R Z1919 u102 102),(R Z7551 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3196,(R Z4803 u100 100)⟩,⟨⟨(R u20 Z980 20),Z6772,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2347,Z3399,Z5461⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5956,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1392,(R (R Z7174 u82 82) u88 88),Z1392,Z1392⟩,(R (R Z2696 u84 84) u100 100),Z3810⟩,⟨⟨(R u65 Z450 65),(R Z6212 u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1653 u88 88),Z7373,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u49 Z2920 49),(R Z4498 u112 112)⟩,⟨⟨(R u79 Z748 79),Z6628,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,Z7694,Z2029,Z2029⟩,Z3225,(R (R Z4871 u38 38) u102 102)⟩,⟨⟨(R Z1046 u22 22),(R Z6798 u88 88),(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2468,Z3495,(R (R Z5615 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5711 u100 100) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,Z6848,Z1167,Z1167⟩,(R u113 Z2534 113),Z3596⟩,⟨⟨(R u86 Z281 86),Z6025,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1490,(R (R Z7213 u82 82) u88 88),Z1490,Z1490⟩,(R (R Z2777 u22 22) u38 38),Z3880⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z6354 u88 88),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1765,(R Z7503 u88 88),Z1765,Z1765⟩,(R u63 Z3019 63),(R Z4588 u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6736 u74 74),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2107 u42 42),Z7781,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3264,Z5140⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5748 u112 112) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1202,(R Z6894 u74 74),Z1202,Z1202⟩,(R u113 Z2568 113),Z3644⟩,⟨⟨(R u79 Z343 79),(R (R Z6102 u74 74) u82 82),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1532 90),(R Z7262 u82 82),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u127 Z2834 127),Z4142⟩,⟨⟨(R u79 Z660 79),Z6444,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1830,(R Z7523 u88 88),Z1830,Z1830⟩,(R u63 Z3140 63),(R Z4704 u124 124)⟩,⟨⟨(R Z966 u84 84),(R Z6754 u82 82),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2319,Z3320,Z5169⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 (R (R Z1338 u74 74) u82 82) 90),(R (R Z7083 u74 74) u88 88),(R u90 (R (R Z1338 u74 74) u82 82) 90),(R u90 (R (R Z1338 u74 74) u82 82) 90)⟩,(R u113 Z2634 113),Z3758⟩,⟨⟨(R Z400 u88 88),(R Z6182 u82 82),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7314 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2888,(R Z4364 u124 124)⟩,⟨⟨(R Z719 u74 74),Z6564,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1977,(R Z7563 u88 88),Z1977,Z1977⟩,Z3201,Z4838⟩,⟨⟨(R u20 Z984 20),Z6778,(R u20 Z984 20),(R u20 Z984 20)⟩,Z2358,Z3418,(R Z5470 u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5961 u82 82),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1401,(R Z7180 u82 82),Z1401,Z1401⟩,Z2700,Z3829⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z6226 u82 82),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1657 u88 88),Z7392,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u113 Z2940 113),(R Z4516 u100 100)⟩,⟨⟨(R u79 Z754 79),Z6664,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2037,Z7714,Z2037,Z2037⟩,Z3229,(R (R Z4875 u38 38) u102 102)⟩,⟨⟨(R u86 Z1053 86),(R Z6804 u88 88),(R u86 Z1053 86),(R u86 Z1053 86)⟩,Z2478,Z3517,(R (R (R Z5623 u38 38) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5716 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1179 u88 88),Z6855,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2540 113),Z3616⟩,⟨⟨(R Z295 u102 102),(R Z6034 u82 82),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1494,(R Z7231 u82 82),Z1494,Z1494⟩,(R u86 Z2783 86),Z3884⟩,⟨⟨Z618,(R Z6372 u88 88),Z618,Z618⟩,⟨Z1810,(R Z7508 u88 88),Z1810,Z1810⟩,(R u63 Z3035 63),(R (R (R Z4606 u38 38) u102 102) u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6740 u74 74),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2135 u107 107),Z7831,(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R u63 Z3269 63),(R (R (R Z5148 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1262 90),Z6985,(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2573 113),Z3663⟩,⟨⟨Z353,(R (R Z6116 u74 74) u88 88),Z353,Z353⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z7287 u82 82),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,(R u127 Z2846 127),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨Z682,Z6472,Z682,Z682⟩,⟨(R Z1843 u44 44),(R Z7529 u88 88),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u127 Z3154 127),(R Z4724 u124 124)⟩,⟨⟨(R u20 Z972 20),(R Z6760 u82 82),(R u20 Z972 20),(R u20 Z972 20)⟩,Z2331,Z3342,(R Z5192 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1363,(R (R Z7091 u74 74) u88 88),Z1363,Z1363⟩,Z2659,Z3762⟩,⟨⟨(R Z405 u88 88),(R Z6194 u82 82),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7324,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2899,(R Z4448 u107 107)⟩,⟨⟨(R u15 Z727 15),Z6576,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2006,Z7648,Z2006,Z2006⟩,Z3210,(R (R Z4850 u38 38) u102 102)⟩,⟨⟨(R u20 Z988 20),Z6790,(R u20 Z988 20),(R u20 Z988 20)⟩,(R u106 Z2393 106),Z3458,(R (R Z5504 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5966,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z7186 u82 82),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R u113 Z2727 113),Z3847⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),(R Z6238 u88 88),(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7401 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2956 113),(R (R Z4520 u38 38) u102 102)⟩,⟨⟨(R u15 Z761 15),Z6704,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2047,Z7737,Z2047,Z2047⟩,(R u127 Z3249 127),Z5099⟩,⟨⟨(R u86 Z1111 86),Z6829,(R u86 Z1111 86),(R u86 Z1111 86)⟩,(R u49 Z2512 49),Z3536,(R (R Z5654 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17489 ok17489)
