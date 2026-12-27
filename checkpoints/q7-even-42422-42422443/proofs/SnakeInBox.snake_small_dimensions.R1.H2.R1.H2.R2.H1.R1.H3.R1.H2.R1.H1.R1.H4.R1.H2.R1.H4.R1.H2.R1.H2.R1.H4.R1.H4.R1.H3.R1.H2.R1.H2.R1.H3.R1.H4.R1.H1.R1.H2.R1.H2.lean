import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s19486 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94564040146972) (lf 90117) (lf 90117)) (node (lf 33538930286643) (lf 1004417078058942514) (lf 33538930286643) (lf 33538930286643)) (lf 7986815079) (lf 3506473)) (node (node (lf 9887652990688889487364) (lf 9150422825756193669166) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35738222026805) (lf 9127526408) (lf 35738222026805) (lf 35738222026805)) (lf 7584210991) (lf 3514795)) (node (node (lf 5838675991) (lf 8855301948771138011194) (lf 5838675991) (lf 5838675991)) (node (lf 13960265864) (lf 103365233573926) (lf 13960265864) (lf 13960265864)) (lf 8121147479) (lf 963849490866044944)) (node (node (lf 15302230148) (lf 122604942458892) (lf 15302230148) (lf 15302230148)) (node (lf 103367511432038939215151174) (lf 134154378182736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056439) (lf 94560953008152))) (node (node (node (lf 872488965) (lf 6040223772) (lf 872488965) (lf 872488965)) (node (lf 101717107859607) (lf 122609640030276) (lf 101717107859607) (lf 101717107859607)) (lf 7584161895) (lf 3391803)) (node (node (lf 5301985295) (lf 864791188308672564) (lf 5301985295) (lf 5301985295)) (node (lf 12886450348) (lf 747674509863337996) (lf 12886450348) (lf 12886450348)) (lf 62129856946257) (lf 3506545)) (node (node (lf 84628054252200188107210760) (lf 8855401031261475225664) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1941713) (lf 11409227818) (lf 1941713) (lf 1941713)) (lf 66528306077785) (lf 7895981161854204739600)) (node (node (lf 162731479318536) (lf 1004418175557320724) (lf 162731479318536) (lf 162731479318536)) (node (lf 1549304248486510616) (lf 9002857885863061717048) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 8657969249) (lf 94566321848344))) (node (node (node (lf 4765048839) (lf 8322285596) (lf 4765048839) (lf 4765048839)) (node (lf 8120639543) (lf 1044949469739343952) (lf 8120639543) (lf 8120639543)) (lf 16040960235) (lf 3342661)) (node (node (lf 10035172900632860393480) (lf 105559156588596) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 141300197728417) (lf 8560117989505461846028) (lf 141300197728417) (lf 141300197728417)) (lf 1153054011731837136) (lf 3391869)) (node (node (lf 188431) (lf 1080981565830070358) (lf 188431) (lf 188431)) (node (lf 1712209) (lf 103366441533496) (lf 1712209) (lf 1712209)) (lf 1153058410315284712) (lf 819734300642934800)) (node (node (lf 59926403964941) (lf 1004418177033715754) (lf 59926403964941) (lf 59926403964941)) (node (lf 106390194929471083827036192) (lf 909835982286176326) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3178765) (lf 136347495333912))) (node (node (node (lf 79174032212100) (lf 963864884700430380) (lf 79174032212100) (lf 79174032212100)) (node (lf 136352328261814) (lf 6124985639985762959368) (lf 136352328261814) (lf 136352328261814)) (lf 13429734148749317144620) (lf 3178841)) (node (node (lf 10403094675) (lf 131948912263220) (lf 10403094675) (lf 10403094675)) (node (lf 1459221259480481796) (lf 108861583835156) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16846315731) (lf 131948912074804)) (node (node (lf 2214830097) (lf 122604673859592) (lf 2214830097) (lf 2214830097)) (node (lf 12470512453668972421186) (lf 134153036005436) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 68727329366077) (lf 7896071233846752313360)) (node (node (lf 96218744414351) (lf 13959299135) (lf 96218744414351) (lf 96218744414351)) (lf 1089999768121016514) (lf 3408153) (lf 113256140750872)))) (node (node (node (node (lf 155655) (lf 94566321848348) (lf 155655) (lf 155655)) (node (lf 64325524299827) (lf 1004406083345154104) (lf 64325524299827) (lf 64325524299827)) (lf 6912794663) (lf 3309867)) (node (node (lf 11610988683) (lf 8855364992568851546158) (lf 11610988683) (lf 11610988683)) (node (lf 68723570860085) (lf 6936777487219280986120) (lf 68723570860085) (lf 68723570860085)) (lf 16175194347) (lf 3342691)) (node (node (lf 12282159239) (lf 963872583160873018) (lf 12282159239) (lf 12282159239)) (node (lf 58829979639883) (lf 11140792358) (lf 58829979639883) (lf 58829979639883)) (lf 7986798647) (lf 1116971880478343184)) (node (node (lf 56628540137479) (lf 1004393986301149204) (lf 56628540137479) (lf 56628540137479)) (node (lf 135804116164807) (lf 15838576728) (lf 135804116164807) (lf 135804116164807)) (lf 2023647) (lf 6442680344))) (node (node (node (lf 4630618117) (lf 8321925148) (lf 4630618117) (lf 4630618117)) (node (lf 9076653869361651925142) (lf 1004417079401119814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16175145191) (lf 3350935)) (node (node (lf 13892722831) (lf 1080963973643681844) (lf 13892722831) (lf 13892722831)) (node (lf 516143) (lf 103363488743436) (lf 516143) (lf 516143)) (lf 111225898279995991999184976) (lf 3228021)) (node (node (lf 6107144219) (lf 105561438502976) (lf 6107144219) (lf 6107144219)) (node (lf 1695823) (lf 828755794488393770) (lf 1695823) (lf 1695823)) (lf 113643749955258445950943320) (lf 9150359758868735950864)) (node (node (lf 90068884478223274941366282) (lf 12819152934) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12765696389844703002650) (lf 8707908139066776682552) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 17249018049) (lf 963865983540641816))) (node (node (node (lf 11208351879) (lf 9150368781461153497132) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023605) (lf 122609640079442) (lf 66524816023605) (lf 66524816023605)) (lf 16040943819) (lf 3293511)) (node (node (lf 10035389081661512712200) (lf 105561438289972) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1153027620231119008) (lf 1062926485121859596) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7986913395) (lf 3359103)) (node (node (lf 1319063) (lf 1117024657037197408) (lf 1319063) (lf 1319063)) (node (lf 62128917192721) (lf 115461069619256) (lf 62128917192721) (lf 62128917192721)) (lf 1153058410180968632) (lf 963849490866274320)) (node (node (lf 15906218155) (lf 11945893938) (lf 15906218155) (lf 15906218155)) (lf 827427) (lf 3375377) (lf 1116992771199516696))) (node (node (node (lf 2885787659) (lf 1080958476085887020) (lf 2885787659) (lf 2885787659)) (node (lf 94905178124558541550665754) (lf 9002677715489687502856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16175177963) (lf 3359067)) (node (node (lf 1220629) (lf 136347495694388) (lf 1220629) (lf 1220629)) (node (lf 12027664488512300269574) (lf 9932832788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 68727597867123) (lf 105561438289955)) (node (node (lf 4362346521) (lf 1099000913752653832) (lf 4362346521) (lf 4362346521)) (node (lf 16309215443) (lf 15570108484) (lf 16309215443) (lf 16309215443)) (lf 1056891) (lf 9150449830861283524624)) (node (node (lf 1071961176664260750) (lf 1826904) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7047258181) (lf 3391773) (lf 131948912312344)))) (node (node (node (node (lf 1138821) (lf 1080959575597105180) (lf 1138821) (lf 1138821)) (node (lf 64325255864341) (lf 105015709204536) (lf 64325255864341) (lf 64325255864341)) (lf 15638257831) (lf 3506479)) (node (node (lf 1171471) (lf 1080959575597465646) (lf 1171471) (lf 1171471)) (node (lf 68723839311925) (lf 846751501300236296) (lf 68723839311925) (lf 68723839311925)) (lf 16040943823) (lf 3260781)) (node (node (lf 48929945346069) (lf 1116994970491748410) (lf 48929945346069) (lf 48929945346069)) (node (lf 12175328513094792527882) (lf 828753596807315494) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712130775) (lf 79168327090192)) (node (node (lf 100067236438150) (lf 1004400583371014164) (lf 100067236438150) (lf 100067236438150)) (node (lf 1108007568553951382) (lf 134156257230956) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105473) (lf 783720896249823256))) (node (node (node (lf 1122437) (lf 102262903357468) (lf 1122437) (lf 1122437)) (node (lf 35737953558581) (lf 936859779543466058) (lf 35737953558581) (lf 35737953558581)) (lf 16712081641) (lf 3506497)) (node (node (lf 13892706439) (lf 927843783054671924) (lf 13892706439) (lf 13892706439)) (node (lf 1564847) (lf 115458116829196) (lf 1564847) (lf 1564847)) (lf 13577380161132188991568) (lf 3375481)) (node (node (lf 18143888187405) (lf 9150666030031676768320) (lf 18143888187405) (lf 18143888187405)) (node (lf 100949364644900102929432590) (lf 103366038880306) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 113643749955257345633878072) (lf 7084333429808762830864)) (node (node (lf 129204361732267) (lf 1004417077253636134) (lf 129204361732267) (lf 129204361732267)) (node (lf 778331) (lf 1098981670956761148) (lf 778331) (lf 778331)) (lf 3187075) (lf 95665833492504))) (node (node (node (lf 13356032135) (lf 1116987273641361452) (lf 13356032135) (lf 13356032135)) (node (lf 4362543129) (lf 134155384815704) (lf 4362543129) (lf 4362543129)) (lf 15772246187) (lf 3359055)) (node (node (lf 936836693155233928) (lf 1117005965339246644) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 680003) (lf 747678906567671828) (lf 680003) (lf 680003)) (lf 8255332403) (lf 3506559)) (node (node (lf 1269903) (lf 630578720997998600) (lf 1269903) (lf 1269903)) (node (lf 16174948559) (lf 134152767569976) (lf 16174948559) (lf 16174948559)) (lf 8255332443) (lf 1116971880478572560)) (node (node (lf 15906218125) (lf 14966784056) (lf 15906218125) (lf 15906218125)) (lf 106994141370981130044981282) (lf 3490065) (lf 102262903357464))) (node (node (node (lf 11476885643) (lf 1116987273910353964) (lf 11476885643) (lf 11476885643)) (node (lf 103916399583387) (lf 93467615510536) (lf 103916399583387) (lf 103916399583387)) (lf 132507057823917) (lf 3490139)) (node (node (lf 29139004497941) (lf 136347764326452) (lf 29139004497941) (lf 29139004497941)) (node (lf 15503843527) (lf 801722103438393364) (lf 15503843527) (lf 15503843527)) (lf 13724936103172250681396) (lf 79166716444688)) (node (node (lf 6510092321) (lf 76972189843468) (lf 6510092321) (lf 6510092321)) (node (lf 1728661) (lf 129755660517446) (lf 1728661) (lf 1728661)) (lf 1007727) (lf 9150548910053085855760)) (node (node (lf 63225878470707) (lf 15838576703) (lf 63225878470707) (lf 63225878470707)) (lf 15906709733) (lf 3359007) (lf 131949717749784)))) (node (node (node (node (lf 1204359) (lf 102258474123292) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123407757334) (lf 122608834625604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16577781927) (lf 3424567)) (node (node (lf 5301739535) (lf 9150666020136072118318) (lf 5301739535) (lf 5301739535)) (node (lf 68723570745373) (lf 81373255860236) (lf 68723570745373) (lf 68723570745373)) (lf 16040714415) (lf 3285391)) (node (node (lf 48932092846089) (lf 8855365002464456196160) (lf 48932092846089) (lf 48932092846089)) (node (lf 1053955576127045770) (lf 103365502009386) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577781975) (lf 79173158928400)) (node (node (lf 3825524745) (lf 1004411578487455764) (lf 3825524745) (lf 3825524745)) (node (lf 66526426882073) (lf 1098976173398622258) (lf 66526426882073) (lf 66526426882073)) (lf 8658067521) (lf 94564040146968))) (node (node (node (lf 1543577607) (lf 1080969471201902620) (lf 1543577607) (lf 1543577607)) (node (lf 4362543159) (lf 945870277333106768) (lf 4362543159) (lf 4362543159)) (lf 7315742795) (lf 3195205)) (node (node (lf 44531361898509) (lf 1116994970222805044) (lf 44531361898509) (lf 44531361898509)) (node (lf 11806492703664705601568) (lf 134149814779916) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 141303419314385) (lf 3539321)) (node (node (lf 270351) (lf 113256140849230) (lf 270351) (lf 270351)) (node (lf 8191291231262545068174) (lf 11946098738) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303956283625) (lf 783705506442493968)) (node (node (lf 1053944578930204810) (lf 11409023018) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1827023) (lf 129749620555844) (lf 1827023) (lf 1827023)) (lf 3326211) (lf 113254932578328))) (node (node (node (lf 1677860873) (lf 8855301941074556616748) (lf 1677860873) (lf 1677860873)) (node (lf 94300641436780481776877592) (lf 76974940848136) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 68727060930661) (lf 3227987)) (node (node (lf 3422724115) (lf 1080981565829988404) (lf 3422724115) (lf 3422724115)) (node (lf 178127595151426) (lf 97866467393556) (lf 178127595151426) (lf 178127595151426)) (lf 16443662547) (lf 864770297587589136)) (node (node (lf 1826959) (lf 9127583752) (lf 1826959) (lf 1826959)) (node (lf 16174948497) (lf 114361826410556) (lf 16174948497) (lf 16174948497)) (lf 16846250171) (lf 819734305340571664)) (node (node (lf 61026049777679) (lf 1826884) (lf 61026049777679) (lf 61026049777679)) (lf 1876163) (lf 3277077) (lf 1080969471201902616))) (node (node (node (lf 15944059559947) (lf 1116988373152989230) (lf 15944059559947) (lf 15944059559947)) (node (lf 9224227824150620029082) (lf 9127362568) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1957999) (lf 3408225)) (node (node (lf 10182836931262867980292) (lf 1080963973644025910) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 14027382921) (lf 1098959680724205588) (lf 14027382921) (lf 14027382921)) (lf 16712114419) (lf 819734300642705424)) (node (node (lf 417827) (lf 936825694683004940) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 115462680232016) (lf 1761367) (lf 1761367)) (lf 2105595) (lf 1116971880478933008)) (node (node (lf 102266796662930) (lf 16376127604) (lf 102266796662930) (lf 102266796662930)) (lf 1941733) (lf 3375401) (lf 819749693805658140))))) (node (node (node (node (node (lf 155653) (lf 94564442800156) (lf 155653) (lf 155653)) (node (lf 31339638579221) (lf 122607492595762) (lf 31339638579221) (lf 31339638579221)) (lf 7047274567) (lf 3162411)) (node (node (lf 9887652997286160605194) (lf 864786792007073838) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 35738222026781) (lf 127552476479496) (lf 35738222026781) (lf 35738222026781)) (lf 7449927727) (lf 3539297)) (node (node (lf 5838921751) (lf 9150449853951027707962) (lf 5838921751) (lf 5838921751)) (node (lf 15570878600) (lf 11140628518) (lf 15570878600) (lf 15570878600)) (lf 8121147447) (lf 79170877194256)) (node (node (lf 1368103) (lf 1044912086343999500) (lf 1368103) (lf 1368103)) (node (lf 103366625961301253300994070) (lf 127557442535506) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2056431) (lf 95660598853656))) (node (node (node (lf 1409359877) (lf 6442876956) (lf 1409359877) (lf 1409359877)) (node (lf 135802102669479) (lf 14965997636) (lf 135802102669479) (lf 135802102669479)) (lf 7584161893) (lf 3440955)) (node (node (lf 9731956875) (lf 927841584031383604) (lf 9731956875) (lf 9731956875)) (node (lf 532543) (lf 93467883945996) (lf 532543) (lf 532543)) (lf 70926084186217) (lf 3539313)) (node (node (lf 84628054252200188107194376) (lf 963875881695756352) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1712269) (lf 127554758180906) (lf 1712269) (lf 1712269)) (lf 66528306077753) (lf 774698306785083408)) (node (node (lf 162734700691464) (lf 122605479329812) (lf 162734700691464) (lf 162734700691464)) (node (lf 1549304248956297240) (lf 936849882932084792) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 8657969217) (lf 95661001654296))) (node (node (node (lf 10134560903) (lf 1117024657037197340) (lf 10134560903) (lf 10134560903)) (node (lf 66524279136281) (lf 1062963868517261392) (lf 66524279136281) (lf 66524279136281)) (lf 16846266603) (lf 3162439)) (node (node (lf 10035389073414974177288) (lf 105559559241780) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 869299194305118368) (lf 8707709956493916209164) (lf 869299194305118368) (lf 869299194305118368)) (lf 1153054011731804368) (lf 3416479)) (node (node (lf 516111) (lf 9150666042126304673878) (lf 516111) (lf 516111)) (node (lf 62128917192783) (lf 12348588088) (lf 62128917192783) (lf 62128917192783)) (lf 1153058410315284664) (lf 837748699420852240)) (node (node (lf 59927477723149) (lf 122606955724842) (lf 59927477723149) (lf 59927477723149)) (node (lf 843877) (lf 936857580050448454) (lf 843877) (lf 843877)) (lf 3244301) (lf 8321925144))) (node (node (node (lf 1138699) (lf 8855401020266358947884) (lf 1138699) (lf 1138699)) (node (lf 16644571321) (lf 81372987424776) (lf 16644571321) (lf 16644571321)) (lf 13429788193594314407980) (lf 3211609)) (node (node (lf 12013707411) (lf 136347495645236) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 111060607123476) (lf 1630279) (lf 1630279)) (lf 16846315699) (lf 136352529055796)) (node (node (lf 4362346525) (lf 936823495659749384) (lf 4362346525) (lf 4362346525)) (node (lf 12470404365078690807826) (lf 13556596804) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 14020102025499227619436) (lf 864770299332657168)) (node (node (lf 131403384971431) (lf 13959422032) (lf 131403384971431) (lf 131403384971431)) (lf 1876069) (lf 3424537) (lf 1080977167783411736)))) (node (node (node (node (lf 155659) (lf 95661001654300) (lf 155659) (lf 155659)) (node (lf 64324987412501) (lf 122607895085112) (lf 64324987412501) (lf 64324987412501)) (lf 16040927463) (lf 3326251)) (node (node (lf 9731940485) (lf 963865984212058158) (lf 9731940485) (lf 9731940485)) (node (lf 68723570860061) (lf 9002812823478508863496) (lf 68723570860061) (lf 68723570860061)) (lf 16175194343) (lf 3211625)) (node (node (lf 14429642887) (lf 1116994970223067194) (lf 14429642887) (lf 14429642887)) (node (lf 50033081278475) (lf 127554489745446) (lf 50033081278475) (lf 50033081278475)) (lf 7986667575) (lf 79173158895632)) (node (node (lf 88859811120685952352403462) (lf 1004396185324437524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118211661586583) (lf 16375513176) (lf 118211661586583) (lf 118211661586583)) (lf 1958111) (lf 131948911755288))) (node (node (node (lf 4630683653) (lf 1080963973643681820) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651826838) (lf 122608834773062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16712016103) (lf 3408193)) (node (node (lf 11745222795) (lf 1116992771199516724) (lf 11745222795) (lf 11745222795)) (node (lf 1581247) (lf 9395798028) (lf 1581247) (lf 1581247)) (lf 13577312605488510992464) (lf 3277173)) (node (node (lf 6107389979) (lf 1080969471202164800) (lf 6107389979) (lf 6107389979)) (node (lf 44535523139655) (lf 8560118005998136262698) (lf 44535523139655) (lf 44535523139655)) (lf 113643749955258445950943288) (lf 783705503489703952)) (node (node (lf 90068884532266470469812234) (lf 14966636582) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12765696389844702937114) (lf 9003056044246666379320) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 17248952513) (lf 95663954444312))) (node (node (node (lf 13355835527) (lf 927836086473228332) (lf 13355835527) (lf 13355835527)) (node (lf 3825639449) (lf 1062972121699680338) (lf 3825639449) (lf 3825639449)) (lf 16040943787) (lf 3162443)) (node (node (lf 720655664502898824) (lf 963883575726948404) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 565315) (lf 9003074034455920082956) (lf 565315) (lf 565315)) (lf 7852679251) (lf 3383707)) (node (node (lf 1319055) (lf 131949717749856) (lf 1319055) (lf 1319055)) (node (lf 1513271052884099088) (lf 12348751928) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8389615731) (lf 79170877423632)) (node (node (lf 130304812884139) (lf 12819251250) (lf 130304812884139) (lf 130304812884139)) (lf 876647) (lf 3408145) (lf 864793387331960856))) (node (node (node (lf 5033271307) (lf 1116987273641721900) (lf 5033271307) (lf 5033271307)) (node (lf 94905178124558541550600218) (lf 91268592222216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132507057873069) (lf 3391835)) (node (node (lf 15944596496403) (lf 8322285620) (lf 15944596496403) (lf 15944596496403)) (node (lf 12027736546106338197510) (lf 127553281785876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 68727597867109) (lf 1080977167783411747)) (node (node (lf 6509830169) (lf 666609717040283660) (lf 6509830169) (lf 6509830169)) (node (lf 14430134419) (lf 15838576708) (lf 14430134419) (lf 14430134419)) (lf 1056887) (lf 864770301614358544)) (node (node (lf 1071961176664227982) (lf 15570108479) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7852630117) (lf 3473693) (lf 136347495694360)))) (node (node (node (node (lf 1204357) (lf 1116988373152940060) (lf 1204357) (lf 1204357)) (node (lf 64325524299797) (lf 122607895248952) (lf 64325524299797) (lf 64325524299797)) (lf 16040911047) (lf 3162419)) (node (node (lf 1140973579) (lf 1080959575597514798) (lf 1140973579) (lf 1140973579)) (node (lf 68723839311901) (lf 1062924286098440200) (lf 68723839311901) (lf 68723839311901)) (lf 16040943791) (lf 3309933)) (node (node (lf 31337759285257) (lf 7896134310629814681664) (lf 31337759285257) (lf 31337759285257)) (node (lf 12175328519691862294538) (lf 846767995316830246) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16712130743) (lf 864770297587531792)) (node (node (lf 126456052433063) (lf 1004403881905946644) (lf 126456052433063) (lf 126456052433063)) (node (lf 1108007568553853078) (lf 6936804531906789441586) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658067577) (lf 94561490010136))) (node (node (node (lf 1155205) (lf 927847081589604380) (lf 1155205) (lf 1155205)) (node (lf 3825655861) (lf 1004417079669555274) (lf 3825655861) (lf 3825655861)) (lf 1117024664621465828) (lf 3522881)) (node (node (lf 13892968591) (lf 102260621656116) (lf 13892968591) (lf 13892968591)) (node (lf 1581121) (lf 9395961868) (lf 1581121) (lf 1581121)) (lf 132507192107241) (lf 3424633)) (node (node (lf 33537050976269) (lf 1080969472007602240) (lf 33537050976269) (lf 33537050976269)) (node (lf 131405666967755) (lf 11945934898) (lf 131405666967755) (lf 131405666967755)) (lf 136905775554793) (lf 7600842263873569800208)) (node (node (lf 102815948431499) (lf 122606687289382) (lf 102815948431499) (lf 102815948431499)) (node (lf 778327) (lf 9003056046445689634876) (lf 778327) (lf 778327)) (lf 3219847) (lf 100059182432280))) (node (node (node (lf 1122313) (lf 8855256905078282829868) (lf 1122313) (lf 1122313)) (node (lf 8120705081) (lf 1099008066416705644) (lf 8120705081) (lf 8120705081)) (lf 9224444023324234301610) (lf 3457359)) (node (node (lf 936836693155217544) (lf 113258019799092) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1630403) (lf 747678907909849108) (lf 1630403) (lf 1630403)) (lf 7718199347) (lf 3539327)) (node (node (lf 1826971) (lf 1004384089891045384) (lf 1826971) (lf 1826971)) (node (lf 14027448465) (lf 12617023548) (lf 14027448465) (lf 14027448465)) (lf 8255266907) (lf 79173159125008)) (node (node (lf 1062952877763674252) (lf 14966816828) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1892581) (lf 3522833) (lf 927847081589604376))) (node (node (node (lf 13624369291) (lf 864786790262145070) (lf 13624369291) (lf 13624369291)) (node (lf 138001394393259) (lf 97865662087176) (lf 138001394393259) (lf 138001394393259)) (lf 16175177901) (lf 3539291)) (node (node (lf 10182728842672787832836) (lf 8855274924974350483510) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15503909063) (lf 6936804515414115024916) (lf 15503909063) (lf 15503909063)) (lf 13724918087124272316468) (lf 774698303697911824)) (node (node (lf 12953329809) (lf 122604942295052) (lf 12953329809) (lf 12953329809)) (node (lf 16443400341) (lf 134153707094086) (lf 16443400341) (lf 16443400341)) (lf 974959) (lf 963849493416689680)) (node (node (lf 92487031301390908245950482) (lf 15838576735) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 16443580645) (lf 3490079) (lf 136347764326424)))) (node (node (node (node (lf 1204363) (lf 105557411659804) (lf 1204363) (lf 1204363)) (node (lf 101717107957927) (lf 122609103093828) (lf 101717107957927) (lf 101717107957927)) (lf 15503777959) (lf 3506487)) (node (node (lf 3154239499) (lf 1080959576402952238) (lf 3154239499) (lf 3154239499)) (node (lf 106115557187757) (lf 6789068428839538032652) (lf 106115557187757) (lf 106115557187757)) (lf 8855513644349823500462) (lf 3375473)) (node (node (lf 84626873552489231146975240) (lf 9150512907644345892928) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1712331) (lf 11409063978) (lf 1712331) (lf 1712331)) (lf 16577781943) (lf 6420241635954756255760)) (node (node (lf 7046897703) (lf 1004413777510744084) (lf 7046897703) (lf 7046897703)) (node (lf 66526963769369) (lf 846777889579302968) (lf 66526963769369) (lf 66526963769369)) (lf 8658034801) (lf 94564442800152))) (node (node (node (lf 2617319431) (lf 105561438289948) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558553) (lf 1004418179583852624) (lf 35737953558553) (lf 35737953558553)) (lf 7315742763) (lf 3227973)) (node (node (lf 44531361898505) (lf 102262903357492) (lf 44531361898505) (lf 44531361898505)) (node (lf 11806492703664705568800) (lf 8707664920497642422284) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9445818464107210014928) (lf 3187075)) (node (node (lf 516129) (lf 113258019946574) (lf 516129) (lf 516129)) (node (lf 8781650092566125297806) (lf 127555295051826) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303956283577) (lf 8855220860888101011472)) (node (node (lf 1053944579064422538) (lf 12819185706) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12987084341976450662480) (lf 1062977062656868420) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3350935) (lf 117653515960344))) (node (node (node (lf 9739988966106397196292) (lf 927836087681400876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 136902151184567) (lf 6789032397843495747592) (lf 136902151184567) (lf 136902151184567)) (lf 68727060930605) (lf 3277139)) (node (node (lf 5570207763) (lf 1117010363385823284) (lf 5570207763) (lf 5570207763)) (node (lf 178125514752004) (lf 101165002326036) (lf 178125514752004) (lf 178125514752004)) (lf 16443662515) (lf 864770297789153296)) (node (node (lf 8191210140627507527822) (lf 14966390792) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16174948497) (lf 12617187388) (lf 16174948497) (lf 16174948497)) (lf 138004951548090) (lf 837748701971038224)) (node (node (lf 11142328850567594852390) (lf 14966898758) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1925351) (lf 3293461) (lf 1116998268757737496))) (node (node (node (lf 15944059559941) (lf 95665833541678) (lf 15944059559941) (lf 15944059559941)) (node (lf 9224227824150619963546) (lf 111059801817096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7584211051) (lf 3440993)) (node (node (lf 10182836931263069331460) (lf 9150666024534118629430) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 15637995657) (lf 93469628776486) (lf 15637995657) (lf 15637995657)) (lf 16712114405) (lf 837748699420622864)) (node (node (lf 1409156) (lf 1004417075508805644) (lf 1409156) (lf 1409156)) (node (lf 48934106587207) (lf 13959364688) (lf 48934106587207) (lf 48934106587207)) (lf 2105591) (lf 79173159485456)) (node (node (lf 133053122240658) (lf 16375513183) (lf 133053122240658) (lf 133053122240658)) (lf 2007269) (lf 3408169) (lf 864785690750451740))))) (node (node (node (node (node (lf 548869) (lf 1080958476085461020) (lf 548869) (lf 548869)) (node (lf 64325255864371) (lf 1062972119552196658) (lf 64325255864371) (lf 64325255864371)) (lf 7047274535) (lf 3244331)) (node (node (lf 9887652997285959254020) (lf 864786794288775214) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 68723839311931) (lf 129751499767816) (lf 68723839311931) (lf 68723839311931)) (lf 7449731119) (lf 3162467)) (node (node (lf 12282159251) (lf 864793391358541882) (lf 12282159251) (lf 12282159251)) (node (lf 15570960520) (lf 114360350015526) (lf 15570960520) (lf 15570960520)) (lf 7986896983) (lf 79171279847440)) (node (node (lf 3691372583) (lf 1062926485121916940) (lf 3691372583) (lf 3691372583)) (node (lf 103367511432038939215151126) (lf 129756465823826) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056415) (lf 3489890328))) (node (node (node (lf 4630585349) (lf 131948911951900) (lf 4630585349) (lf 4630585349)) (node (lf 7010591510958326464662) (lf 129757338239044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8121098345) (lf 3506491)) (node (node (lf 9731956871) (lf 963870381587218484) (lf 9731956871) (lf 9731956871)) (node (lf 516155) (lf 97865930522636) (lf 516155) (lf 516155)) (lf 62129722695761) (lf 3178869)) (node (node (lf 1946378259) (lf 105559559454784) (lf 1946378259) (lf 1946378259)) (node (lf 1941645) (lf 129753781469226) (lf 1941645) (lf 1941645)) (lf 66528305946681) (lf 774698307187736592)) (node (node (lf 1400875) (lf 1062972117538930708) (lf 1400875) (lf 1400875)) (node (lf 50033349713947) (lf 1044936275599589432) (lf 50033349713947) (lf 50033349713947)) (lf 8657838145) (lf 837765192095219736))) (node (node (node (lf 11208302727) (lf 7600842279266732589100) (lf 11208302727) (lf 11208302727)) (node (lf 4362543157) (lf 1062972121565462608) (lf 4362543157) (lf 4362543157)) (lf 15906726091) (lf 3227975)) (node (node (lf 10035389081661512728588) (lf 1080969471201902644) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1153027620231151800) (lf 76971720081420) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1153054011597586640) (lf 3506557)) (node (node (lf 86441664369572614215221262) (lf 1080981566635507798) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 53331750412305) (lf 108863999754296) (lf 53331750412305) (lf 53331750412305)) (lf 1121531563521933496) (lf 864770297587728400)) (node (node (lf 12684992683) (lf 1062972119015325738) (lf 12684992683) (lf 12684992683)) (node (lf 876645) (lf 1062958370959065158) (lf 876645) (lf 876645)) (lf 3293453) (lf 864791188308672536))) (node (node (node (lf 1006739467) (lf 9150548925446248644652) (lf 1006739467) (lf 1006739467)) (node (lf 1531963) (lf 6936642379230459625480) (lf 1531963) (lf 1531963)) (lf 13429788191944845590572) (lf 3277145)) (node (node (lf 14161191059) (lf 8322236468) (lf 14161191059) (lf 14161191059)) (node (lf 56630687948871) (lf 114359142055956) (lf 56630687948871) (lf 56630687948871)) (lf 16309182643) (lf 105559156588579)) (node (node (lf 6509830173) (lf 1004418174752014344) (lf 6509830173) (lf 6509830173)) (node (lf 12470512451469747699730) (lf 13959299140) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 14020102025499227619388) (lf 864770299735310352)) (node (node (lf 855780147877691534) (lf 14966997074) (lf 855780147877691534) (lf 855780147877691534)) (lf 7315726437) (lf 3490073) (lf 1117005965339246616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963865983540641820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538930286613) (lf 1004411580903374904) (lf 33538930286613) (lf 33538930286613)) (lf 16577798375) (lf 3359023)) (node (node (lf 11611021453) (lf 9150548926545760272430) (lf 11611021453) (lf 11611021453)) (node (lf 35738221977645) (lf 828737102790721544) (lf 35738221977645) (lf 35738221977645)) (lf 16175194319) (lf 3178861)) (node (node (lf 14429905047) (lf 1080966172667281466) (lf 14429905047) (lf 14429905047)) (node (lf 12175328519692063694914) (lf 129753513033766) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16712130803) (lf 774698303697944592)) (node (node (lf 100617059360903) (lf 12819005460) (lf 100617059360903) (lf 100617059360903)) (node (lf 1108007568553951430) (lf 129757942218856) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1827007) (lf 136347495137304))) (node (node (node (lf 9463472261) (lf 864793387331960860) (lf 9463472261) (lf 9463472261)) (node (lf 9076653868811560468630) (lf 1062972120894373958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175145189) (lf 3440961)) (node (node (lf 13892706443) (lf 100063880069172) (lf 13892706443) (lf 13892706443)) (node (lf 1564859) (lf 108861046964236) (lf 1564859) (lf 1564859)) (lf 13577380161132323242064) (lf 3309941)) (node (node (lf 12550627467) (lf 1116998268757999680) (lf 12550627467) (lf 12550627467)) (node (lf 43435743043599) (lf 93464394498090) (lf 43435743043599) (lf 43435743043599)) (lf 113643491687329514818043960) (lf 6715398548333900709904)) (node (node (lf 102816082665643) (lf 1004403883113906214) (lf 102816082665643) (lf 102816082665643)) (node (lf 1826911) (lf 9003074058645175894072) (lf 1826911) (lf 1826911)) (lf 141303889133760) (lf 1080959575597105176))) (node (node (node (lf 11208417415) (lf 94564442865708) (lf 11208417415) (lf 11208417415)) (node (lf 8120639541) (lf 1099000918718709842) (lf 8120639541) (lf 8120639541)) (lf 16846250187) (lf 3244363)) (node (node (lf 936828446616682632) (lf 113256140750900) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 581699) (lf 91269397528596) (lf 581699) (lf 581699)) (lf 7852679219) (lf 3408255)) (node (node (lf 1826977) (lf 1117024657305698416) (lf 1826977) (lf 1826977)) (node (lf 1712335) (lf 127555697705016) (lf 1712335) (lf 1712335)) (lf 8389615707) (lf 79171280076816)) (node (node (lf 12684992653) (lf 14966734898) (lf 12684992653) (lf 12684992653)) (lf 942183) (lf 3440913) (lf 1080966172666970136))) (node (node (node (lf 2885804043) (lf 9150666019036560490540) (lf 2885804043) (lf 2885804043)) (node (lf 103916399648939) (lf 6789149491433807593480) (lf 103916399648939) (lf 103916399648939)) (lf 15906726061) (lf 3440987)) (node (node (lf 29139004465171) (lf 1117024657037197364) (lf 29139004465171) (lf 29139004465171)) (node (lf 12027736550504384708614) (lf 129752305074196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 68727597867061) (lf 136347495694371)) (node (node (lf 4362346513) (lf 1004384090159480844) (lf 4362346513) (lf 4362346513)) (node (lf 1089988771729391762) (lf 16375513156) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1056879) (lf 927820696397660176)) (node (node (lf 1466419) (lf 15570108511) (lf 1466419) (lf 1466419)) (lf 7315693637) (lf 3490077) (lf 8322285592)))) (node (node (node (node (lf 1597573) (lf 95665833492508) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 1099000916973879352) (lf 1499191) (lf 1499191)) (lf 16040911015) (lf 3309875)) (node (node (lf 1140973575) (lf 1116988373153349678) (lf 1140973575) (lf 1140973575)) (node (lf 68723570810925) (lf 1098953083654275080) (lf 68723570810925) (lf 68723570810925)) (lf 16040911055) (lf 3342701)) (node (node (lf 48929945329673) (lf 927847082395025472) (lf 48929945329673) (lf 48929945329673)) (node (lf 15772278987) (lf 97867943788586) (lf 15772278987) (lf 15772278987)) (lf 16577880279) (lf 963849490866077712)) (node (node (lf 126455515504774) (lf 1004406080929234964) (lf 126455515504774) (lf 126455515504774)) (node (lf 66526963769431) (lf 8560118010396182773810) (lf 66526963769431) (lf 66526963769431)) (lf 8658067569) (lf 927836086473162776))) (node (node (node (lf 1220741) (lf 105559156588572) (lf 1220741) (lf 1220741)) (node (lf 31339772813337) (lf 122609103208522) (lf 31339772813337) (lf 31339772813337)) (lf 1925227) (lf 3547567)) (node (node (lf 1187857) (lf 102261024309300) (lf 1187857) (lf 1187857)) (node (lf 11806208975238779568160) (lf 127552744914956) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 132507192074449) (lf 3449251)) (node (node (lf 10478020867438799962132) (lf 1116998269026631744) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 113813078204559) (lf 111062620389426) (lf 113813078204559) (lf 113813078204559)) (lf 136905775554745) (lf 7895990169053459496976)) (node (node (lf 129205167038635) (lf 1062972118746890278) (lf 129205167038635) (lf 129205167038635)) (node (lf 778319) (lf 108857557303364) (lf 778319) (lf 778319)) (lf 3285391) (lf 102258474123288))) (node (node (node (lf 1140924423) (lf 7600923344060025405484) (lf 1140924423) (lf 1140924423)) (node (lf 66524816023577) (lf 5460866824533992112136) (lf 66524816023577) (lf 66524816023577)) (lf 1941613) (lf 3244369)) (node (node (lf 1204243) (lf 117653784674356) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 9002758786880050085908) (lf 1663171) (lf 1663171)) (lf 16577896691) (lf 79168327147536)) (node (node (lf 1237135) (lf 9127321608) (lf 1237135) (lf 1237135)) (node (lf 1974481) (lf 108864268189756) (lf 1974481) (lf 1974481)) (lf 8255135803) (lf 8855256889685120040976)) (node (node (lf 1433647) (lf 1564740) (lf 1433647) (lf 1433647)) (lf 1925349) (lf 3178773) (lf 105559156588568))) (node (node (node (lf 13624500363) (lf 95663954493486) (lf 13624500363) (lf 13624500363)) (node (lf 7010609527555859234970) (lf 101164197019656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 15906676909) (lf 3318163)) (node (node (lf 10182836931263069331474) (lf 9150449851752004452406) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8486466157489704943750) (lf 8560117993903508357140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13724936101522781798452) (lf 783705503086870544)) (node (node (lf 319523) (lf 891789698409218060) (lf 319523) (lf 319523)) (node (lf 2007189) (lf 129755928952906) (lf 2007189) (lf 2007189)) (lf 909375) (lf 1080943082923048976)) (node (node (lf 92487031319405306755432466) (lf 15839518828) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1908965) (lf 3522847) (lf 783720896249823260)))) (node (node (node (node (lf 873778601320824964) (lf 113254932578332) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 101717107957911) (lf 114355585286212) (lf 101717107957911) (lf 101717107957911)) (lf 1908841) (lf 3326265)) (node (node (lf 5301723147) (lf 1116988373421981742) (lf 5301723147) (lf 5301723147)) (node (lf 12886450362) (lf 666609716570521612) (lf 12886450362) (lf 12886450362)) (lf 1974385) (lf 3457393)) (node (node (lf 84628054144109948558278664) (lf 927847084676726848) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1941707) (lf 111062083518506) (lf 1941707) (lf 1941707)) (lf 16577650871) (lf 774698304234946576)) (node (node (lf 7046750217) (lf 936830092729516052) (lf 7046750217) (lf 7046750217)) (node (lf 1549304248956297302) (lf 846777890921480248) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 8658034785) (lf 1080958476085461016))) (node (node (node (lf 4764803079) (lf 1080981565829988380) (lf 4764803079) (lf 4764803079)) (node (lf 66524816023607) (lf 114355585351760) (lf 66524816023607) (lf 66524816023607)) (lf 8255266859) (lf 3260741)) (node (node (lf 18143082815497) (lf 927847081589604404) (lf 18143082815497) (lf 18143082815497)) (node (lf 106115557171361) (lf 828739301813977100) (lf 106115557171361) (lf 106115557171361)) (lf 1153054011731837160) (lf 3219847)) (node (node (lf 221207) (lf 1080977168588996686) (lf 221207) (lf 221207)) (node (lf 8781650092566125265038) (lf 129754318340146) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905641238713) (lf 9150368766067990708240)) (node (node (lf 1417261) (lf 122606955561002) (lf 1417261) (lf 1417261)) (node (lf 12987084341976450662432) (lf 1099005860212703300) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3211529) (lf 6442876952))) (node (node (node (lf 9731907719) (lf 8855364991469339918380) (lf 9731907719) (lf 9731907719)) (node (lf 12886417590) (lf 630578720528236552) (lf 12886417590) (lf 12886417590)) (lf 13429788193594314408036) (lf 3359063)) (node (node (lf 5570453523) (lf 117656066375732) (lf 5570453523) (lf 5570453523)) (node (lf 1459221259480481796) (lf 103364025614356) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577880275) (lf 4496719896)) (node (node (lf 1318945) (lf 1004403881100640264) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 127555966140476) (lf 1728595) (lf 1728595)) (lf 68727732084845) (lf 8855274904083629555728)) (node (node (lf 11142328850567594852366) (lf 13557555274) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1990887) (lf 3326229) (lf 105561438289944))) (node (node (node (lf 24740957921293) (lf 819750796135940142) (lf 24740957921293) (lf 24740957921293)) (node (lf 9224227823600260169882) (lf 114358336749576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7584211047) (lf 3473761)) (node (node (lf 10000416900) (lf 1080963974449463350) (lf 10000416900) (lf 10000416900)) (node (lf 15638077577) (lf 97867675353126) (lf 15638077577) (lf 15638077577)) (lf 136355885498596) (lf 864770297587499024)) (node (node (lf 1867948) (lf 945832893937762316) (lf 1867948) (lf 1867948)) (node (lf 65426915254355) (lf 127557308317776) (lf 65426915254355) (lf 65426915254355)) (lf 2105583) (lf 9150666003643397701648)) (node (node (lf 133053390676114) (lf 16376389748) (lf 133053390676114) (lf 133053390676114)) (lf 1892455) (lf 3424553) (lf 927836086473162780))))) (node (node (node (node (node (lf 90119) (lf 1116987273641295900) (lf 90119) (lf 90119)) (node (lf 33538661834773) (lf 1099000916571226162) (lf 33538661834773) (lf 33538661834773)) (lf 7449927751) (lf 3260715)) (node (node (lf 9887652997286160605188) (lf 927837187193028654) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 33539064504349) (lf 134149546344456) (lf 33539064504349) (lf 33539064504349)) (lf 110620845065368920025317422) (lf 3309923)) (node (node (lf 14429642899) (lf 8855401027962940342330) (lf 14429642899) (lf 14429642899)) (node (lf 1663051) (lf 115459861659686) (lf 1663051) (lf 1663051)) (lf 7986896951) (lf 1080943082922508304)) (node (node (lf 6912598055) (lf 1099000914021089292) (lf 6912598055) (lf 6912598055)) (node (lf 103367511432038939215052822) (lf 15570108504) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2023663) (lf 105557411463192))) (node (node (node (lf 1409392645) (lf 136347495333916) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651925158) (lf 134155384815684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13282196226605860044900) (lf 3522875)) (node (node (lf 11745239183) (lf 100062001020980) (lf 11745239183) (lf 11745239183)) (node (lf 516151) (lf 101164465455116) (lf 516151) (lf 516151)) (lf 70926084186193) (lf 3195253)) (node (node (lf 3959660571) (lf 1080969471202115648) (lf 3959660571) (lf 3959660571)) (node (lf 129756332376204) (lf 134151828045866) (lf 129756332376204) (lf 129756332376204)) (lf 66527500640313) (lf 8855211853688846254096)) (node (node (lf 90067113590792198824411146) (lf 1099000914557960212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12765696389844703002698) (lf 936849883469054008) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 17249018097) (lf 927837185984806936))) (node (node (node (lf 13355786375) (lf 783720899605282860) (lf 13355786375) (lf 13355786375)) (node (lf 35737953542169) (lf 1099000918584492112) (lf 35737953542169) (lf 35737953542169)) (lf 15906726059) (lf 3260743)) (node (node (lf 10035389081661512728584) (lf 1116998268757737524) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1153027620231151776) (lf 891789697939456012) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1990771) (lf 3539325)) (node (node (lf 1319067) (lf 136347495694426) (lf 1319067) (lf 1319067)) (node (lf 62127843434513) (lf 114361557975096) (lf 62127843434513) (lf 62127843434513)) (lf 1153058410315186360) (lf 927820693310439440)) (node (node (lf 11611234445) (lf 1099000916034355242) (lf 11611234445) (lf 11611234445)) (node (lf 942181) (lf 9003074085033454960744) (lf 942181) (lf 942181)) (lf 3326221) (lf 1080963973643681816))) (node (node (node (lf 1812045835) (lf 1080958476085837868) (lf 1812045835) (lf 1812045835)) (node (lf 33539064487979) (lf 8707529810309797806088) (lf 33539064487979) (lf 33539064487979)) (lf 13429788193594314358828) (lf 3293529)) (node (node (lf 14161436819) (lf 131948912312372) (lf 14161436819) (lf 14161436819)) (node (lf 12027736550504854511682) (lf 115458653700116) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2007157) (lf 105559156613184)) (node (node (lf 2214797329) (lf 122604674023432) (lf 2214797329) (lf 2214797329)) (node (lf 12470512453668770955282) (lf 720964) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 14020102025499227553852) (lf 8855301925681393827856)) (node (node (lf 1071961176664260774) (lf 778328) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7852597349) (lf 3375389) (lf 1080981565829988376)))) (node (node (node (node (lf 1106053) (lf 95663954444316) (lf 1106053) (lf 1106053)) (node (lf 64325524332597) (lf 1004418177973239864) (lf 64325524332597) (lf 64325524332597)) (lf 15638257863) (lf 3457327)) (node (node (lf 11610988677) (lf 95663954804782) (lf 11610988677) (lf 11610988677)) (node (lf 35738221977629) (lf 8560117987306438590472) (lf 35738221977629) (lf 35738221977629)) (lf 16175194287) (lf 3244397)) (node (node (lf 13745439023113) (lf 102262903668794) (lf 13745439023113) (lf 13745439023113)) (node (lf 12175256455500754599946) (lf 134151559610406) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130791) (lf 783705503086903312)) (node (node (lf 127005875364007) (lf 14966489108) (lf 127005875364007) (lf 127005875364007)) (node (lf 999917328870719638) (lf 134155988795496) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445859000902036996286) (lf 8321728536))) (node (node (node (lf 10000343173) (lf 1080966172666970140) (lf 10000343173) (lf 10000343173)) (node (lf 1515577) (lf 1099000917913403462) (lf 1515577) (lf 1515577)) (lf 16712016101) (lf 3473729)) (node (node (lf 11745222791) (lf 864793387331960884) (lf 11745222791) (lf 11745222791)) (node (lf 1564855) (lf 114358605185036) (lf 1564855) (lf 1564855)) (lf 13577380161132323209296) (lf 3252619)) (node (node (lf 15944730714125) (lf 105561438552128) (lf 15944730714125) (lf 15944730714125)) (node (lf 100949364644900102929465358) (lf 101167015591986) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 113643749955258445145505848) (lf 6862972500923845558288)) (node (node (lf 96218878664843) (lf 122606687125542) (lf 96218878664843) (lf 96218878664843)) (node (lf 794719) (lf 1044938474623008828) (lf 794719) (lf 794719)) (lf 3162371) (lf 1116988373152940056))) (node (node (node (lf 13355901063) (lf 1080958476085526572) (lf 13355901063) (lf 13355901063)) (node (lf 66524279119897) (lf 129757338239064) (lf 66524279119897) (lf 66524279119897)) (lf 16846250155) (lf 3260747)) (node (node (lf 936836693155233932) (lf 1080977167783411764) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 614467) (lf 6789149498030877360148) (lf 614467) (lf 614467)) (lf 7986896947) (lf 3441023)) (node (node (lf 1269911) (lf 14965997631) (lf 1269911) (lf 1269911)) (node (lf 16174948559) (lf 129754720993336) (lf 16174948559) (lf 16174948559)) (lf 8389615675) (lf 1080943082922737680)) (node (node (lf 15906349229) (lf 12819300408) (lf 15906349229) (lf 15906349229)) (lf 942187) (lf 3457297) (lf 1116994970222805016))) (node (node (node (lf 5033517067) (lf 1080958476891324460) (lf 5033517067) (lf 5033517067)) (node (lf 138001394393267) (lf 6936723444023752441864) (lf 138001394393267) (lf 138001394393267)) (lf 16175177957) (lf 3473755)) (node (node (lf 15944596496389) (lf 131949717749812) (lf 15944596496389) (lf 15944596496389)) (node (lf 14430101703) (lf 134150351650836) (lf 14430101703) (lf 14430101703)) (lf 13724936103172250681444) (lf 136347495694403)) (node (node (lf 6509830161) (lf 14966423564) (lf 6509830161) (lf 6509830161)) (node (lf 2007251) (lf 115462009143366) (lf 2007251) (lf 2007251)) (lf 1007735) (lf 963849491537641488)) (node (node (lf 32439284441139) (lf 15571083368) (lf 32439284441139) (lf 32439284441139)) (lf 7852564549) (lf 3522845) (lf 1117024657037197336)))) (node (node (node (node (lf 1138823) (lf 100059182432284) (lf 1138823) (lf 1138823)) (node (lf 93696104730989123407855638) (lf 1099000917242314812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16577781959) (lf 3359031)) (node (node (lf 3154255887) (lf 95665833902126) (lf 3154255887) (lf 3154255887)) (node (lf 68723570810909) (lf 6124985642184786214924) (lf 68723570810909) (lf 68723570810909)) (lf 16040911023) (lf 3211631)) (node (node (lf 48932092846101) (lf 927847082797678656) (lf 48932092846101) (lf 48932092846101)) (node (lf 13893197963) (lf 101166478721066) (lf 13893197963) (lf 13893197963)) (lf 16577880247) (lf 79171279880208)) (node (node (lf 126456052375686) (lf 122605479165972) (lf 126456052375686) (lf 126456052375686)) (node (lf 53332287348761) (lf 846774592386596914) (lf 53332287348761) (lf 53332287348761)) (lf 8658067553) (lf 963864884028997656))) (node (node (node (lf 1006706695) (lf 105559559241756) (lf 1006706695) (lf 1006706695)) (node (lf 66524279136309) (lf 1099000918181838922) (lf 66524279136309) (lf 66524279136309)) (lf 7449976939) (lf 3178821)) (node (node (lf 9346855575561) (lf 1080966172666970164) (lf 9346855575561) (lf 9346855575561)) (node (lf 96718788228421268288241696) (lf 129751768203276) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 141303419347177) (lf 3506553)) (node (node (lf 10478020867438799962124) (lf 9150548944137946316878) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8781650092566125297862) (lf 114361155321906) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905775456441) (lf 783705506039840784)) (node (node (lf 1053937981860438154) (lf 1099000915765919782) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1827031) (lf 111056580591684) (lf 1827031) (lf 1827031)) (lf 3293443) (lf 105557411659800))) (node (node (node (lf 1677795335) (lf 864785692495446060) (lf 1677795335) (lf 1677795335)) (node (lf 8120639513) (lf 6124949611188743929864) (lf 8120639513) (lf 8120639513)) (lf 68727060930667) (lf 3162451)) (node (node (lf 1543675923) (lf 117654187327540) (lf 1543675923) (lf 1543675923)) (node (lf 1728707) (lf 93468420816916) (lf 1728707) (lf 1728707)) (lf 16846332147) (lf 79169333919760)) (node (node (lf 1826967) (lf 12818907144) (lf 1826967) (lf 1826967)) (node (lf 1712273) (lf 111063291478076) (lf 1712273) (lf 1712273)) (lf 16846315707) (lf 9150404794865009737744)) (node (node (lf 61026049810471) (lf 778308) (lf 61026049810471) (lf 61026049810471)) (lf 1990885) (lf 3195157) (lf 105559559241752))) (node (node (node (lf 1155085) (lf 1080959575597154350) (lf 1155085) (lf 1155085)) (node (lf 9224227824150620029098) (lf 103363220307976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1080994218402152620) (lf 3375457)) (node (node (lf 10182836929063844724740) (lf 963870382258569270) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 15638077639) (lf 846758099712180244) (lf 15638077639) (lf 15638077639)) (lf 13724936103172250566708) (lf 79168327057424)) (node (node (lf 352291) (lf 909804096918732812) (lf 352291) (lf 352291)) (node (lf 16376283284) (lf 134153975529546) (lf 16376283284) (lf 16376283284)) (lf 115457138689183988937637950) (lf 1080943082923098128)) (node (node (lf 133603213631667) (lf 16375513151) (lf 133603213631667) (lf 133603213631667)) (lf 16443613413) (lf 3162407) (lf 94561490010140)))) (node (node (node (node (lf 1089541) (lf 117653515960348) (lf 1089541) (lf 1089541)) (node (lf 135802102669491) (lf 122609505796164) (lf 135802102669491) (lf 135802102669491)) (lf 66528037642343) (lf 3359035)) (node (node (lf 5301723143) (lf 837769590141796404) (lf 5301723143) (lf 5301723143)) (node (lf 12685099180) (lf 91268860657676) (lf 12685099180) (lf 12685099180)) (lf 62129856946281) (lf 3482023)) (node (node (lf 84628054252200188107210772) (lf 963875879816708160) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1663117) (lf 114360618450986) (lf 1663117) (lf 1663117)) (lf 2039929) (lf 7600833256674315042832)) (node (node (lf 7046897673) (lf 1004417076045676564) (lf 7046897673) (lf 7046897673)) (node (lf 1549291054346977304) (lf 8560136028093227171896) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 8658034753) (lf 1116987273641295896))) (node (node (node (lf 2617368583) (lf 131948912312348) (lf 2617368583) (lf 2617368583)) (node (lf 3825655833) (lf 122609505861712) (lf 3825655833) (lf 3825655833)) (lf 7181262891) (lf 3293509)) (node (node (lf 44531361882121) (lf 963875879145439284) (lf 44531361882121) (lf 44531361882121)) (node (lf 141300197728441) (lf 828739303156154380) (lf 141300197728441) (lf 141300197728441)) (lf 1085498367919587536) (lf 3375485)) (node (node (lf 221199) (lf 117654187360342) (lf 221199) (lf 221199)) (node (lf 8781650092016033906830) (lf 134152364916786) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303956185273) (lf 783705508321542160)) (node (node (lf 59927477723179) (lf 1004417077522071594) (lf 59927477723179) (lf 59927477723179)) (node (lf 12987084341976450596896) (lf 1099008059235991620) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326217) (lf 131948911951896))) (node (node (node (lf 9731907717) (lf 9150512896649229615148) (lf 9731907717) (lf 9731907717)) (node (lf 16644513974) (lf 8707493781512778776584) (lf 16644513974) (lf 16644513974)) (lf 110016824881924623630630956) (lf 3424599)) (node (node (lf 10134659219) (lf 6443188276) (lf 10134659219) (lf 10134659219)) (node (lf 1459221259480481796) (lf 9932668948) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577880243) (lf 131948911951907)) (node (node (lf 2214830105) (lf 1004406080123928584) (lf 2214830105) (lf 2214830105)) (node (lf 63228026216531) (lf 129754989428796) (lf 63228026216531) (lf 63228026216531)) (lf 70926889558125) (lf 7600923328666862616592)) (node (node (lf 11142328850567594819598) (lf 14966931530) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1990891) (lf 3375385) (lf 963883575726948376))) (node (node (node (lf 9887580933094851559428) (lf 837765194645454894) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1548349) (lf 115457848393736) (lf 1548349) (lf 1548349)) (lf 7584211023) (lf 3490145)) (node (node (lf 3691192343) (lf 864793389076840506) (lf 3691192343) (lf 3691192343)) (node (lf 15570960582) (lf 101166210285606) (lf 15570960582) (lf 15570960582)) (lf 2023543) (lf 927820693310210064)) (node (node (lf 1867908) (lf 76972190007308) (lf 1867908) (lf 1867908)) (node (lf 48934106587159) (lf 129756331606096) (lf 48934106587159) (lf 48934106587159)) (lf 2105567) (lf 1080943083728535568)) (node (node (lf 1089973376620322962) (lf 122607492431922) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 7449944167) (lf 3457321) (lf 963864884028997660))))))
set_option maxRecDepth 524288 in
private def p19486 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9fc12f8263042a0a6c45c882718e6057c06a85ef824e153c15281350bde179c31a86cb0d8e187c13481f30c261aec35284f30aca165c4744a9580560b82548c0f91517317c1704a6781b6323a532c3f30866295e1ee84fc858f295c4788c6707f60f7426d84d702fe05f4622800f00621f0453382ab18a61d4416282c700b2097c0a3821504f2209c45c828b14c9299e3e088c704c6299c5368acf022a2c42533c197032a08541578c8311720a145cd8af317260b7c4134a5f8d6a17f230cc6b50c31295e52b88f114be299c4638263006a05fc1e9882718e60a4c06a801901c62e840cb8b9309e60854544cbe903e5299e01a817f07a605ec1558c530f82324c3a88059058a0b1c12f8147043603f44138019032a299c45c828b14ed12f624784bc94cf06b413a4a5f94be231c13187c114ce209a534c05914e9299e1498b9b17422bcc0778caa94bf0aac3e08a6714be0b12533c85102f631940be800f00620f4c0ca8a670532209a533cc130ea2016453b4a5f84be086c10a87c10556314c3a88a6f058e01640a3882714be29a454582df1529297e52f8a659522299416f8a8894bf0a2c2b088b904ea07240e38a670266297a657c1910326003c1e9817e94af23c457f8a57006a098c62987510f82016407e801900c229aa656c02b195713cc654c2e1194f18fc3564ca581b2323a52bc7c104c6209c629875100b2295c5808b0d0ac22c3a52bc3f9191605fc0188a5699470e5c4744ca18bb61ab22a4c0450a91327e028841b05e902ae05780ab003932761d785a50779326e09381349933028c0ad4c8d82ca1a0c09a8b138c6a17ba569c17119190f061d783c095432b4c58981331541325e33d86b38d6a1aca64ac4110865324e0228c91805e018216fc2cb005603ac16f81f301a618da647c2cb005603dc62f82de991b0ebc2d283bd1842091a645c03303a2060213cc2ad04f129be018804500c1298621d806907a206a4344860b8c52182a52bca6f14c204cc52b4c8980320182643c045032d321620c84150b1d320e0d6827683e705e40f94c818822064a0efc09703bd09ee156827a98ff114403a81b898fb164c276856483d70ac40f545c18b822afa63dc1e70927125c24983e0979b0dec1d04abf82ee01a40d540cb98d2032a2d8c1c10b612a761828bcd06052a6e54e8119022a2a6a54ecabf02262a7263cc43b02ee01a460581ab0b832f6c2e04c7794ea02fc5534c7595b629d408a8b4a847b08c411e8c75114209544554c758476090c463423d84621f043d9823d0f6d31ce01a80fc98e316542b24c6f960606745b442dd80520b72636c2ad09ae136c13b4c6b82ee01bc0d54c69839a30ea2d8c3ed08760b2c0bb8069005216c231fc6750c7d319e1fd84fc8bb719d42ed4c65806605ea631c25709e531861fb84fc98bf19042eec6290bb90ae620d82b898bb1204154809703b9316e05380ce98b3120422d84ac98af166415b4c55875e16841a483be98a705cc47a4c5185960b761f682dc981701a4605461d87d61872627c0d30ba9313616983b9076e0bd2625c5370a7e163a624c11501ed034e35d8612819b034c0a580cc988f2b7c08a8b66988b00d40bf4c4381ce0db210bc2a7042d16f601282dd00b616f431c4c1d85463072620c02505b9012e169804b01660bd261fc21b057130f61fa81c7187700cc0c0460d8d96183261cc679186f1b0c2f44c358736185a619c5a1075e11fc1988bdf895e2f7c3284c3182e6029c0684c2f855616a412d82c8985b0aac1644c2b82e6034a614c1290755309e24084ae984b12040c281de86770ee4059833a98470ebc0b88c1d077e3086318867f8d0219fa60fc2a7047230760b882ba98371554095826898330ab42ac84890b1d305e2158540982b139407381fa9827029c0b980ca9823082c06c80f8981f102402082ec8b7b1af42de4c0d891e13022a4c051060515162a4857b0a89177e32e86cb0bbd302e01080bf01013026321863685b30b2c16c4c0787a21a3435d8684980b1294601c43908c10b8616582e0980310ec0e0846097ff15841e24bfd85ba1194347c63b0c071abc34745b58b6a1aac27a45b18356180c2d8863705c12fee28e810d0451192e32586bb0c6d2fe61f7802b05c12fde28e810d07212fd60b28145077a17c436586768b97031c36086c30b95176634c85d897e714cc29c858e97e3040428081210a5e2fbe2f286810d6d0d3e1a78bed891a130230bc2a701fe140c10c852f0c2e1b2c35844c587ea05f2233c22108c701340cb43c588ce0f1423144bf897e15f42624beb887211925f3cbe715552fa630986bb0d492f9e0e88b6a8677126419d4be5856207a25ebc3b909320cfa002c00500022f5a5f1c3b90675192633a864897c315dc25786c917bf1b2c34d4bdd8d76192a321c5b10c852f6e35d86028c3b158423245bb8b76187232dc5b50cb52f6620182ea8d1708540cb45b38b661a2a5ebc43906212f562ca84ae97a72aa40e78ab683cb0ac40f245f78d7617da302c6af0c092f460648bcf8cfa173e34f85ce8217041c085801c820b0424082801c91eb0aac16346bf812e031a15cc051032d092630f86cb0d7d091e15182b8846308c4123824f046e1f12123c23111ea08d43ed4231849208c412387c8979b0d3417a4bcb96be12945ae42db85960b6a5e4c171056d) (ReplayFast.packedGroup 6 0x16dc2f94c5787e210ca5e8c34917a23152351c1450d11174e2e986a298930fbc6554c4186e22e4a065c0cb04c530d624684ba98670bbc1c94c2b91c60c1c614c54d0d69302e04c80c6897b00c40bd40cb91e209fc41380cb07c605f40bf81cf053600c425e46cf8b2e0ef2309ca59150a0704538421d956a2e340e08b228197209c0658183057a0aac47887c104be184c10e803102fe0fec0708b67171632b457440e191d203841cb83b711b50b7e1ad84be843b057c47888e90b2e08740be84c510a231941fc80ef860a03bc1a08879077e19f434e86cf06aa23b210ec597042a057c0e6829b1172153c611875100b2256c5318a8105be0e5c10f821d1815308e1ab8c2a81c3057c47880e10ea223a42cb839711b6043428e8a970a9a238a60fc6270d052ff607384e503f9032e11788f104fe032c1f1817d02fe073c14d8031104e12f645c84bd0ea22ff460bc0590f812ff654283ed14f112f65fe82c782ca23a2070c2c7097a23a41b480e09823178c0904c0b952e236a5fec54f024e23a42cb8bf50d8a19fc2f683bf026e0d0403b80cc97eb15941f5856694c305dc5304bf1875e2fd25ecc2cb17f92f261588c7a8b7b0b2c2de46d387322fc2368c02318911b3e2ca8c588c2f090c30b46cd8546308a365c24318691b261a18c328d87070463c41df8552077a360c2a318ad1af61658c408d77070460546b5876230a2357c2cd17b11a7e2d28c1e8d0300ac60846758a1e305a15dc2a30575077615481dc835705dc0d541a982ee06a21dfc3af077d0b9e16682e685db0b341764219854e08620c5c17503150c46167831083b70aa40ed41a782ee069a0fac17903e919c61518bc8856f0a8c15b42b585460ad231ac02b05b50d96168836485d30b3417442eb859a0baa1b0c2d106c10d8e168836287570ec41d5432f876a0cba1d3c3b1074d17c631a85f08c6718d431946278c6a189a2e9c6350ba5051634081448bdb1a042f646298d0219c22e8c6810ba1179634085e4801b18a400645c78c52171a2dfc6290b7d16de33a85b68ccf19d433345c58cea171234ec69f0d39194e34f86528c1f1a7c30745ff8d3e17fa32fc6b50cbd1aae36186c08cd71b0c33546218d861882342c6cb0d0916e636585b88cd31b2c334465d8d961972328c6cb0ca1187e365861e8d331a6435546658d32199232ac6af0ca91936357864c8b871abc2e144878d7a121a331c6bd0cc50f4635d83d08b5f1aec2d746578d76195a2bbc6d30aed1a5e36685768d131b442bb46878d9e15da342c6c90aed121e34b848687a31a141e845f58d120f422f9c68707a105162f981448be317d40a245b98be20512006c5b9001916de2db800c8b5f16bc00645e982ca0ebc1df86790d8617a409381350d82153c2b286770d96187c1058269854a09a2135c2a504d50ea61d883a887030ecc1c0438587660e121c1c3b307050e1e1d9838686630ed4198430f859e0c3a189c2cf06250c36167830c86cf0b441b343bd875e0ef21ddc3af0775320e0b88c9c987f106c61f4c5582de315260ec5a5183931ae21f8c6a98b705cc62d4c4389ca310a5fcc2cb17f1306e1528c1a981f0b346074bfb806a05ea0f3c2b103cd0cfe1dc833e86330b5418c433987720ce219bc3b9066d0cf61dc833c844f0abc113422b855e08aa116c2af045909f6156827c84ef0ab413b4275855a09d21b6c2d706d90e4e1db839287230edc1c84225855e0892114c2af04510bd616982f4871b0edc1c6438f876e0e3a162c2ab05890b0e15582c297ef0b4c64f4be987f2322a5cdc3fb18892e4e1db8bf696230abc5fd46e3899a159225ec05d058e1b8c474839711b61474086836b09792a5e1d78bf707260d7447182ef02520ea44688669068a1b2c54b4af3805e322407e4ad587e613f2371c05f0dc52b4624784c28dc723a437182c7072e236c1b5810d003a04b464c4a978cee0efa536c11f0bfb19ec2f1c6b50bc512f60fe822c8593057c0748371026a2fdc2f488db0d8604042f0811a858f2fdc65188da83d306440cb841503d1037e15c819708220c0a065c2c70196037c15587c1059205cc3a8805915fe29bc53a40df858e032c06f87c104fe23c446382a30b3205a415b862d0d6a17f425e468b86ae033225ecadb169604540d040cb84c6037c3e088f1019621440bd8c65098a05f400f803107f60fe407785ef15a103be25e8c1311da1d4422d80591509032e12f82af042a098c15e87c1038a07340e7882701de319c1fd83dd09aa136c26b817f001e00c4345822d02aa032c3a8805914d51a2e0ca868b192a123c0f481590b1d03be41387c114da2a5c0778ad1961e32ac5814acf83ca02bc0538060952f2b5454b8ad109e600a46544a6d904e097c10a82630f82086c536817f001e00c43458c95082206541aa8c0c8d170c0c345841b032929b641387c10bde1a2c537835718b51a2e609875100b2298c16fca7305be29e22f7c3d307ea15240ca40df8f8209fc47880e9006a05fc0bd83d30c26037c155829b059222e44138c7302ba05cc06a80190ea2018402c8a6d0d1617ba06fc8c704fe0a8c47885990f8205a415b862d0d6a178c309803502f605fc1fa80e901be22ac07f811b00a60c0c15c8afe81bf071406f40e1872e236a06fc2af053a31cc06f80e301c208a42c0827c8c2700d40bd80e90f82)) (q (ReplayFast.packedGroup 6 0x204428c5c70c81209e32082e08f8316dc304412581da04923a8c31d098115b61568cfc89630e241de40cb904e032c463816311e233cc31586ab0c6217b431485990526238c094854d026a15941d480e909ce0dfe1ae837684f718a4094854d028a0dfc1d440cb91d223c425880cb19ca23b42cb8173104e09ec1a0834311a202a42b688510f820a6422d8ccc8963209c3a888f1096223b40b0827b068221e40a588e90f820d142cb88d1091a30ac19e866905de19dc46d8397077921e625888ed0b56032c47a44b1896209ea363c171197112161fd817c836f05ec0be801107aa06da13dc8f1104e32f4065848504f605440a38cbd0ada1b1a163c03107f2060213dc827058e09ec3638cbd01960234242427b904e09ec67888e884f71b1c65e80cb0cee1a0c306863319e6231c62d887904f61216428829916b109ee3638173197a032c2b68c5316b212142bc828b034a09ea67ac66b0cf133a602c80c698bb091c09b85ed0c6122e604c80c484f709ec45c46c78ea2209c3638ce9104e214465e80cb18b933a64768cf511d21f04680867d0b9e33a403b80590191340667888f099d3032c65e8b59155e04cc5728473193212fa363c82701961d4465e86c710a231765ac829911e1310667781ad11ea051c0a58ce88d8f317443c88e90d8e317443c88e900ee33d465e8c550cfa0c7c2e7833b18811b1e65e85a1104e315433b867d0ca219a434e86c711a211fc04c832f095a0c1c22a83268d8f0cec24c80b3060e1b1c47188b90aaa1ad262ec0cb11d233d404b8c5d00ee03142e7867d18a931762d08c5d18a933962d58c528bfb049c2fe4cbd86ae32f22fec28b19c9048e1e085fd024533fe17183308d2b171c34a4cfd8aae09e426fc4df0b1d33ee2d588f499f300d40c04cf78cfe0f0267ac16f11d1317624086770cfa183434e8c5d095a069422a81d299e70a4c2cc824689070a2c2414cbd86aa32f2678c597077d32f647488ed0ea2209c47885a102c20efc33b860d0c3e32f2677c1ad0af215f413d81510d8d33b633e869d0b9e19dc3068097090233ae61381df033a031a669c29319a533a6363858304f532f60658323064232f414c828b10a222e40e981ad034a317443c4cbd819632f442881d3034a317443c81ad1172339e0938ce58a9e09aa671c3c10bfa0482670cbcf0781337e62e8cdd8c1a17222f2c2b70bca0482082c1050455334e0b18c16824b049409a4cbd82ca0d2403e8c55197a19f409f85cf0189142623984be8907153c09382a50b2e05941d786770cf2187c61b86ab04d609a409a81370ace15945fa80690876133406c84610d1a2f6c06983d1035207cc28484830d09305e1a48cb88d8f06b45f242c18ace068e58986c68197068c06582c106aa334a52fc12b0755068e06582a104fe23a44638171198218b452f8341058233743a88473097e107460b81a299bb09fc47488c702e233043168a5f06820b04239808d097e033420e80530345121604880a903ba121446841a3834609443e04cdb808a065266cc19504590e2e1c583be81970b042d580ca99a7334c4634cd78822065266ac1010241333e1718cc7883a014c18145ad87f205f2160c0cb058216b265ac47f065d0b0641388e9019623c40b2859111da0b041df8677198e19a422a845b10a20a6c45c85fb0a9e32d419383070d6a238a65ac3570ea2305c65a42c1819623c416088e90b2223b41a0834906861d4446880a90ada214422d8cce998f09fc6634cbd82ca32f2669c7c104c609445a34cd18b2a331c62a4ccf81521f04413827f199b238c0b281290a9a159c362867f0c520ef41d58397060e236c665c2ef06713326177833d0b0e0e4a2b6c08d019d12c61a488e8895712c42b684aa998f19e433e86ab0d3a159c2b884ac998b168c1234cc38ba218c2660c5a5048d32fe018817e997b315465dcc39026d32e62d28247196f30841df4cb586820d541a688ed11a2315404c80ee99671a742574cb1994e0b62656cca709ed310662080c4995700c46494ca999160f022f2c5e50c61328e23f84ae993f0efc645c67f0d41308e32885c8959f12645f24a978ca20cc2371c411190d17ee0e68c648bf3031c2e984ae8a97173c2f542258a9a0ea2065c0cb044a322c463422581960892264c3bd0717159c1c4c6ab0cf10b2662a80ef979e031a065c7c1045e098c12f82bd019503861aa84be819723a441388f1019605942cb885102fa13140bd8c6507f200c407740cb8196131c63382ab104e23a40b288f10b2e152c13f829b039a071445c82a5024e17e40708c230ea201640d18a8112b61074164839706060ddc46d838b07122a5a070c4c718ce05944788597075e152c02980310342060c0708acf077a2e2c59088790cfe13240eb86888bf3152c2fc85fb0c3e1aac37182689883026446840cb9882231c0658c8b85420a741328c8a985712346158be2993b18fc2f94c8b99161f0264cc03519270fd40bf4c8b84a207340e781c518f72d3c58b8b430b622a9a620c0cb044b089447848ab8d0a19da112c827185a05740a4814b02e623a42cb87c10ea201641d78c41006229bc0bf817b00c20f5c1fa829b038a006402381fd1172079417f8225054a049c43c83411156025c1df80ff0b7219da620ca75150208fc1cb81171156236c6208a6298f3016403e8a5498b3) (ReplayFast.packedGroup 6 0x18ec30186410b8e18dc5ed82cb09a615fc1d6858902ee01a40e0843b06ea0bb455f808117b2347c23083d10a820a94132890b024e0a2c0b0849f0946100409a8b130aed134e1b883e51af20f3c263854b00520b8431b8bdb1382132c2698375140e271c0718abf04ca07f24e0c3e500520b8431d86031af227040e08d23063628ea4e2c371138a2924265837514a1152e1b8854b144127161b883e51af22714516c9bd1b1a28840bb81c108760b44603831b143d27166bc89c305960f940bb843b05ba18dc1e88405080626ca4dac2650b610bb621d817707ca0b2c17086370c760f44301841f08c1005e4f7801707d2289200bc0170052289200bc9ef0626354c4d280171736294a00bc6371aba292c1688d79138a05dc4da83b909960f4421a8319002e18dc32b8643006a05fc1e98c4d145a0bb41bd8a4e9abb00d46ae83d702fd26d61db83b9080a100c4da4d958c82171c6944d5385c228922f3c0e301f90c4e189802913b1152e265854a86270c4c2f389f4952f06f40bd45e79352263a1d2c3a5131d152e1ba8a268627263c18983a586ea27f2189c98f074a0c4c0de8bfa874b10e44ef431393be263c4f783e506e201ac4ec82e11aa6152c31b86410c76129424f805317ba171c30189e506220c4c6a480850c3a0e9404c80bd060604d41718a970bcd152e03583e505c2354c31b86410c7612945ee85c70c06279418883131a92021430e83a5013205842a549b5945a2fdc4da4d93876e0ee42028403131236465fb899885db0f3c1e582ec99c30d1404c816f19c2031a6c7c05900fd36361db83b9080a100c4d7c9af17ee2862515cbf7060526ce1db83b913662fdc5154d5d876e35726c5c3e9104f00a404285c7104d353e22384768d0f070468f885118a1102629486b30d0d0106020840905d524de1cd893699cf23d4131467382d616741de8627992e14ba006c4cd0bba0fbc165820b0d02036427a84f302be04a46a781f503e60ea414580ff0cda19cc30c86270be22eb40068ce694db04040b583970b2e29b41de46d384ae1b4a6c4c0471899361e1f682d88b6b16d431e4d8587de323a6c1c0db1b0335cc07b4d7f86420c126bec265053935ee1f68bd89af30ee46bbc07508a20c626bac4db03f935ce2ec863d05b5027e2ec863d0c69027604e809f0b5d35c61db8c42846330b41184d6f82ca35b66b183be9ad7317c0794d698cc618e262cc0db099631626b3c5a308fe05b41a38cb399660aea6b2c5a1069231546b1cc8b095d1c563b982970e29358601d85bc9abf0d542614cb3996618ba6aec0e506d9356e1cc88d69ab3038c6394d41899a036417086370c8218f406985dd1a81310e16b8c429aaf0fe465f4d55839e16b267cc3f919f1354e21c8d5187da34f26a7c4d10a9e07d23b8c5a70a8d1dbe3b787709a9b10446a343658b4e15042c384ba85db0d9400482ec980f301c6914d4b8a42109a6a4c06b01010c46035843906212afe21d81c1157d351e10d81969a8b086c0fd4d4385ea011c1824d418d3207d4340828b09e931760b18c5c8d23002c0fa44658876119201fc6990d2100360ba806d007e0032627c0d9005603dc62781f29a7734ec34984649a7f10ec2304d3d85c21a3c2304d3b8c7e2fe2635c43b08ca0a2c6354d39855a0abc65e4d378a4613ca69ac11701ed34ce03583109a6318fc16c49a987f23112158c2b11351192632485f285630abc1588cae9a5f2fbc08f4d2d8a46032a695c3df09f934a6034808099ef10ec1e8443f887e0c4230dccf70c35328606c820b18c632843684c6387ce082c63143cd85da0f341b247798cb6191a3b7c39907361dba3b8c7710e120e5c3bc4d27855e0aac12e4c63899a318a692c4310a810b9e20182e69a4712942304c638a4213ca30ac4cd01b2348c0f9861501a6176c3528c6301ed348e11f824101ee32842794d21850622ea68fc069010920a640d8819050a20a268ec5210195346e2018d19807a0bb206ec4d301ba0d9268bc01302fd345626684f29a2700c4688c3fb02fd34361cc8d0c89c70a942a7868489bf138c26f41af8a9e159a055c01d015606ba457c8af105924161a6833a915f241414b88ae871315342cb816519e20a5c1c4432f82de026419783c0814b028c052801c9a1f330c15d4269824e153c13448b982de0d1445c4d0d820214041c24d0b86861e52684c5a918590b0614582c08bd71a742f54cbb99760ef2681c2431a052eb612180ff0a0608625d4cbad175214945e34bad8a42149c5d64d07884a328a671c16b19c534160b581209a0703fc680c59d02d60e6c6714cfd893202cc19e4ceb87de0b8465384ee998305c46604a5f8aaa297a5e7c481012e179c2f5860d0b9e1a74675418d813205841a280c599e22f3c06240af815e06340f545b982de0ebc06385c90b9e16e433e8111078132e624c8cb899cb113c0dc4cd181e2057c09a4ccd8a9a159a567cacf02690cbe19786538ca619f265ec0e303f11596086839287130e242b2438b8b2e0e2a65cc0b303d5310619d8c7f118d142e00c80fc8207040c28586a29847308c063490b8a9e1534485454b818e152c09a4c2b834604da567c5ed0c490b06093854f058204da478c45b06923342476c3e905c123a61838077064d06be0d78be491c709ac1d588db8c521892468c29b1881231e0598ace90f3))) (q (q (ReplayFast.packedGroup 6 0x14744304c6b883636aa13dc3b104f52a760df8c6a90cb37d454e47979bc62eb2360c8650d821e5a704c59d0779381e34782d89b2b00a46ca82e09c0b2e1c2928527171d2a265c48aed171a2cf45448b909bb337645c94e0385de1592656c3ef005632b2700c2530fd510560508c24832710540c94c9f872e248247bc0ff020223da256c5a1193e12b2254c5a109520efa6ffca75169a067457f4dfd83522c9a21fc06f087d37ee1a187fc995b32b41704df9882a06526b6c5a11ad937ce0158c488f0f37cc3c34de38b42358a3c3c7871bc5301e0948c069bef168c15d4b8796962e1c2918b8a9beb0b4c1814df38f0e05a40b187889be302341934def81ce0dda2b3c54f024e159a6dec54d02520ea22b3cdbd0acd307e6ae8c1f0bf9244614089109bdb1dac14b87449bd7164c1cd83bc849f093c1cd8dce849309242fe4de9850e0a2441d490385220a244814135852e04d2467c15f01e2233a041c59d0a020e540414de78b2e194a38cc71905220a4c38847198e320a3c3a94dcb8b0e372c691488d872e2232616c39b0732222a4a0cc2d029208aa467c1ef1b99021e15280868fcf233c4a087e70fd125061cd839912811f9e1ca87e68827104c17a4de586ae3782480c4db03f50a0e14188c512020a1c41c478782e205940b587868037006c0fe483185020a3c14888309bc71f5c0af88369bb7136c6ed4de1811a03326efc1d304f206ea417c80b052621ea141c82f104a0a0c45b482f851e0a044174ddd851e0a4440a4c8b84fa0a72633c4db18cd0eee64583ba9bb715ac1bb4dd9821a15ac1164dd182923742124c249035d021e1d780871b2104d62a6812902692fc60948bf09a5f14040808d2f0a5d375e1ab830091f715f42c38d248c5b05bc1a283c0856f0f741ef849a834703c4147815f056e18b431885e30bda23ea09ac135034631f2686c1490721177e2ef8d0c987730ec0c08dd5806203326e9c229044e04240ca4dcf8b2e03c46e74dd182aa033a6e7c15f077a19ec33c85e3186e23ee47d811e9b9b09a41458127159d372e1778dc29a4712546914dc9900a0a4c4374dc7883a0c126e2c4f907c115ae16b84e507c114c61b48376809f0bd4027822c8a5b14c42b5852c9b870da41c64dc186d22e4a1bfc0e906fd0b7e23782de9b7f177c6824dbd834604d2258c4b1035d36ee2cb8ce29b7316741e04db7821a08b230bc1850c2d36d62be85870a8136ce02c8d02991b32341df4cb786920d0c38f46718b4a32dc338461b8b3a186a1c3c501070d186e0b5861a975b16841e043bb8b420eea30dcbad0736186a666c503048614ba615c55d0d092186086822a8d832184432466b82c60a4c360462b8cd618aa4a4c129185633324a1c0f1023523ee09e81348bd3165c2f4404b97ee012c0f248cf92921fbc1cb89428eaf233c3a7834511cd08de3ab88fb0dee08dc37c48fb8486093c3a047578eae032c11a87088f8f1f1c06588a904861efa3e3c8fb049e08dc3e348fb91f608d43f74db184ae1f622f2c1690bc936be5fe822c9b5b0d5c1824dab80a206526d4c39b0e0d369e48c834512553696116825e9b470e6c43446a38a0603fc3514c838b3a05ac1cd83c08f2f1e6c1ca879690c30e6c1cc886090cb1e7c435839710c909c613881b8915710ec6bd46279906308433840878aaa22aa041c6270781000604380010105327664e8bf89b430d1442e44a98cfa1a742544d9f852221ba6cec02b099a31226cdc4cd03eb03640fa4d9981f2365e00580849b2703640f949a1843626846a3461584221852091c16b024529860e08a609a6f0f9c69b432f868a0cba2f4c2890bd136460b283bc9b1b0fa454a4a8984162a225f5c3ed17d530161f28c04982f05bc60b4c2585523092365c59d0d9506a60e081a884d30a2c1344cf382c633ca6aec16519e10b7616582dc8ce3169433844d381d2134a6adc14702a2033a6a9c3e90d7906a6034843b0351350e1f782e0815b0c5c05683388acb14742b2440b881610342c74653877e194c1984d35950202fc5594d3189be07f2696c3b90152056a691c49107c11b362d286cc99ef02641a3847f0661313623f8d64946f04a451b4c0782ca04d251bc165026d271e51b8d79138d07ce26681f2945b344c51682e3152d2f6626d84fc8d6307145f2465d8cba1ac25e8c3fb162700cc0bf4a8981b213345448c62952f107418149af876e0ee44d74a2d93b60ee41db8bf7135527161088d2c9383036c69a401988060ff420e8019189a276a00cc2cf01d20edc007801902fe0f5c1fd89bf86da0dda4d0c01903f5266e01582e10c6e034c06c81f3175a323a485c355097517ce1db84018802356c3de4401872a0e6c3dd42cf880200cc68884d3134e134c48589ef07ce364c200858b0afe0c7c19283231336265c4d284bb133e0b3c21c84a50be60edc1dc81750dd626241958d908be734c42f9490b876e132c26689a1188626422bbcd4305fd134e20084d306460edc1dc8d4307a63112269c32305fd100600b896e862705bc5e842ed82ee0f9467b401786260c744c789ef002e0f941898d7906e2134c51689ef0626005c26989c505da0f9401482e10c7216cc31e86991af20dd44e3852109de10041e5854b88ae109a200c3e500520b8431d8603006a35e418d89bf152e348a176c9ef002e0f94014831305c2) (ReplayFast.packedGroup 6 0x5940b181610ec932ce0898117150132762d18cb28c5b169c69240ef81320d14077862c89d72f7421f44e989d613a464e4c0781e2301a729c59d1b21394612582570195393e0b780ee99370a2c64d4e4d87460b6e6b482da89530d0c23f84a89c9716a447a42a380b2337213dc2a304f618c46794e498a26150a723c513044d20c632583108cab20c432a46938b2e2fc2002c3ed08721184346869317ba18fc00282e09977165c65d4e458b520b12347c3ed0382118434786bc9c87059c67445f98b3602641a3847f084a17e21ecc223032d00561ec801502fd338e080839719c5063603e818c8af315e447a4e418b36109428c4e379aba17a42414de9834a307a485c5a71215376614581ae97af02cc5eb4db984b60b126d1c25b0a2608a40a48c2e9a430ae465c4831852604e232ac13910623482124c28b04910d2e32a834a991b0594646444382ca0e2a039c0730631110622084430b1d34161cd80ff04863412127c297049d36866dc88f485e70bcc28e8dd88bcb37a4457428388ea11b41f041a38506068c2f247278e4e36844344d2b87aa34aa15fc273057e163a64fc7d9193e24aa567cdb701ce2e4a4a2c14b0afa2f92486c33b18d5241e2c3857d0a8d20f61a485e88f9716a471b42898fba0a243e546539b461e721b5c36b0ca5179641f878b107220f408083970bc9068e48388ef126625144a587f1072e068a483cacf116e241c48687cd072e373a71fc1c5097938ce20b851105e937061f482d89b7f0bd41ed83188987169c47d84c285a70b4c1798dc107c136e60a581ea9b5336a43bb4d0d8af6343267fc1d518d51a4601580d9022e3602133c2670d2206aa04fc02b013e2702651cc6b0572231c5888bf6952300ac5484c87868a1f8a5d3c39504ae04046df83868827123420948ab8732032a371c5611155194e2888390831304a40c4449782ca0efa1adc7b706b6032c131825716960e6c461435b892e1edc1ad88c51186194c3718341190d1b8e1ad88c50f6e125c46186530b4205ac1e0867d0d3a1b8c5d38cff083a0bf467e8ca3117933fe1ad88c50f6e125c46186530dc608bc4604ba7845e0bec460cd130a89194e0b585a10a260e5c45f810d07221594711835d05c6230445e834308fe2324678854d0cee194c334813f07511b8e1ad88c51186168424b818f0f6e014c3718ba708ce321c0b585a10782338c33b81410202194445f8e23117a159423f8cfe8dc7014c1a082f919c615943714ba786b623144618ba7190f0d0c45e8db906751b8e08088be892f060c3db805306b623144508c8705721b8c12e823f01fe106424b8e330196230c2d08e3f19c60d041a18e25117938fe46187b7072e151445f836f071938ce3db88c5084a1b2c461435b86b6032c46187b715a30e6c12b826316950d6e1ad85a708622b4270acdc51c2936e64648307118236e433b86691852206a6dcc8c90b2e0ef40b587b6951705bc6dc40f5951603d26dbc51d1b6d386e17783531c49330e5c88ab903822c9a416ce3317ed191e70d86469053065c640804917c9030e66180c283e7049c1458136831305946728cf5075104e641488311bd220b2064c0d302ea133406c83d10b5e06240f940c3818604e40644e3d854e03fc2f8456389d611642b14c238132308c67b43ab877e33d41d54e3b869a383a71cc5ab0589304e6328c1299bb061404b848103be33740634e3784b6144c2a34d638b4230741a48d62978f0fb41f483ef178d36c61298db09c6b0f6c1ea84329c672e4c15c48618aca31ac4304e31804e04cc0424e2f82d205b43824e2d82ee01a42d74e2b833a03ea01fc4f3007e118243cc8790d79346e1bd8d1a9c531be437d81ef0ded389e288838c9b8b13ec6e242d785ae0ed41d883af12710b5e71482d70682389a714c3b3075e0ec449f4e2786de279a711c5111865279e17789e685ab0b547134e118afa15ec70842d7876a0ec41d983af06820b5c49f89391c46279e1c7838d02aa161c19e42d7875e0ec41da8939076624fc16b89e70682388c6e5833d02aa0e4c61985870a2a0cdc713c31507c13896054833c881b103428a83e09c470ed41d883b3075e24fc17789389a6f084469b4bff83862ffa70fc2ef0601279e4eb89fb13ce387a710ce2105c1279e1f189e707660ebc29082d91c4335a41ce430f876a0ec4187497d86e225f270fc3f513d9387602382fe86c30ec41d984cb06c10c361da83b108720c32173c3b507660b9a70dc665073d0c3e035830e86c70ec41d980db06c50ba601e82e899cb16841df445f8ac20fac22f4cdb997e0f4c66d46d386920d1c466467182e219c228cc16700b21b4a1c9c519072509ce1398ce491b7236c2fe4acf824e2b3c2fe44dd89c213742c74e19838a1312509c411032d195632a863a89af135c26a858e9423058414c807d026d242e218890a8a1f284c508815a8a1b143c28683e09c2f14041cc852e9c2b14442a04e138a2238461778c3302aa0cf2687c16d00b2343c063438782020e641c34c1d8b423072707c2ef19f930760b783490781095612a8c1c9c1b14441c9494982c20a6403e89489b5f04342b28b9318d636ba705c263162116062bc85810a8137d65e58b588b07160c2bc84c081f728b44f740f581f6000c07a4d6f8b4235ba6f1c5a10b2e24ca6e1c5151b8536ae0128d4290c3)) (q (ReplayFast.packedGroup 6 0x3742bf83c3135e28640ba8d89008e36041fe867513de0f9c29086ef09e6251c35286a707a216cc1848d4b1436129418e8a24878700fc1958a1b1af20c744de8a25076e03741b38a270fbe05dc1f5843b08020b9616684f30d4a1ab41e8866705ca0e7201fc367144e1f7c04f80dd0afe16241e1851f0a820bec17e8a19143e0f241a1832b143635e418e831f137a28944b981c107d610ec01f43c981ba0edc1dc87b9072e232a1e1c09f07860bec17e83c91431143e06e83b70772232a1e4ca1f0b1615fc1db83c906860cac3f3875114350f261db83b90cc10f0e1b38a2701ba34744f740fd8a4203f21b3cd13013d0c2e06e83b71cb5055e0948c8c82a70c84180414d8602103c21940fb87ae10ca04fc30b01f6027c1db815302b2055c0a6850f01ba100204fc9e90616027c29289fc8617162407d857f013e150c07ec0dd0195027e1b780fb01ba0dd407e895d12a625844b2809f12cd03f61ba8e6706de03ec06e815902ae05340a980fd141e282c2878993126e360a07ec36f13ca066407d83751cce16342eb82d101ba268c07e89b301b6323c01e80f707920f1c1e183ed0baa293c32186570b5e0c741758367061628d22ebc3750b1a03741db83b90232175c4c48bf713320dec3dd45d781ba027a2c6c37501ba265c51181131382175c3318199135e17cc5e6450b89960bb207dc0fb076e0ee42858a2b1355142e07d850a89a70fbc652436d81b204cc07c40fb87ea05fc007801309a6162c0ac80fb03d60db44ad8c670b19256e1b681570b12292c1bb436d8a3e14f473383b706ee0db426380dd1ae503ee0a6815907ea05fc00784c509a6162c2bf841119ae2f9470c81b111ea0f8426382630a7a147c06e89fd131e37cc4ec40dd876e03744e68c4309a603ea115cc4306ed03ee1bb822b12b62f6407d495b81ba273207dcd1301f6142e51089ee874b071c632422b8456274206ec0dd0412081c1d240dd8456142c10580dd1412285c689895f12b638ac4f7495b8a7a15fc0a68ce681bb142c10581ed045605640ab814d02a616244ad8229142a0fec4b489ef0a1e03744d6896d14250376115836f141e262c06e8a0c93170fec6c0896d801e05fa4b4c22b041628541b78a0f02b2055c0a68153145a25a450680dd0a1d25a61fd8a2d083a08ac2bf85890a8e13f41ee8d89033a25724adc50b0416256c68989fc92b7142c4ad89ef12d2288407d4969841627f24adc20b03da162c0ac83f51c3205fc5f2800f13fa16360ab85890a7a13f412f83dd19b116163828701072a1c22285c4d3131d08c6007850a845708ac11883f5195616342c5858502b215fc4ad8375131e08344e98969190a269c0be4969833226aa358c3f5162508ae11883f5188a1ac41188cab045606644b4422b84620fd40bf8033002626dc117858902ae1ac40c1822b042208141078997132225b44ca81f9038a073c132898b0b6226924dbc4c504611ac611884c504621ac4108820f19320fd42c581591312265420889a7838a05fc5f2800f03291ac611883f50b1605644db8c990822269c0bf820d001e285c358819484630b3c108823101f627f2118c22f0b12055c0c1822b0afe05342a38230994b082c6524e6b80b20002733ce67005600944a94e67932e008c4b04d81876e0ee43bc49ff805636023bcc40f05e903761bd8e670ef2037207ec15902ae05340a989fe805f00bc07e4e69801e065a6b9c9fd18922762269cc9909a5352e00c8d4a81eb00ac07a40f9805635cc07c4e6786f6303a6d2c0bf10f1292e6b88da4940b0edc5028c431495399627a83cf0c3928860ce895a93ff143c4b38113134524de08a811712b90f3601e83cc8fbf132c2668a211ae227fa237c46908de0f82330c6610fca0e543ef4661872e24da1e6c37b022a036c1cf86610c86195c1e64267899a0fac2b0843b09ea1a945ed80d304cd145628a8107071d2f661f9853d17b1031603e80c499a304a46684e638b4212ba508cc37142139861f884769cbf10bc21583e09ad710c46b54c858306321420880fa9cbb04a40b283aa85930d240b782c88a2b0e342b2851503f5192632482ea86cf036c1b34e2f8a9a1a1433b86ce9a2f1044717428387f6345c6ba4015802a0a0a70ac0151c29371600a8dc4881b0054206450d802a1432082c0150209372e00a8dca9a47005469140ab802a02aa052c0150149124e00a8492979300545e4410b802a042a00ec01500390f8600a83e09cb710040654e2f802a2fcc2278dc4986b169c61a45bd87da16f2258c1650961376e1eb8dda9977059465d48c984a6232232ac2b30ca936e62d48db8981b16ac6064df782e238ba6f1c16d1bed26762d28de285af0b5c4ce49e385ae278a50ec2d71439258e16b896294830b5c520497985ae25e2521c2d7148528c616b8a3094730b5c51c4a3d85ae28f2006c3b100191a8e15386a28acf0a2c2b344b18b2e12c26edc3dd1bb538161178e049b9f0a5c6e74deb82be37aa025c8c7009539660548be28d97061421286ca9caf109425740ef82de01640774e55883a12ba70bc16904a23272687c2511a1d30d62188c348af309d40a3857904ed232621288c89ad718b42a2851304b9185601583ef0c2923260b8834308fe327232ece170cba0e1a2a5c175080a152c1e848af805635ac17045e5915e179414588c89a4b) (q (ReplayFast.packedGroup 6 0x1ab6157851306cd18fe6908cfc8c2b18fc5b48b8f15d6185459d469583621a5231fc19b15fa2c0c5668615161d0ff670e806086db344c37786eb06da14441fe86ad09ee34542b08b3c87fb18fc16c8aab15be04cc1fe436d95722bbc59f836d16d91d465ad81c3156503ee1ee80fa8d53170c35446ef96a62d8456e8d9d166111de1eb84768d4b1a945ac46eb8dd62d72376ce05170e2d342908b508dd72ad4575813316d22cec5c783ad15d51ad6691833c83d7124c0f546a79556009c56f46a5955e2b9409986a4815f02bc05546a596ca2cdc5c083ad15c91a560c783e08d1f004c644468798d6106c02546538ca621b2163c355058d1a065ad8b8b04262ba233ac25b128103761f280dc84cf082413343ad80560eb2339c0290d0d0dae1ef8dda84db05943674107820e0daa00dc26d07ae07141ea801b0371152e1f2854a82070ecc0814671804a21e2335c43b0d1d199e2cd8d0685e70bcc2b245638b36158a331c3531c3d0b1e33182c708e6198e65584be8bcb19542f281388be70c6419345df8bbe17cc14882931045198633087d70496230a330c24504a21ef232bc25304a21eba2c6c58d04a2095c49645f391860a5c41b45df908224bc14788ea8baf0cac1c84359838a322a16fc35905bd14266a4869518050d66655850885bf0d6416f450986b2142216fcde105bd142628482de8bab33d435a44b1851612c22b6c48b0ad90b3e15784b708d211bc28282cf0459130e21884c2814b0abc052446187da381c23044c98b2e13222e2ce510b8a091412687da8b8b032c12b82530f6d170618f8b1c8b1f0e6c339458d9c021f5a2c5cb5d14ee0674580451187d20f945b5450f962e2d3c0e08aa684e31444287407180e209c22c4c5050459155e2ac85571cbd14be3d58c2d1129148e2cd852e84fb09f42ab852286170fcc18584fc8b0b0c2c19583768a770fd46344393881e0e4a04fc2ad007e027c29d457f86ce11da2b7c7e901e220fa2b6c4891b8a23ea00cc01903210af6024819684430af411044bb82f605f400784ba8a2b305428a45358a6a24ba29dc55707c1090e3de8243114d14d63ee8397124514b66208bf68a4715641f0451b908601f43be45119536295408b8a5c8a1f2a6c52d45058a36145c1f044e98ede161226fc44d007d137629a853b007d135e26b84dd176614945d744dd8a46149c5d844d797422e7c2908b9c89770f4c0cb43d988320f621a5c34b1aa511761698bf682b70fc421485ab0966056a067c173019d0ea63b8854507ee14320adc15b07c10e0e071801c85bf0d6461d83f505bd0e0633d86770cbe19a41c083830ade0ea2220c54d0d9e19ec33b865f0cd20e0c1d4c13d0751109e2e08d28881706d422944018af6161c26043fd804e176c2e28d9887930b341688b6e802f371400b41fb859e07ea12acc8318420952026c26d17f90066026804900310f0e1a1870481cf039c2728d44877300946d243b78416364a1d6c68118be350a15fc39b0b3a33345f78d0484430aac1118221057e01c400c4385884a095c296412d8a22151a052c51d021a36bc567801d014a04b400c400d801a345a1b3c00d08810afe00682be865b0034698432b801a1372185c00d09ad0b96006840a859f003426f415b801a15b2090c00d189503f60068bf2813f003460c403f801a163a00cc00d02b5005e28685428007002c0018080801b005c1678017007e00ac4f783e911da18ec30180fd060e35e418e831f001a139c00c400d807e0fa4006809f02420b9406e8d1314a50b9604f8d13130d048604f8d13138d03762528c0080330dfc00c84250a42293c4e18c011301006607e831d001a00fc01589ef11da18e42d983e9003203742138df3094a133450240fd93be03f404f80310b1615fc0068341097600fc01589ef11da18ec30186390b660fa400c82cb077227d42528c050872117421381bd03020f4c1fd8d8913fa276c274832b0dd503f601f802b13de23b432085c7013e277c5f482c712de06f40e7806b1c62274a00bccab013d003607e809f147e0bf40068a49002e344c1bf4017802e0c8c4c0400d813e03f451f82fd13de253c01f805301ba0edc1ae836f06e235c452889a3140600ac6c682e5099a18dc320863d1be6034c2ee86990a4600346c986811a0603fc0af893f0bbe0482172c03f06de35c452884d3140505661af8505070903f604f80fd05fa0b940ac837b14760b940ac803f01ba0dbc1b88d71148e28044cf84cd09a60e646f940fd93de0b940ac837b007e027c1678d8d0c821774689803f059e00ac4f780dd0afe16242a080fd149a35c450380d9115603da172c2e5013e0c2c6c483d3197d0c2e4f7809f01ba15fc2c48d130a82347451742e5813e0bec51482fd013d056628782e513be0b8c0ac831b05fd056628782e5013e056402282fd007e143c1728a3313620c7418f8c0f148a25ec321863705b901160228cd682b3162c0ac8be51af2277a172c2e506150c26149867085cb0cb4172809f01ba15fc1db83ad0b12235c3dd816b103e23740948d5d0d0618cc71e88a5061232ac2a3430981ba0edc117825b0cd622fa172c0dd076e235201fca23007e03741dc88cd007e0d9c51387df013e03742bf85890786287c17e82f913de150450c83e70a421bb4172894706120c6c50d43c3807e0d9c51387df013e) (ReplayFast.packedGroup 6 0x309a224c16f19d90a1e14b82870891147641288ef051622da067c51d019d03160b780c48a3b11cc0c641578b4a055a274c59d0a5112765548b59017e29da071c0e30659123e2d38d5e88c3200c38683450ff9114e54c80bf15c910365768ad703822a62200c7191bda1c4a1c9c0291aa10b4e01480e188763542030c16f02ca1bc2016c0610059033e06780e0847b391c02f423387260f8420685d6836329e40cc8b02819f10c41aa80cf1696171460684d70aed033e0c681b105be033c2e280cb1c7216ac14d8e510fe61f3c3f5878d0bd20d045f6823283630d5411e830118d60b7c0d884e917ee0cec18f851c836310b40c6830118d6303424782b90b0612740de838d05a6382c5fe8435036209942298b4f08c22e8c5468b290d862af211ec401085210b424e818d037a2d3c6228c93001e004401983011686118421a83e106d6089c29a8413047914d670f85f2823331d408c85348b7b0d341934591890609b22bbcb4b0adf2a040cc8b088a6b2d2c6598ae88a5b1e6c685879c8a3b31dc5a3423d898216ac11e8aff154e29d45a18b4718ea2d3c01d80bf0b79146e208882884671c2411987ea89ef0ae418144f18a92106c43242db85b60e8208cc119022e298a26fcdd319011376012805a88a70c7c22940fd9cbe112c22780fc88c7159423144d798d60c02226c05902ce17e220cc52d18d50e3e27b83c709e10a564868bf684e3116c2ca894884670d143f240cf8b8a16ac2168429049a033c72d88610a3a2e4c588848f013e2ff20c6c23306aa0632119c4c50609063620c818d08a213145a58303060a1b0432982e305de0d046d6827104661e4a138c271073610943928059151d09c6435885f0e5221c40b5847f0132379a119c7990f421e7c3cd84ed07121e020c6c419031a032c242838e831b1064119818d1ca209343f7418d846610645a587e718ca13145fd830305de36b413887e90fc61c1c3f8818d0f1509c6138851b073636a42b78c79107d08ce20c844d0b8a394412682330fd61f240bd817d098a003c1e98303060a135c38482950fe5135e609835310c20bd214ac29511e111365a584dd18ca12140be84c517f611341fc842517522e945608bab15ea134c0e181c1172a135c00d8b2a889b05f41fc8419089a1fca26ecbfb18e911be237890a84730d34709405f80be13743db82390f651376128823f114111de3c980590e39118e15c84631c19106624284c50a890e3e26286ec871b2e4c15c838d071e106423144519ca21e7c1268792889b116c5a740619ca2093403044498fa2243c1cb890887fb0f7c23b42fb85f60ff43bd834712750ff61a183490ed90b5617882d4803b32ac00e436d80561b8a1adc3c30692321a19ac3d314ad00b606780ca803b12f400e808d00590c6621d84a508c10bee3bf894b068a24f2163cadd16c2082c598424195ca084c5c0402d803a0c8c00e802d07f9068e46f88eb104622d409488db044906863e18785183e1ed209cc4dd1b89033e12b8240816b1d3437b83970e91029647387bf072e2362021caeb171e082c59d401d803a0d5c347802f1a26010a030c2330f91010e00e80a505f20bf43478377182a00c465f8a6f00c20f5c02189bf1c1a097c37680cb0c2a02ae56d8b5104162cba052cd13003a0be42b2868f137e0f5c65f40a38ce62c5a02fc24b048a08cc3e2405d889211340908e34803b32ac02e86ef016a00745be8b6516fe0fb45578b7b097a344c0de8b810a42017a031c53d14c9017e6898b8100520b84320863d0c76171c34c86031a522c7c71f8b590c3a15841e784ee802f10ac00b401d803a017c09c86ee80bf355c377801d019e028c055401d8dde017c00e80a500ba1bbc03180a91ba2332400e82c70b8a2d2c5a787e7094a32ac5a640638dde007402f8063014b324c46040638dde00743b785c516862a9c0148d57169e314432085c70ee22d0c5538029016a02046948063162e11442f9405d863a1dba00ec76f003a1bbc05285a902e6033c05182ab1ba2356c696805d034614dc0d041a385fe38cc0d0c31901f7112426f40a5803a0aac3b782c7014a0bec71a80fb1ab637440b980cf1a5a028c18c40fb858e097c2b280fb0d1e2bcc56a89be827302a406740ab997e0f542f940a585fe1dbc052801d066a033c37740a5803a0bfc12f876f008e1bbc02f8c5b02e6033c63580a3014a36fa00eccab003901d65708b7304262d5200ec26304ba144c157822f058e014c3778d5b1ba2017c25e8d57197e344c1e985810a82164400e80e906e22e4c2bb8d2d02ba179c11683590306336c0e98cef034206940d18601179619fc2ef81390caa0ef429a829706b50076131825d0a26344c65f83d707c6355c25e81bd0dde374402f80b505fe011c3b780ab045a109c37f801d03fa018c03a826506d9109e353802b00522a621b6c36d05c22aac5b58b1b0876109a1b6c6410c76171c3018081156a2adc55184a51a7d02ae131825d0a26344c2a085911b6a160425e81bd1aae356c02382150a3e08bc16380530306336c61f81a101560d6454485ff0f0e0db437586810c5e129415d8107193d1b4e3ab86d30e8e0d0c3a6477d8fa60e5c4894771837a12f23b7c6ef097a355c6f846ff81c637ba1e1c70707861bfa33ac5a90a2619d2377c03119260ff226ec44f08961372120c2410f65))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c23c818d045e36b43318dd7083a1ff41718c9d0d921fec0508c310fe90cce0b585a10692307408fc67d0b9e01646768c0b0fea12643fe40ef85be1c342ce80ee8117022c1998dd4823b200c2098801062a0d041d488050b420d243868e251c361e0417182f10ffe05ac1cb8101077a19ec1c085e30cbe0d741c388071b8a0ddc074811f023a08bc029818c8827200c1a08e590e1a0d2440283a98f020b7c2308803068212341d487ff0472383c1778e03100e1fd417f87f90b3a0e6c20e861687530b7c38683a905fe107421888070b3a14621d4c48d05be1c3417182f10caa201c237890b08620f7c03783a881a30d5c00e80d087fb007434543f7887606aa11ec23d0b890fc62178e14829f082c6cd4019857200640a78e0c87b7372442c436985be14b213acd7704e90d9e1058b1486cb0fac1f28b8e86b30d641504325992e148a179caeb0af2298a0dfcb23171e2cec0df8b8c83ff07fc54242cf978e0b3c5de83eb17750b3e1f283e7177d0ac61f58d3a855b1b0c065429f87de16d2144c3e70a4213ba133c49f1855087e5b58b91167a0eb457640e395fa2c3458781bf15f5027e158806f06aa0ab41448047053e303402285ab1a7210b4214825f043e027c24482f3003a099c180409f813e038a133c5ab04ce1302158c29f05120d540378047055a303402285ab003a130412f810906010ab62188364808b011426b428985120a7e6b58262851301bc2d5835506ee12fc26184c117da1224245842d07c215ac1b4825f003a0c045fb8108846706745c7422d8b2e0f02111c4831bd507fe5388a77150e06fc53941fb8aca14520fbca991572082c552415b83ee369c1a4858282a70c940fd406f803a054c0ad853d0a6e14fc21883f1002a39841fe857f1a9e111435682ad056227540ba82cb13f2255c4dd89dd007636ac012806f0c6e16bc06a81ff1396036467c898c82b70c841114153803a056c0a94223803a0c12084c5871b6e08b4084841282b700741ed83f1085212dc259825f02b608cc08682ce82b7056c00a83db09660fc425b842904be11a4282809f053d056e12f826307b612cc21483f119f60524167826307b633ec0a384b7002a12cc144822302b61064180423387e2060c2338223056208ca111c1830562111c1b382230a350f6e144830485330a64264428986aa1a920e4c19d160d065652c819d153d063e46e839711d5053623580ca802b073c00a402d965e2d041038ada802b05340e581c91a260fdc00a8681031e05fc007802d08da37120c7c5c5051211c2016c3dd1792063c06f4015829a0fdc0bf800f1a2607240e5847307b6065400a84db0a2e31b4016805f08e317945a0402d9c8a29940168dfe87b70f6c1ee83351cbe35fa0e5c4730395013e5c9804e829b11cc0a6446b8e9a0e543a442678462104a0a6c26708ea355c0a6426784ce11c4235850d0c59099e0de8267085600540e58e450392355c5f483f106420c0464c853106d6012c28b805f0a69099e0e58544802f143400b8546837f06fc13340c984160322166c3b11c5d09ee166864882070a9c081416382c609ea23dc47b08fa0f42352c01d02a50536190814c8d030b144a282c28c5f1c9c65b8725068e216a30ac0590e9d14d65a18aa7162e29d45a88535168d01860b580608a2f0f7428b8dd28baf124c5f2404785fe0c140238c90829b0534182420d841a175a2fccb4116a20824597420d8bf22bbc1068b608bf3083c1088adc8baf2d045a8821315b5169e24087a68ab7156c5594579833a2b3219fc2b917ae0cfa058c33b18d602c22b3cd2317c5156e08a8a588aaf2d742908b608953004c24dcd4507ba351a192c2ad03f107de0fb8766839700740e542e5950e082453941e9988e29e20e5c3251bca072c1558d7f083a11540a9851f0a7a14fc29b825b06ce32640e481cf19260ddc47a8321001e007c60a815d0292052c0f4857903ca156c1728121002a126c61984c70952127435285d7017e01645f38ab90b4e3122254c4a90e9a1ddc38b877b0e0a1d6c2ca80f10acd12a61bb8c150bf212a42ab82c68bf31a0429745a78c5e0a5c30a45578aae0e5c38a45578e160a5c37844a98e9a1d3c38880b502ca370c17784a90e8d054e6bf8c57081e054a297c74d0ea61c44258874284fb14bc13e85f90f5d09f62978c2d111907de2d38764839735fc131855703961bac1f8825d0a7e1ab429b842b1cbe09f40fb829c84fb08b40a7827d0539155e6bf825d04c614fc35685370a7a1bac64c8c93003e147c72f84c706d6155c16386e28aaf08b40a785e504f3155c13c46eb9afe098c29f825d0d5a0fc40e48c93001e335c463845d02a51b8e5b08c4916a51b0e1ca88d88d4f003c649465580b22e9a317c78906921e2a30ac7ed06921fc2300c8230e220d2441245ff8bfe2ec457c8207173117fe2ff821304162e5a2ffcaf104122bda2fcc39507361ea219bc8511aa502c619c8337016237e2025c687009517ce02c87aa80972f241ee804a848309045ac45d794b229e45398a8700520824624429198d60c0a144cc6d18c10a06144828105221f422d3c34306921d7a19fcc6b0322064c024833e88bb117415c4583868e245a1e1c3c30fc20d1c3f4457789021a2229ac3ef0a690a8e0b382a28ab713842ad453580d20ee2142c7b50f860a143db4529884a) (ReplayFast.packedGroup 6 0x7661c68686825f12e425a830a81af035c59e812797b22e4206bc6b101ae03b60998ab681af2d7c59e8b8919562a14649800f0026126c70c84c5003e1ac420e8bd3024e04bc273822f02c202fc05b89f316d627c45928b0d17f20b2c01d86371c5a035c07680db028a2e1431886a117fa0ad4255829b01062312093c11516d62c341f78d6081930fbc6a0403787d61334011829f17f237cc2af855d0c6e190431c85dd006d027601582cb099a03641eb82dd1b0a2a442af855d0c6e18f40af812f01a61a641db814f1a2a03fc2fe85030c4618943108619028a1a5c10c8065086e0322036c02b053d00de1d684d302be034c0a78127076e133406c817900560b2c368809d04d610ec1e8803708320ffc3514037806e01b42d7409d8a060a9c07f80d902f200ac16586230c4a188430c86b3028a1a5c4cd8ccd013a0ffc24f843703b2121a0d7c127035e0b0412486c51c5a00dc0a2442d894a02fc28444298386104a20cce3d0d72333220ac34d19f9104e2b083eb1cc90f8e1eb83cf05610a7e14f8d4287bb2e3c2668b3a87af0fac27a8ca705b90f06703846487730f4431b8d868633166c72b40e795be0f8c6588ae907c6148427380e706322b642668d150512081405583b907f22bb4574852115be0b2c20e82dd0c6e18e45ed85b30a962b3400e85490bde037c0ea81a915ae07140f081e304420a8218ccae915be148407383e307f22bb400d8ad706320f04279431987f22bb45748adf0a42039c1eb801b15ae07b41ee8a99084e10342d88673063217a46e6815f1c990f7657485210bf6039a1ebc01b15ae2b7c57483e307f22bb429084ef0783132c5738bfd04ca16c41dcc5fb1531039e1f183f915da139c56e8561071e13bc104820d09962b6457380e7159a06741d5c01d14c50c661fa83f915d60c64576403980d20fb41dc82cb087604c409780211af6354435e86710b2a18dc05b8bdb0352120425786a1028a035c01c8e2c82d308541db412b8aaa04aa056c16901590d461a88c34832f065c1ee83d30bae0642166c59705990e9e2a683a68753070457d42d3833a065457d82d316050e5606385d31cc50e0627d842f0a890d5e01382e10c8217741ab882686ff009c718813306af002c0794285865213aa140c28105090af60aa82290579089e5fb822686a70b0c68682c48463038c632420f96622d841028b4081c7326400e8b9b038e07440e6820f1ab208c407181fe846307341078c99003a162a107cb1307a608c463980e5193200740dfc38d10c9038e071819d037d08062fc8201041e2cfa095c12b11c5012e1fd81c500960c0a197cb0d15f62a7c3398b0285a32ccc56f820b16d908b600e8dac844b16a412d8e4882e700542d6413784061a4208fc6a719ad047608a80f4810b01a430285c30c062afc042828b08c9042e2d5826281df153c14584428187030c6f140d19bee0aea051cb4f154e028c5a140b9827e02e409b40b387ae0f4c4d040a7894a34f204fc2d10a15020e16f809e80331e0440180190ff6094408e86cc8033042c40288031012165c0b580830032029c386834900b203443fe834d01662f8c18388010a9a0eac09f82c881a3200c08588050153026416440a7803205cc05380d08033047c403880310121fd4077841d044a1c3408e87cb0ff202a407f83810fea047c40380ef083a089438687cb0ff20614401811d06ae05cc15583970ffe0064582422582162014401816b0692016466e87cb0ff103be08588050fea1204401816b044a1c341a480591cc6174c077422582162014401816b0fea120408f8807010604743cb8e63072e1a6c3ff860d0116386c3fc84150ff9047608588051006020c1a1811c823f042c402880302d6020c1cd8425023e1fd424083330f2e047608e87fc823f0074404810b100a200c1cd811f0cf61acc1c284ed0fed047e08588051012200c0b5822d183a0d04618870c8217020c08588070862123a085c3a905be1c34401880902161ffc080839b00b2095c6dd410b87520b7c38688031012165c1cd816b078219dc334805904ae36cc6dd87f9027a2e4c1ae8225100103be35f87f4815b094415d40a9847e1fe2050c01d0319022e12d886081071e04401808b100e02a440280a10e1a0d2440280830e1a31542d0816b023d02a6045856d100d022e401839b0116201424680ef0ff9022e1cd80830e1a30741a4867d06fe173c19788b8810705ac2c382df01422014403839b084a095c04183330ffa02a41a982ef199602b4045810b18650cce2d083431952199a041c7ff066637ec04143338ffe1234402880306660d2438687810142201c280842504ae163a199c805066614041ca8781190619ec359842504ae148a199c80706661c340508780866720143c0839706650dfe3c081670ffa12643fa848d100a166c6768c82865f0cbc1cd8780865f05bc2098c0b0132167423c8a8b065e19dc328833105c6014c03b8a8b0cfa1a742ce847906fe0c0c72a88048827173c33e8c830f010dfe1aa8aaf06aa0c1c035832709662df46c58b6481430b7c402857d0b0e02841a187fd092a12446e28db50a8610bc00e822f1b96375c3ff82e3072e20040b5880908820dfc53640a185be20142d0816b08f202843ff8101072e2eb433e869d095e10744838809045e0e066dd80531b59028600e82df100a)) (q (ReplayFast.packedGroup 6 0xe60128038813b009404e4175804a099a0b4c0250811051601284e2827300942f8412f804a1a22090c685004b04845e8802482430ec41d783b512720d34012812106ea0b5a090c02502420dbc51c41218242275c1b186590cb6193431e82dd14860c3c18e8a30824304844b58375004904864bc83b3075e25fc4b8802b0242260c1f482e1025e18f44ba8665073e045417c8950824325fc4bc82fd05ee25440908974825f04bc6c6412187660ebc08a8647024100960128139028a27ec191831b130a25c44bb830d0c9e2f7432d863717f225ac1b0897c804b287409c8979028a290c4fd801d12c600941f582e10c6e2f74186831f146104e60b489fb028a290c51e83eb143a00a417081390c7a290433283b3075e0e7c6558c9912c6045416b4169876a0ec41d7834d1271051619089e282730ecc1d78521073a35a46e0412f98120b9a090c3b507660ba2088c35d1b7903f617b800281f71074001405f80be04ba07cc05f0271017602f805c81eb017c07d40eb80be1612073c05f0659038e02f8120807f017c01f400d80be078c00640d580be03f204fc1651aba30e40f9408580be0adc195407f840e08245774067905e21ca032c4951b89000e00e800280130024575404385aa159a005cb1f0b622dfa004c0e715dd001e109856107c5000e0328c6f0006001c55a8be90bf60e940198c65171a162c5918d11037a10ec10f856101c60ac41794007800601940428dff000e01bc5c64007800e162c032800318de070c16e86410c7a18ec2ee85c70d32180c00482f3006a2e6c10f84290412179c59d400986fe04cc735400780ee000c4f589ed161601946378d55171a0b7431b80d3000e2fec179800b16460874004400b82f600440be83d517f60bcc2428003003606e410783dd008609940fa4009807219ca003c2dd0c76180c32085c70c6e2f6c1f6803b02ea27ac4f68025059606f40e28b230d7616c421d81a901c2119471682650a9e075c0c3859501aa2f841e884cf098e07f459d400380ca31bc0ce83e91aa618dc320863d0c762f6c2e386990c06001c1798bfb13522e6c0de8b0d043e00240ca800b0b16071404f8afb065e0b4c00186bb0b6206a423284a3017a2f3c64d400b8ac218741e283cf084a13ba004c00704620bca003c06518de354c31d8603033a044410f8007153e2fa42fd83a518ca2c342c58afb037a1584109843b195a109422f40078222087c03280851bfe31bc6a986410b8e16fc31b83e9033a03d42c58d55161a001c02c805509a62bf400480db00ce01345fe89b515f5002601282cb013e38b4005817c800f35545868009013e05f403f84d309ba2bf4003801b075219c203fc0250596015c0b48e2d15fa002e00d8afa80130094005800900fe03ac26e40f59aa619042e383e9004a084c09980f901ea002c6c7411180ca31bc6a986410b8e18dc1f4819d07f6121458981bd032a0dbc58380db013e162c0998e6b115d027e0de80250596071457d8e2d00aa34a2042c19f03322c2a033c1c9170501965418a6b033637fc04f8a87090a01940e58a8480cb2a0c535809f150e34440198195090a06f400f8b9b05e629e41f482dd0c6e190431d8bdb0b8e180c032858b038a29c433985b101c206a4694846501ba05842a78c71012e172a032ca7905ba19042e385dd0c6e17dc31d8485037a3444019801f00260fa4202895912aa04cc042837f1c6200040b38007001601940338a91040e29cc4808215031608cc21b81dd0c2217440a280c7022234d2119c3e90726029c66f8e42813f2a0c53c84e704660bcc04f8013006606541358a8505ba092431d83cf098e1334265860314e629fc0fe82650b6229c4026858b053f070c30e426b950629ac0cd806f1bfd092654184e704660bcc04f8033032a29ac53c83e9059610140ba82dd0c6e18f431d80d305da0f4434c860314e210e453d824918fe05f4132814f14e6006c2c58213085109260de8248813f29e40bf817b07f206f4542809f14b2071c0e68a7106da162a04fca6b150605fc1fc8a8502f606f453c82cb080a0b7431b863d0c761a64301809f05da29c4124c1c50b16084c209409f82f605fc1fc8a8514f20b7431b863d0d3218ec301809f14fe06f41e784cd0c3a29cc2c58bfd038a09942d88a7084672a0c53c821f17f626a45428231032a0b7431b863d0c761a64301809f06e229fa04fc1bd15060f9c53584050996027c53881c50b16158427784250789087e5438233161d083e57e8a73033a2cea059c0b302fd0806154857683f70804107405f9a4e0abc155805f139d049e20884de82132adc05f8b7e81e71e1402c871081db2c4c0e940d783f608aa031cb6b19562a1406b8c9901e603b410f81090a7a098c29e83f500c6042c47a825f029234ac2c440ed824e092407680d7098a06f41f78b89022a0d5a124c6b1156d03ce07680d71926003c3588a131a9a08540798ac9157604541d680d9115e2b2c1e38c4f040e042456140f3898a324c00f80d701da06f45c481150c6a19042ee85c71b2e03ca076cc9915d9035e64c8aed19562e2406b80ed04922a4c0b4c20b099a2fe46f986370a3e034c0b4825e8493082c06c86d10bb218f46d58b6a81db092435880ed16bd092606b81ed1722042629e8e1907ea32ac69384fd00c61364097830103b2042c185810904bd) (q (ReplayFast.packedGroup 6 0x2343aa4265811a1cea128c08d0df908fe0468760847b02343b2423b811a1da210ec08d0ee5085e046876a83ff02343a541f9811a1c0a0e5c763011b0ff40468c6483770c1c1d341b59a2a1aa469441a187ea10ca0c0c31b001504ae0e28180821b2d0c58b80e1169d03761bc886481ab12145c840cd84a229a2039c0ff0a0e048426882168053007453b802f166200a40de8bfb090a0432014ca7716ba354c017863b0c0600a403b80d5060e0c6c0058df50342127406680dd014e0d2c0958435065201ca06acb5d14ee354c320863b0c062d5c5f585c70052352405e863717ba0c4404c83e5180611fc21680d4821b06d45b040d586522d6c181854905c60ae45fb83d91bce04341bc80d50aae38820dac03715b90696017800283470d540d04181803606020d0c173097d063e23e8a60831b06ac001412b8eba04ac3ba40679bba019a064c2070191062e19b800082bb1df448b414797aa17ac64d4127831e1f0a08fc0d900d21f040d440e3806a0e0a04ec20b013902ae0558211040a2b6206ac36f0721001e72285a918a601bc217818b000e03b2042c877030a22a2003c0d51932062c217825b0b52038c72f800719262c4c0078011002623d45098147010a07e40dd85ff039612642988d77037a047c16381f705a201fc143882700d62cd2042c36b04f1001e35880d5031610c40d285a901c6397c64c80eb06d6001c042411f80de018c1f583ed16d9001e23c8c9901aa10c41bb835d031606f42d4841d11a2126400e88f503461b4c0ae81a1000e35b430a408586ee13841b5806f0b52021472581470482377a003c06f14c62a145438a7703fe29e40038c3d14b103560d58e44801b0bf4358821d03562d2c2b783f303562d2c0c6800d0a6614e406a817f0026003c26d814f007d03560d5811f085614cc15e8218801b005429981ab1c8a074c06a84db036a0034093421d83562d2c11d81ab043908ee17e856e83fb120404b834903f9010e1a68042845b16742958c97077d06be191800a835714f40278a64832311fc5ef8cb4818b031471b41838ad215c4257417198aa19f42e7816f020e067c62641118e8208fc37b410b8f7e08fc4544107868e302a024c18301f500ce31f8191009200ca077ca6314e6082c2428a86816705841368c3904c9020e2f68629146e23a4614405f871603bc21e81aa809f020c29e806f17b22b5402f833509b213546898301016620b4027825e8167042c5f6402f8166003c254401990de21a4017879d0032093c427402f90da213c3ce8869020e092c3ce802f10c60e5c5a54107831621a442c802f10c61e741cb83db15a5010e02186b4805f00bc3ce404d803a2a02017c02f10b2041c429823b009a21a2083c86f003200bc42c8cf30c6218a45c9811110cd00be434801910de213c078824f10da041c125818b15b600bc0c6404d84de013443183970f390136137865302e2169415d86cd0c620d0411685ed085e06bc42e862f068a0da44278019047a301c026422d868208b431782ef05fd09be4278d9f0c4d090e12180ca84d733cc3158c2884cf0d3400542658b2201f40f942598196240c06589111269092600e8300848f084c56c407f80fe0b1a120c3170b7908f6147828d003101ce0398274846715642054215852e3342091c425024507962cd852881a7156406941d787ea3252056c5a30159012e689804a814f0fa405341b5845e08f205cc1610171065e0b28298802f0e0400b40c5818a357409f8a110cf1064e19f8cb8826316ac098417589ce165420e817509fe15020c5c25b03b9053e2498df8826305cc1a740e7848e331407340e38896113c071411d89f20352087c19703c9041641882dc81a706d413b40659b6a124403240af857202bc63540798a26041201bc20b006d01b626680290596082c06c806d17f20eb40eb84d30c6e04c42c9810f01a6062c0a7404d90ce0b7c391403398d6064c19e400b803a0c140198b81009a2cdc26d86b1090a324c0098d7504ca2b545578b6500662e0400a80d5001501365b286b1155e10745bd826715ca29f408a89e101b201345a384c500de06f45bf83ed13fe22bc103803916b2386458f404d96ca099c572813716f500ce1338ae516f62d94019803119562df429081d7166e0924119403396ca0fbc1338ae516f6139c4f08a7d1b8e04546d584d316fa18dc59b8bdb042a2c146b08c93098a00cc0de8aaf009a090470c81cf163e087c5bf404d837a2dec1338ae5022a0474533813300f22de45ac8bfd009a073c1328b1f07ee2dfa10acb7b14fa36ac31e86650d3219042dd83f504ce2b9408a84d3166e0fbc5898c93019a003c6a68a13168e080410a852504221bdc3df8259071e0e8c669811c84cf00746e38c9916f90926059800284672d1c273841d0a8a2712113c35b078508761fa821c843f00e4339421d8402325210cc3f3001a13e42eb40e78b3e16644a6403f807e09bc073420f80aa38b2100c01d019d07f60b7839483eb0a4c36341e7830a077c2b9821883bb131400182b9003a0c0a0ebc4cd041637ca0e5c1e7038a36820e4cb1105ea105c11341b987a60f541f841af9b96384a0a0c01d150504f61dd8e6282470d240b7859d00b20e6c12b87971a02048c2ba8141027a16e20caca7516922b6c1e68b44804b00941004037804a00da0c5c025035d) (ReplayFast.packedGroup 6 0x2a7a015c06907650006008821304fe083400081a500bd007e20e8cab005607b400f820d0bf6006c03584270022115401d82a50072084456f8a63081a2a64018c03115ad00e628780388083070410f403994ea2b6c5a18aa7162e00e4051403b98f6084456f8a990b622b5a00fc377009e00ac03783f50d62139406b840f07c20bdc02e83268003004403183eb098a06f4649801f005600bc35881ed19562b7c5318a99159a0b7401d86370c8218f431d86430b7e171c34c860300622b5c0e28add17fe0a7c2b083cb079e10e4571804100b600040af8181094e33ac0278cab14c608bc20e851f0732068468c840f00e9010654c841d002202fc05b845305ee01d427780410b360642018c2dd0c76180c32085c70c6e2f6c1f58d95157e347c23280bd1b9900ae655841d0022017c16880ab0a76386416583ef098a018c21381f7037a0b7431b86410c762f6c2e386030056298c56c8ad70cd605e42668d95157e347c23286bb08f602f40a3402b841629cc4e4821f1629006e0e2801a80232db40368b8f07d22bbc01580030062017c59f85fb1aaa080c06c8ab900422d4416e863717b6015c543807f038a06dc0bd817d097607840f1801107aa0884139807106b2017a03fc02115720b7431b82cb19862c9c1078d94806301b40018b8f16da00bc1068b510bf635540cf8ab900422a1c16e803119b618dc09581d517b637f2036c41d16da27dc57783f519562a1c58984c5157206f403682dd043e19045938b8b0bba171c0e2811506fe2d82036c02100c6073c106406b82e6008202bc02f19b638fc0ea81a9164e26e404e8b1480472f4402b81d10042071c11881bd00d62bbc2b0802280d72f4402b81d10042071c0de806b164e2db41f6802b01c2314431b863b17b62f743018323063e002c5bb843f06860d1c54e827480d7013c0de81d1038e015c010856100d62c6c21d8323063e18740058b630d1a0a1417d406b83a2008402b8561037a071c158843b0872170202bc1cd00ae1ac45ae4057839a074401081c7163210ec1188add037a2d4c015805680bf0b1c03f8247167d015e05381ae80472b7c56b83ed07810086010801d150900860118b9b0042015c5c68b910a422e22010c057171a0edc011806b00ae2e34011819d161a2fec0178b3d171213340de8057171a2dac6a9863d0d3219042e3863717b614440118231156e008427984ef04122d7c0e28b251b2a01a468f80bf017a016402f835680d72e6c5c840579932008e06e802300c62e32011c41d01ba008c0d28b3c804700745b58aed150a008c5c889f100da032455b85fb16bd008e288801d16d62bb454a863700ae0b2c06e8a85004603ec02a8bd1005e2adc0848b3d02f203642d7806b06362dd202bcb6b01ba2bb407d802f167a015c55b8bd10bf62e440648b5e80af037400e8a8501f600bc59e851116d62bb454a86410b8e18dc4f8805700d22c9403680d5037a07140c5813316bd01b6064806c80af2bb406c817916d60b2c00e8a85004602042d781bd00ae134c06a40dd971200745428b4f01ba066458640dd809e068c5b88b4f01ba075c28f8aed003a2a1408980dd05ee2dac09b8b3d00a2008c16d83790ef208ac1b583f305aa0a5206ecaed16d60074542841b00a2044c0118b8d0a4e037416d41a3809e0b8c00e8aed150a2d3c08983bb171a2dac0d181370c7a066459e8665161a10440eb851f08c62f346218b848777007454283b7833e2d3a0d1c63516d5033e0d580a0818f0d6c19f82b5183e0d8204ac095018d013e00e80cf009e068a1dac7c300b20d6a1d9c43b18b10e8e6e28c668393072415c401b803605f21abc5211b5635a41d143458b9a172430c860d03cd0c9617186c882630d5c40d8161064a04c446283470132230c2d083bf0cfa173c72187b6864b04c44628357064a0d24461432584ce22f2121cd63175a15cc19241319186090c1ab83450692231409888bc876309e441b8345069220cc0988838806f032401b43af8be60bd2064c02b01910eb60d58a7480c701bc031404b8356012a04ec3eb01390e661cc8d2e86ab057c4a1424386aa002a11bc7c7046e0d2412143a98692393c60e40b391de1b7c3708825016622da1a8c897101e29dc14b88748403020c36241398552025c09c413182e60d44100813104c5023604684768223023408840f3811a03ca068c08d01a10536046814c82b702340ad4047811a011a1d3c08d0c010e96046852e844f02341134061811a01821cfc08d08010bee04682fa873b023436940b5811a02d21cac08d0d1d0e4e0468d24872302347144237811a08da1c7c08d0dad0e2e04686d487070234383436d811a1cba1b4c08d0db50d8e04686d886c302343a1435b811a1d4a1abc08d0e890d3e0468740869702343a4433f811a1d3219ec08d0ded0cde046871c865f0234392432d811a1bca195c08d0e510c8604686fa863b023439b4317811a1c3a187c08d0e350c36046872c8617023439542fd811a1cfa17cc08d0e610bd6046873885e7023438f42ed811a1cca174c08d0ebd0b9e046870a85bf02343b342d7811a1d1a169c08d0e9d0b060468734857b023437a42bb811a1cf215bc08d0e410ad60468710855f023438242ab811a1c0214cc08d0df10a360468708850f02343ac4279811a1c4a13bc08d0de109d6046871684df)))) (q (q (ReplayFast.packedGroup 6 0x16842a781f31bb2326c60f826905162fd4638807b01b206a40f886090c0e176c34c80f709e601e430d407f8c3e16840f9854f04d237640a2828b183e158c63884cd031d01e662a867b0d66178c2d0839b1a0a067466640458012010c19b803318aa19f42e7816f002e0234605884b008a00ca031cce50b4233b202ac0550129016e0d6806a809f107c23e8d6e8067013c0d782a7008600cc2ce851f00f205ec0b78147040e0e6c07f805b036e36445f8867b01763042027c0430066167428f8079039e0d040bd816f1c06016c0db8137040604a46c8867b0d06197c0a3817b02020e1c09c82e319fa0682019c04f019601fc0988db9009e032c03f8131028e05ec02c800700f2073c1a0804302de06bc031803301fe32e40d08085012e0d140608077013a011c0db80a5154101fe05f807f052606da03fc0bf00f20d040218173010e3302027c04f04fe01e41a0804302f605bc0b980bf00fe0204043c631036e020c02d408181ce04c203fc043009e04c413f8079039e0d0404e80a515a5013e03c81cf0682002400c817b0536069405f81b700fe032c04e804e80ff020403f80090086088c0a340798012006402180790262022404380be811301e4098817b001200640a38059003a29dc0448097034223440f04089808602fc0a3817b02de33a42e7867d19e1021e040807f02f60a6c0d280c5036d01e602181b703ea02fa037c0430f86049c1cd812d0195011600b82668087044c00b800b00860cfc3de805902ce044c00e801708fe308c60582e30ba21a844758a9717a9010e1a688cc804b007453a401780860d240e78341002e0cec43a809709020094065808711ae02240b9832711d6237c2ca854d03da0584094827102062134453808f00de096c3e5804500f1005e01280cb011216a40e7804306920d0418a80a30cda19bc30c860f0156005c117825b0f7a23dc45381e70c7e21d2055c0430692073c051866f0c1e0d047078e0310ea229c04b8c248147010c1a488df060e23ac61481ec8113010c1a4834111be23ac09885a303da09ac09483070111010e01280cb02e60d0419f835b03fe010c2d4813103da0e7c029c0830c623302021c025067e0d0406581cf013a0d2c0ff835b041e02d40808053045e0e0400b83df062a010c19d809106160aa434981ec80a70d0406581cf013a0d2c0ff80b5041e04041ad833f02d61b3c33d865f02b2178c5a58cd500a60c140d5834b067e083c05a8a6d16ce37cc5c5409d847238440dc8dca810f388c0aa8cca80fb388c4f382ef02aa0d740dd8338804b01f41a081cf067e00941778e0305fe0c041a7841d00a60afc107402580fa0d2c280851f029a0d040e781ff067e0d6c2a68025010e1204185833b060e07b42ea826c810f07fc1ad854d067e07b41d28165032e0b3426483370552028c1cf402580fa0d040b981ff06b615341a585010a3e053419f859b0942116c04e83370ac22b4c0f68131010e020c1b0802501472344185409d8b36129425084e902d21adc09d867f0d9d01f60e7834100fa0bbc1244089856605cc19380770bbe317203ec34911ae3904107406f81120902036c2e30cb901ae01181d280c7092c08540398072013c03580c90146018c2f4818c809f0294027406b846a0384036818b0bd2068a01cc1bf02f608d406b40378156004200dc0190f3e1e6c212816f048500260598009037a12f4559803902e600840e08b21037a006c59c8037090a2e2a01bc1bd16ce2a0401b8bfb15d100e63a8806a801306f4262821f007206f45fd800902f900e60b9806f0072008410c807d044101be10f803901d206f408b8115042601bc25e802103d225543098a870382070c04e8a77003629ca110c78f08b6038210fc1bd090900e60de84bd098a00e210cc2e708b606fa109c1bd0141083e3de833d0692051a027c04f022507ae2a1854709f213ec10c81ea84170d242d08449092d082600c830f0692211a059c02318c9013e02780b2840f013c11b4085809e0212085c04f02150066027801881cf013c0734203809e0ab20adc04f02b507b602783a683c7013c11341e1809e14720ebc04f05f507460278a64839f013c1ce40a5809e02920e6c04f1b61071e027899c837f013c1c141b7809e20920d7c04f1151069602788b68347013c3e641a1809e21da0cdc04f0f59066602789188323013c444418d809e23e20c5c04f0fd1060602782de82f7013c1694179809e20e20a3c04f0f7d04de02788d88257013c4984113809e239a084c04f12550386027878a81bb013c49340db809e226206bc04f04dd035602782648193013c47940bf809e23ba05ec04f1125029e02788108147013c4154081809e1b7a03fc04f0dc101d602787d880e3013c490406d809e1fc2034c04f1265018e02788fc80bb013c44d405b809e238202bc04f1121012e0018047069a20b201dc18d003a00ec20d805103560dcc0df403b803a06ac1814039800600e45588a5906de2acc55a8ab919422a94017819f154d00e655582cb156a2acc074842711da18dc31e86990c7216cc01c8ab90cca19042ee864300762a9c0cd81170a4e2a7c5e683a1155a0de468984f08077036c1ae8ab3156a344c52c855b1a3603dc5568003005e31ac1c68485154a012c1038aa880732acc265852118c634dc1448aa5154e05cc010854b005e) (ReplayFast.packedGroup 6 0x1b9442b88350b9e015433c8c370cee187c034831300f601cc00b88ff052e06b409285af0b6e18dc30482e1034e2cb2034c13f016e32ec14b801680cb071c04083bc8087013c0e38787077a19f42e78005009a010c034807e8087013402781c70f0e0ef433e85cf0cee1944031804300ca013c0e38787077a19f42e78005009a015403b86450c86193431b800b000a013c0e38787077a19f434e807902e60c8c18d82d9176e2ee41888d87158901de17586af080e04f2021c0650f0e013c0e38005077a013433b865102e633dc03b8bc517860c8c22b831b176a2b1c5e080431b0d01de0278787009a071c1de86770ca233dc032866902e60024034883310aa30a46de830706ba20b407e8023064d01960268005009e071c3c383bd0cee19440328cf704ce2472032c04f00ca20ec0e38787077a19f42e78005009a015434e82e300ee33846638c4c80ef0b8c37481c7123a2f5c1838e5d030615442a98423084209ea034c00504cd0136034834d009901a60e58279009e071c3c383bd0cee19a410b8c29060e19e461b8173064e01dc1cf8a36800b013c0e38787077a19dc334804702e60d040ad83b1000a0d241b48363042e072c6148dbd00fa0c1c11f80b1120a0d7c17c802116122d9c22c8457030e0ee2002c15b06520ec402781c70f0e0ef433b866902e6002403480dd18522d9c0028020810319f42e78e430fa901fe0cc809919d201d203cc42308b212aa039c4b11936307c134811f013d01960e38069042e221460e8349089101360ad804d009e060410b827900660ba423f8d6f033e373c00b404f802e013c330823d004a01643eb404f8fae08bc11e804f122e02640ad88370726042402c80f11c86097461185cd05c6178c2b2811b0202247a027c837047a005c3eb866100b2009412e892f1c06247c08083550bc230dc10a8924808f013c023842500ca01cc03c8033189a1f4a03cc04f008e01945688073847a1f5c226891680df380c1304047809e011c496823b0fb601640378267123501be054823a80cb011c1334063989a33dc667810680b710946b285730459013e0958181039a013c03a40478682016c0958179002e04240b980dd008e01a202dc05b069208ec00b834102e6072c13c8047042d016e11e858d0fae013e02c804e80a7085400b404f84c60092024c34d013901160b0815f0065010e3258d3280670abc13b803304a2005c14781f902e60b9c021834100a5010e1478309071208440ab403385ce0abc0df8009065a00cc46882bd09020aa40b981f904ee010c1a081e3008a0a3400b80478a9a0a5c1008c7c808b0a6c00385a9060a0bfc04e80650f96011c1ca82f101d6054c4df80d31b89010e0fc854d00c206fc2d08277092e062433b835d0242010c14685a91ada12b40ba8389002d010e281850105322e4c1554033855e0c8400b827705ce0a2c0fc855502e606fc0138341010618943628c1b18e231f41c884e7044a0a32013c5e9002f05cc01080490066005c021835b056a357433e869d004e032c027806e804f01241ad8033002e010c15a81f50262009c005825b003a0d3416b847f1ade107427b80fa804f016c28f803302e60084024835b08b2018c02280170012010c15a81651aba07d433b86790262187c61b86ab1c8a09fc14d8361018e153c1348c9b18e2009c0da405b809200cc0b9802106b6005c02180cb056a013c6ae805b0615013e0ea803300920d6c22c8063071e011400b8043056a05946ae81f5009e19dc33c81310c3e30dc35588d106c2031c134807f099e2982031c049008601cc019801700c6032c12a833c80e70124098835b00c6032c0218049056a011401980171aba027c33e83610d3a2344037c1e50615018e0218049056a05941c7838b008a00cc2d0801700120d6c6ae809f0cf619dc33e83610c32183434e833d00c604c4468829b0616001c1548481184e12b41f2842108ae1f2c1a7811100e6061461285f503b6026c30583f680c700cc00b81f50085016e33e869d03c9012602d80490262010c019806319a6082c43d406380b6010c0b78033002e018c405404980921f0c03c80970066010c00b83b502460a8c0fe83a9019622b420e85a904b601ba03cc04900b621ea024c0330102120402185a1002e01e430886a103be0124257408180b6202c01980170086357433e85cf00b600cc00b800b02e60084021816f003a1e8c02c831318160c6c53d810514f101e601980430cfe315202dc173008a010c01980790262305c13f8c550d0618cc02d8131006602b4140407980f202042d48513185e096c0a581ea8103032c02288d1008600cc62a867d0d3a19e43558c370cee07540b7801702460c642b987c30dba1ed403f878480f301e445680430066315403c86830c6619f42e7804302de011401980170f66016472180ad1816024409888a311a2126444f8be51bd2205a03cc04300663154341863300f21a7c098407980f2010c0198c550cfa173c0b7808111a60ed408340818066011446888bb0086315433b866903260c1c52f88e480f3011446880430066315433b86690cfa05bc03c8819010220740c9830714be2082040c5cf01e6041a03cc04511a2010c0198c550cfa173c33b866903aa005c03c80811162026472187b48103064c1838c29116501e662a86790d5630dc33b861f02de)) (q (ReplayFast.packedGroup 6 0x772016c00108a100ae00082a080530004242402780021b02012c00117f5008e00084c4804300043ca401f80020cba00ac0010f3d0046000832a801f0004179400d80021e6a002c2b700030014000800d001e3264000400f803e0002006c00d03a100160138001803a000463980050605000600e8003001e000400880151c8a0b0c16283351a5605242bd83a3045239a46884015801e000414d81c50506328c1814011802e003c1068017001e000400a827f053600a467f8021002200dc02083650062008c0e28bfd004a2b6c5538b45162e2d2421383c9007a100c0bb802a8053000400781c5008a0a6c1bb830317fa00fa007c01d00020c0c014800f19fe000a014c25b008d003e00e83050606000c0078d2b07f60d3422e400f802a000c00b825f04360b3c01180150042109c02f82d103ee004417081c50c6e2f6c0d4836715ad00060168001001e0dd42a2400f805a000401d8db5006a00740018303015e0016072804a8003003c016800107f60074001801709f20c0c2a48015000a037c67f8245009a013c035400f802a00840008017003a00c40294001805a005400e83030002003c03580f90836000a007c001003a0c0c0e2800306de0762000c023002a008400b800104ba000c01c82d103ee00a4016825d007236d42c0801d038a003c021815106b1011e15c80028063008c11781bd002208342138211040a07145318a9900622b7a016c04700590106011801d13d62d740e28040805b005400b8263005a2e6c00e80150dda0c0c0018051009e01ac0fd8b4101c606cc12c404f8046013a016c02300a6319c027802c80a7008c106804f838a35f463d404196d22ad45758a8300822c8a007c1d5001d004e0ea8012800f1054003404d8d2a001a024ce3b000d0116463800680872f94003403f8a92072201cc21b0005009e0d58c99003f007c00b4013800e0184013834900661b2c12b8349084a004c14381d71c0600e410e40138736382433d86b300260e1201cc5010b1d009e0308007090210946b6401389da005a003c03f0072005c009802700860a6c027804d00260ebc02280071b7232bc001404580c2014c02280330f5e0d24276805a8087013c0098027009a014c024804500860eba022c04500b203c415d81350639014e06a80590335013e17e80590f61013618b80590f05012600983af008601646e7839706da0b04467808b0619010e019883d0f49009e117824b049a066c01987ab0f621e0c3d78349004e391414d87a4807f00e4009803f00860a6c00b804d009e092c0cd80330f621e0c02487a4809f004c00e801714ea096c657804f0005013600e8017009a09340298141084a0174053824f0335014e00b804f875a326400f404d81b60aec4098881113a01261a48026808700e401f801d14ee010c024804d14c604cc0118a58809b004c00e8e45150209f41b88352809329dc00b804914c603c4099819b062600ca024c0171ab200ec17240438026029c18b87830b420d2409188130b52391400388f5045e000c0a48ce318d63834406403f807e004c14d8017017a225c4078043112a109412684ed003a2a0c1d68a86808721fc00b8013003a1eac12580f114ea0eac12d8cbd10fa07bc539403f803a0d4201cc009007221240048019084a0c3c104884700160d346268844807300241878013003a07743c8825b00b2010c53a40138072004c01f8049069a002c1a483168093004c01c800500920bb41a1847f003a00cc70b841d052203ea024c173004200e40048005002600fc40a84590b460d240248017003a1e9c12280591a1e29e40618093104d01261a481710d9900fe0098005007205cc01f82fd00ce305a01fc1f519a633cc14983410c62020c18e4013800a004c44b8039101e33cc31885d10bda0a4c17a816d003a0ebc5408107110e0d34024800b111e222c05c8162802700e40098005112a094c17a84251ace221c00e87ab1c820334037888a8027001401c85a30cae0344318867f002600fc1a48033062e0e6c729403f80720014464825500160d343d34013800a00743d78013057500e600280bd0b4a035401c8341069a064404c8d0f033500e605e8173000a029c02e8cf3052618c404180568027098c066400f8522000a006c01d1932046464c8017003e14cc29c80cf085610bc0b9851f083a00cc589817f084e003c009811d1b8a13e407680f5064e0d0417b834d001a0dbc713804f007e08cc14e8d091b46052c28d810f009a00e46b28c4d0b4d00e600480390219013e00b801f1c4e033c076827f084e00cc004851f083a11e40a7804d0d8e3594002810d053619d401c404d832a39340d84047800a091400b4005809e01340b78047000a01d41a48c550cee19f432885cf00c6099c3e94005800a01340278059072e01c41a482c90132099c0ae4047809e01340b781c7008e056c1df86770cfa19442e7805300ea018c3e94053809e01340b781c702b60efc33e85cf0cf230dc02c8c0b122a24740298832808f0124023404d839609e402782170726013467886770ca215340e3818103120d7433f800504ce0ba423f8d6f00aa08fc1c680fa80ab0dec1be8331028604ba026c047009e00140ad8049047e0e5c01940438496005a002c04d0012013c3c380050086019404981c7077a037467688830cfa1a7449480790dce) (q (ReplayFast.packedGroup 2 0xd412f800300b2003400a8349084a002c000834d004e00842b280990649000e0128037005e008c0014019803600c412d8034800f002400c4005800e01b4002401b802e00940148023003600c401c802b00bd006e00b8029004a00ac10640018002006a01bc00101dd00d600080a08033000400c40318002) (ReplayFast.packedGroup 1 0x1c0048001003e16840198061003200441cd80130666109412b800f00920012000c009000e005c00e8019005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19486 : (runProg 6 (evenMask 217) (s19486,get4 s19486 0) p19486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6293 := (m.poolC false [20, 23] [30] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h76 h82 h88 h90 h100 h102 h106 h108 h110
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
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
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s19486 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5083 u78 78) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1289,Z6424,Z1289,Z1289⟩,(R u49 Z2596 49),Z3514⟩,⟨⟨(R Z270 u38 38),Z5452,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1501,(R (R (R Z6801 u24 24) u88 88) u108 108),Z1501,Z1501⟩,(R u63 Z2815 63),Z3763⟩,⟨⟨(R u15 Z519 15),Z5660,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R Z7309 u24 24) u88 88),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,(R u63 Z3024 63),(R Z4745 u76 76)⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z6084 u108 108),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z2210,(R (R Z7551 u24 24) u88 88),Z2210,Z2210⟩,(R u127 Z3253 127),(R (R Z4905 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5110 u78 78) u90 90) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1375,(R Z6548 u98 98),Z1375,Z1375⟩,(R u20 Z2654 20),Z3591⟩,⟨⟨(R u15 Z320 15),(R Z5510 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),(R Z6927 u108 108),(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,Z2862,Z3831⟩,⟨⟨Z590,Z5740,Z590,Z590⟩,⟨(R u110 (R u102 Z1964 102) 110),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,Z3085,Z4793⟩,⟨⟨(R (R u20 (R Z991 u18 18) 20) u24 24),Z6148,(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨(R (R Z2266 u36 36) u42 42),Z7642,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R u63 Z3272 63),(R (R Z4951 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5189 u78 78) u112 112) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1403 20),Z6643,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u113 Z2727 113),Z3641⟩,⟨⟨(R Z374 u24 24),(R (R Z5537 u90 90) u109 109),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1648,Z6979,Z1648,Z1648⟩,(R Z2909 u88 88),Z3874⟩,⟨⟨(R u15 Z735 15),(R Z5857 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2030,(R (R Z7501 u24 24) u88 88),Z2030,Z2030⟩,(R Z3118 u108 108),(R Z4813 u90 90)⟩,⟨⟨Z1086,Z6328,Z1086,Z1086⟩,⟨Z2479,(R Z7771 u108 108),Z2479,Z2479⟩,Z3372,(R (R Z4977 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5404 u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6732,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2776 u38 38),Z3725⟩,⟨⟨(R u65 Z437 65),(R (R Z5578 u90 90) u109 109),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z7086 u24 24) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u113 Z2955 113),(R Z4411 u90 90)⟩,⟨⟨(R u15 Z760 15),(R Z5992 u98 98),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2104 u42 42),(R (R Z7521 u24 24) u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3195,Z4853⟩,⟨⟨Z1167,(R (R Z6373 u24 24) u88 88),Z1167,Z1167⟩,(R u113 (R Z2540 u81 81) 113),Z3433,(R (R Z5032 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5087 u78 78) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1295,Z6452,Z1295,Z1295⟩,(R u49 Z2610 49),Z3524⟩,⟨⟨(R u102 Z283 102),Z5485,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1507,Z6807,Z1507,Z1507⟩,(R u127 Z2834 127),Z3774⟩,⟨⟨(R u79 Z555 79),(R Z5697 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1885,(R (R (R Z7315 u24 24) u88 88) u108 108),Z1885,Z1885⟩,(R u63 Z3036 63),(R Z4749 u76 76)⟩,⟨⟨Z937,Z6108,Z937,Z937⟩,⟨Z2229,(R (R (R Z7559 u24 24) u88 88) u108 108),Z2229,Z2229⟩,(R u127 Z3258 127),(R (R (R Z4917 u76 76) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5114 u78 78) u90 90) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1390,Z6576,Z1390,Z1390⟩,(R u100 Z2679 100),Z3613⟩,⟨⟨(R u79 Z335 79),(R Z5518 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6948 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2880,Z3845⟩,⟨⟨(R u15 Z622 15),(R (R Z5746 u109 109) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1977,(R Z7424 u98 98),Z1977,Z1977⟩,Z3092,Z4797⟩,⟨⟨Z1046,(R (R Z6238 u24 24) u88 88),Z1046,Z1046⟩,⟨(R Z2318 u46 46),Z7685,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u127 Z3297 127),(R Z4960 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5325,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1407,(R Z6656 u108 108),Z1407,Z1407⟩,(R u113 Z2738 113),Z3649⟩,⟨⟨(R Z379 u24 24),(R (R Z5541 u90 90) u126 126),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1657 u88 88),(R Z7029 u108 108),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u49 Z2914 49),Z3880⟩,⟨⟨(R u79 Z743 79),(R Z5869 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2050,(R (R Z7506 u24 24) u88 88),Z2050,Z2050⟩,(R Z3123 u108 108),(R Z4820 u90 90)⟩,⟨⟨(R u82 Z1109 82),(R (R Z6349 u24 24) u88 88),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u49 Z2513 49),Z3392,(R Z4989 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5412 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1470,Z6747,Z1470,Z1470⟩,(R u102 Z2782 102),Z3733⟩,⟨⟨Z459,(R (R Z5582 u90 90) u112 112),Z459,Z459⟩,⟨(R Z1787 u36 36),(R (R (R Z7090 u24 24) u88 88) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2966,(R Z4549 u126 126)⟩,⟨⟨(R u15 Z764 15),Z6028,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z2112 106),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3232 63),Z4857⟩,⟨⟨(R Z1179 u88 88),(R (R (R Z6384 u24 24) u88 88) u108 108),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2544 49),Z3452,(R (R Z5051 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5099 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1304,(R Z6474 u108 108),Z1304,Z1304⟩,(R u113 Z2624 113),Z3542⟩,⟨⟨Z300,(R Z5500 u109 109),Z300,Z300⟩,⟨Z1513,(R Z6829 u98 98),Z1513,Z1513⟩,(R u127 Z2846 127),Z3814⟩,⟨⟨Z569,(R Z5707 u126 126),Z569,Z569⟩,⟨(R Z1894 u38 38),(R Z7338 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3050 127),(R (R Z4754 u78 78) u90 90)⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z6120,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2238 u108 108),(R (R Z7566 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3264,(R Z4937 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5137 u78 78) u126 126),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1395,Z6603,Z1395,Z1395⟩,(R u100 Z2690 100),Z3618⟩,⟨⟨(R u79 Z344 79),(R Z5524 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6953 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2885 u24 24),Z3858⟩,⟨⟨Z682,Z5750,Z682,Z682⟩,⟨Z2002,(R (R Z7490 u24 24) u88 88),Z2002,Z2002⟩,Z3097,Z4802⟩,⟨⟨Z1053,Z6268,Z1053,Z1053⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7726 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3318,(R (R Z4965 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5338 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1411 20),(R Z6688 u108 108),(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u113 Z2745 113),Z3680⟩,⟨⟨(R Z404 u88 88),(R Z5564 u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7058 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2930 49),Z3885⟩,⟨⟨(R u79 Z748 79),Z5955,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z2062 100),(R (R Z7511 u24 24) u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u63 Z3136 63),(R Z4824 u90 90)⟩,⟨⟨(R u82 Z1121 82),(R (R Z6356 u24 24) u88 88),(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u49 Z2524 49),Z3397,(R (R Z5001 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5417 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1481,(R (R Z6779 u24 24) u88 88),Z1481,Z1481⟩,Z2792,Z3739⟩,⟨⟨Z471,(R (R Z5586 u90 90) u126 126),Z471,Z471⟩,⟨(R u100 Z1797 100),(R Z7102 u108 108),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2988 u42 42),(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R u15 Z768 15),(R Z6063 u98 98),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R (R Z7537 u24 24) u88 88),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,(R u63 Z3238 63),Z4892⟩,⟨⟨Z1248,(R (R Z6393 u24 24) u88 88),Z1248,Z1248⟩,(R u113 Z2568 113),Z3460,(R (R Z5055 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5103 u78 78) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1366,(R Z6536 u98 98),Z1366,Z1366⟩,(R u113 Z2635 113),Z3575⟩,⟨⟨(R u15 Z309 15),Z5506,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1520,(R (R Z6887 u24 24) u88 88),Z1520,Z1520⟩,(R u127 Z2852 127),Z3823⟩,⟨⟨Z585,Z5729,Z585,Z585⟩,⟨(R Z1923 u109 109),(R (R Z7400 u24 24) u88 88),(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u127 Z3061 127),(R (R Z4767 u78 78) u126 126)⟩,⟨⟨(R u20 Z978 20),Z6136,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2252,(R Z7626 u108 108),Z2252,Z2252⟩,(R u63 Z3268 63),(R (R Z4947 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5145 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1399 20),Z6631,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u49 Z2706 49),Z3633⟩,⟨⟨Z357,(R Z5530 u90 90),Z357,Z357⟩,⟨(R Z1630 u24 24),(R (R Z6958 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2902,Z3864⟩,⟨⟨(R u15 Z728 15),(R (R Z5828 u109 109) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2025,(R (R (R Z7496 u24 24) u88 88) u108 108),Z2025,Z2025⟩,Z3108,(R Z4809 u112 112)⟩,⟨⟨(R Z1074 u81 81),(R (R Z6293 u24 24) u88 88),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7761 u98 98) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3327,(R (R Z4971 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5370,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1417,(R (R Z6717 u24 24) u88 88),Z1417,Z1417⟩,Z2764,Z3701⟩,⟨⟨(R u1 Z414 1),(R Z5574 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z7082 u24 24) u88 88),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u113 Z2946 113),Z4005⟩,⟨⟨(R u79 Z755 79),(R (R Z5975 u24 24) u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z2072 102),(R (R Z7515 u24 24) u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u127 Z3165 127),(R Z4837 u126 126)⟩,⟨⟨Z1148,(R (R (R Z6364 u24 24) u88 88) u98 98),Z1148,Z1148⟩,(R u113 Z2528 113),Z3417,(R Z5009 u76 76)⟩⟩,⟨⟨⟨Z249,(R Z5429 u90 90),Z249,Z249⟩,⟨Z1496,(R (R (R Z6796 u24 24) u88 88) u98 98),Z1496,Z1496⟩,Z2806,Z3759⟩,⟨⟨(R Z484 u42 42),(R Z5647 u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u100 Z1851 100),(R Z7166 u108 108),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u106 Z2994 106),(R Z4738 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6075,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2189,(R (R Z7546 u24 24) u88 88),Z2189,Z2189⟩,(R u127 Z3248 127),(R Z4899 u112 112)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R (R Z6398 u24 24) u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u113 (R u82 Z2574 82) 113),Z3508,(R Z5075 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5084 u78 78) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1291,(R Z6432 u108 108),Z1291,Z1291⟩,(R u49 Z2597 49),Z3517⟩,⟨⟨(R Z271 u38 38),(R Z5459 u109 109),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1503,(R (R Z6803 u24 24) u88 88),Z1503,Z1503⟩,(R u63 Z2824 63),Z3764⟩,⟨⟨(R u15 Z531 15),Z5661,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R (R Z7310 u24 24) u88 88) u98 98),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,(R u63 Z3025 63),(R (R Z4746 u76 76) u109 109)⟩,⟨⟨Z917,Z6091,Z917,Z917⟩,⟨Z2211,(R (R Z7554 u24 24) u88 88),Z2211,Z2211⟩,(R u127 Z3254 127),(R (R Z4906 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5111 u78 78) u90 90) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1376,(R (R Z6552 u98 98) u108 108),Z1376,Z1376⟩,(R u20 Z2660 20),Z3593⟩,⟨⟨(R u79 Z328 79),(R Z5513 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6932 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2870,Z3832⟩,⟨⟨Z591,(R Z5742 u126 126),Z591,Z591⟩,⟨(R u110 (R u102 Z1965 102) 110),(R (R Z7408 u24 24) u88 88),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,Z3086,(R Z4794 u109 109)⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z6152 u108 108),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z7645 u98 98),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,(R u63 Z3273 63),(R (R Z4952 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5190 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1404,Z6647,Z1404,Z1404⟩,(R u113 Z2731 113),Z3642⟩,⟨⟨(R Z376 u24 24),(R (R Z5538 u90 90) u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1653 u88 88),Z6990,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R Z2910 u88 88),Z3875⟩,⟨⟨(R u15 Z738 15),Z5860,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2038,(R (R (R Z7502 u24 24) u88 88) u98 98),Z2038,Z2038⟩,(R Z3120 u108 108),(R Z4814 u90 90)⟩,⟨⟨Z1096,(R Z6332 u108 108),Z1096,Z1096⟩,⟨(R u49 Z2509 49),(R Z7777 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3375,(R (R (R Z4978 u76 76) u90 90) u126 126)⟩⟩,⟨⟨⟨Z194,Z5405,Z194,Z194⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z6734 u24 24) u88 88),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2777 u38 38),Z3726⟩,⟨⟨(R u65 Z440 65),(R (R Z5579 u90 90) u109 109),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1765,(R (R Z7087 u24 24) u88 88),Z1765,Z1765⟩,(R u113 Z2956 113),(R Z4416 u90 90)⟩,⟨⟨(R u15 Z761 15),Z6003,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2105 u42 42),(R (R (R Z7523 u24 24) u88 88) u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R Z3198 u46 46),(R Z4854 u109 109)⟩,⟨⟨Z1168,(R (R Z6375 u24 24) u88 88),Z1168,Z1168⟩,Z2541,Z3434,(R Z5033 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5088 u78 78) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1298,(R Z6456 u98 98),Z1298,Z1298⟩,(R u113 Z2621 113),Z3525⟩,⟨⟨(R u102 Z286 102),(R Z5495 u112 112),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1510,Z6817,Z1510,Z1510⟩,(R u127 Z2837 127),Z3794⟩,⟨⟨(R u79 Z556 79),(R Z5700 u109 109),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1886,(R (R Z7317 u24 24) u88 88),Z1886,Z1886⟩,(R u63 Z3037 63),(R (R Z4750 u76 76) u126 126)⟩,⟨⟨Z943,Z6112,Z943,Z943⟩,⟨Z2230,(R (R (R Z7560 u24 24) u88 88) u108 108),Z2230,Z2230⟩,(R u127 Z3260 127),(R (R Z4918 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5124 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1392,(R Z6584 u108 108),Z1392,Z1392⟩,(R u100 Z2681 100),Z3615⟩,⟨⟨(R u79 Z340 79),(R Z5519 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2882 u24 24),Z3847⟩,⟨⟨(R u15 Z634 15),(R Z5747 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1978,Z7431,Z1978,Z1978⟩,Z3093,(R Z4799 u90 90)⟩,⟨⟨Z1048,(R (R Z6240 u24 24) u88 88),Z1048,Z1048⟩,⟨(R Z2319 u46 46),Z7686,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u127 Z3299 127),(R (R Z4962 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5332 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1408 20),Z6668,(R u20 Z1408 20),(R u20 Z1408 20)⟩,(R u113 Z2739 113),Z3661⟩,⟨⟨(R Z400 u88 88),(R Z5560 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7036,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2920 49),Z3881⟩,⟨⟨(R u79 Z744 79),(R (R Z5870 u112 112) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z7507 u24 24) u88 88) u108 108),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u63 Z3125 63),(R (R Z4821 u90 90) u109 109)⟩,⟨⟨Z1111,(R (R Z6350 u24 24) u88 88),Z1111,Z1111⟩,(R u49 Z2514 49),Z3393,(R Z4991 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5413 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1471,(R (R Z6765 u24 24) u88 88),Z1471,Z1471⟩,Z2783,Z3735⟩,⟨⟨Z460,(R (R (R Z5583 u90 90) u112 112) u126 126),Z460,Z460⟩,⟨(R Z1788 u36 36),(R (R Z7092 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2976,Z4637⟩,⟨⟨(R u15 Z765 15),Z6031,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2113 106),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3233 63),(R Z4858 u126 126)⟩,⟨⟨(R Z1180 u88 88),(R (R Z6389 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2546 49),Z3455,(R (R Z5052 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5100 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1307,(R Z6476 u108 108),Z1307,Z1307⟩,(R u113 Z2632 113),Z3553⟩,⟨⟨(R u15 Z302 15),(R Z5503 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1516,(R Z6846 u98 98),Z1516,Z1516⟩,(R u127 Z2847 127),Z3816⟩,⟨⟨Z579,Z5726,Z579,Z579⟩,⟨(R Z1896 u38 38),(R Z7348 u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3051 127),(R Z4757 u78 78)⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6124,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2240 u108 108),Z7567,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3265 63),(R (R Z4938 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5140 u78 78),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u20 Z1396 20),Z6604,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R Z2695 u84 84),Z3619⟩,⟨⟨(R u79 Z346 79),(R (R Z5527 u90 90) u109 109),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1606,(R (R (R Z6954 u24 24) u88 88) u108 108),Z1606,Z1606⟩,Z2886,Z3860⟩,⟨⟨Z688,(R Z5751 u126 126),Z688,Z688⟩,⟨Z2006,(R (R (R Z7491 u24 24) u88 88) u98 98),Z2006,Z2006⟩,Z3099,Z4805⟩,⟨⟨Z1057,(R Z6276 u108 108),Z1057,Z1057⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7731,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3320,(R (R Z4966 u76 76) u90 90)⟩⟩,⟨⟨⟨Z141,Z5349,Z141,Z141⟩,⟨(R u20 Z1412 20),Z6712,(R u20 Z1412 20),(R u20 Z1412 20)⟩,Z2750,Z3684⟩,⟨⟨(R Z405 u88 88),(R (R Z5565 u90 90) u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7063 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2932 49),Z3886⟩,⟨⟨(R u79 Z750 79),Z5960,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z2063 100),(R (R (R Z7512 u24 24) u88 88) u98 98),(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R u63 Z3138 63),(R (R Z4825 u90 90) u126 126)⟩,⟨⟨(R Z1126 u88 88),(R (R Z6360 u24 24) u88 88),(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R u113 Z2525 113),Z3399,(R Z5004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5420 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1482,(R (R Z6793 u24 24) u88 88),Z1482,Z1482⟩,(R u102 Z2795 102),Z3741⟩,⟨⟨(R Z481 u42 42),Z5595,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u100 Z1799 100),Z7107,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2989 u42 42),(R Z4735 u76 76)⟩,⟨⟨(R u79 Z792 79),(R Z6064 u98 98),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 Z2172 106),(R (R Z7538 u24 24) u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 Z3241 63),(R Z4893 u126 126)⟩,⟨⟨Z1259,(R (R Z6395 u24 24) u88 88),Z1259,Z1259⟩,(R u113 Z2569 113),Z3465,(R (R Z5056 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5104 u78 78) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1369,(R Z6540 u98 98),Z1369,Z1369⟩,(R u113 Z2636 113),Z3578⟩,⟨⟨(R u15 Z314 15),(R Z5507 u126 126),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1528,Z6889,Z1528,Z1528⟩,Z2855,Z3826⟩,⟨⟨Z586,Z5730,Z586,Z586⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,(R u127 Z3062 127),Z4784⟩,⟨⟨(R u20 Z979 20),Z6140,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2261,(R Z7633 u98 98),Z2261,Z2261⟩,(R u63 Z3269 63),(R (R Z4948 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5147 u78 78) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1400,Z6632,Z1400,Z1400⟩,(R u49 Z2707 49),Z3635⟩,⟨⟨Z360,(R (R Z5531 u90 90) u126 126),Z360,Z360⟩,⟨(R Z1631 u24 24),Z6969,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2906,Z3866⟩,⟨⟨(R u15 Z729 15),(R (R Z5834 u112 112) u126 126),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z2027,(R (R Z7498 u24 24) u88 88),Z2027,Z2027⟩,Z3110,Z4810⟩,⟨⟨(R Z1075 u81 81),(R (R Z6294 u24 24) u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2475 u46 46),(R Z7766 u98 98),(R Z2475 u46 46),(R Z2475 u46 46)⟩,Z3328,(R (R Z4973 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5393 u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1427,Z6719,Z1427,Z1427⟩,Z2768,Z3703⟩,⟨⟨(R u1 Z415 1),(R Z5575 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z7083 u24 24) u88 88),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u113 Z2947 113),Z4007⟩,⟨⟨(R u79 Z757 79),(R (R Z5976 u24 24) u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z2075 100),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R Z3175 u109 109) u126 126),(R Z4845 u112 112)⟩,⟨⟨(R Z1151 u24 24),(R (R Z6368 u24 24) u88 88),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u113 Z2530 113),Z3418,(R Z5010 u76 76)⟩⟩,⟨⟨⟨Z258,(R (R Z5430 u90 90) u126 126),Z258,Z258⟩,⟨Z1497,(R (R Z6798 u24 24) u88 88),Z1497,Z1497⟩,(R u63 Z2808 63),Z3760⟩,⟨⟨(R Z485 u42 42),Z5650,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u100 Z1854 100),(R (R Z7293 u24 24) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u106 Z3005 106),(R Z4739 u76 76)⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),Z6076,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90)⟩,⟨Z2191,(R (R (R Z7547 u24 24) u88 88) u108 108),Z2191,Z2191⟩,(R u127 Z3249 127),(R (R Z4900 u112 112) u126 126)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R (R Z6399 u24 24) u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u113 (R u82 Z2576 82) 113),Z3509,(R Z5077 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5085 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1292,Z6444,Z1292,Z1292⟩,(R u49 Z2598 49),Z3521⟩,⟨⟨(R Z272 u38 38),(R Z5463 u126 126),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1504,(R (R Z6804 u24 24) u88 88),Z1504,Z1504⟩,(R u63 Z2826 63),Z3765⟩,⟨⟨(R u79 Z550 79),(R Z5662 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R Z7313 u24 24) u88 88),(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,(R u63 Z3030 63),(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R u20 Z922 20),Z6095,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2212,(R (R Z7555 u24 24) u88 88),Z2212,Z2212⟩,(R u127 Z3255 127),(R (R (R Z4907 u76 76) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5112 u78 78) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1388,(R Z6564 u98 98),Z1388,Z1388⟩,(R u20 Z2665 20),Z3595⟩,⟨⟨(R u79 Z331 79),(R Z5515 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6946 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2871,Z3842⟩,⟨⟨(R u15 Z619 15),(R (R Z5743 u109 109) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R (R Z7409 u24 24) u88 88),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,Z3087,(R Z4795 u112 112)⟩,⟨⟨Z1023,Z6164,Z1023,Z1023⟩,⟨Z2313,(R Z7649 u98 98),Z2313,Z2313⟩,(R u63 Z3274 63),(R Z4954 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5319,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1405 20),Z6648,(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R u113 Z2732 113),Z3645⟩,⟨⟨(R Z377 u24 24),(R Z5539 u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1654 u88 88),(R (R Z6996 u98 98) u108 108),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2911 u88 88),Z3878⟩,⟨⟨(R u15 Z741 15),(R Z5861 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2039,(R (R Z7503 u24 24) u88 88),Z2039,Z2039⟩,(R Z3121 u108 108),(R Z4815 u90 90)⟩,⟨⟨(R u82 Z1107 82),Z6344,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u49 Z2510 49),(R Z7789 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3378,(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5406,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1447,Z6737,Z1447,Z1447⟩,(R Z2778 u38 38),Z3729⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5580 u90 90) u109 109) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1782,(R (R Z7088 u24 24) u88 88),Z1782,Z1782⟩,(R u113 Z2958 113),(R Z4533 u109 109)⟩,⟨⟨(R u15 Z762 15),Z6008,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2107 u42 42),(R (R (R Z7524 u24 24) u88 88) u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R Z3200 u46 46),(R Z4855 u112 112)⟩,⟨⟨(R Z1176 u88 88),(R (R Z6380 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2542 49),Z3437,(R Z5034 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5096 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1300,Z6460,Z1300,Z1300⟩,(R u113 Z2622 113),Z3536⟩,⟨⟨(R u102 Z289 102),Z5497,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1511,(R Z6819 u98 98),Z1511,Z1511⟩,(R u127 Z2840 127),Z3810⟩,⟨⟨(R u79 Z557 79),(R Z5702 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1892 u38 38),(R (R Z7318 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3045 127),(R Z4752 u78 78)⟩,⟨⟨Z960,(R (R Z6114 u24 24) u88 88),Z960,Z960⟩,⟨(R Z2236 u108 108),(R (R Z7564 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3262 127),(R (R Z4919 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5127 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1393,Z6596,Z1393,Z1393⟩,(R u100 Z2685 100),Z3616⟩,⟨⟨(R u79 Z341 79),(R (R Z5520 u90 90) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6950 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2883 u24 24),Z3848⟩,⟨⟨(R u79 Z658 79),(R Z5748 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1990,(R (R Z7448 u98 98) u108 108),Z1990,Z1990⟩,Z3095,Z4800⟩,⟨⟨Z1051,Z6248,Z1051,Z1051⟩,⟨Z2401,Z7687,Z2401,Z2401⟩,(R (R Z3316 u112 112) u126 126),(R Z4963 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5336 u90 90) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1409 20),Z6672,(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R u113 Z2743 113),Z3665⟩,⟨⟨(R Z402 u88 88),(R (R Z5562 u90 90) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7054 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2921 49),Z3882⟩,⟨⟨(R u79 Z746 79),(R Z5872 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 (R u100 Z2057 100) 102),(R (R Z7509 u24 24) u88 88),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,(R u63 Z3127 63),(R (R Z4822 u90 90) u112 112)⟩,⟨⟨(R u82 Z1119 82),(R (R Z6352 u24 24) u88 88),(R u82 Z1119 82),(R u82 Z1119 82)⟩,(R u49 Z2515 49),Z3394,(R Z4999 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5415,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1478,Z6767,Z1478,Z1478⟩,(R u102 Z2789 102),Z3737⟩,⟨⟨Z465,(R Z5584 u90 90),Z465,Z465⟩,⟨(R Z1789 u36 36),(R (R Z7093 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2978,(R Z4713 u112 112)⟩,⟨⟨(R u15 Z766 15),Z6032,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2135 u109 109),(R (R (R Z7530 u24 24) u88 88) u98 98),(R Z2135 u109 109),(R Z2135 u109 109)⟩,(R u63 Z3234 63),(R Z4882 u126 126)⟩,⟨⟨Z1235,(R (R Z6391 u24 24) u88 88),Z1235,Z1235⟩,(R u49 Z2547 49),Z3456,(R (R (R Z5053 u76 76) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5101 u78 78) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1341,Z6492,Z1341,Z1341⟩,(R u113 Z2633 113),Z3560⟩,⟨⟨(R u15 Z305 15),(R Z5504 u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1518,(R Z6847 u98 98),Z1518,Z1518⟩,(R u127 Z2849 127),Z3817⟩,⟨⟨Z580,(R Z5727 u109 109),Z580,Z580⟩,⟨(R u102 Z1900 102),(R (R Z7398 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3056 127),(R Z4762 u78 78)⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z6128,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2248,Z7575,Z2248,Z2248⟩,(R u63 Z3266 63),(R Z4944 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5143 u78 78) u109 109),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1397,(R Z6612 u108 108),Z1397,Z1397⟩,Z2700,Z3620⟩,⟨⟨Z353,(R (R Z5528 u90 90) u112 112),Z353,Z353⟩,⟨(R Z1627 u24 24),(R (R Z6956 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2891,Z3861⟩,⟨⟨(R Z694 u46 46),(R Z5752 u126 126),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z2016,(R (R Z7493 u24 24) u88 88),Z2016,Z2016⟩,Z3101,Z4807⟩,⟨⟨Z1058,Z6288,Z1058,Z1058⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7736 u98 98) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3324,(R (R Z4967 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z5365,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1413,Z6713,Z1413,Z1413⟩,Z2753,Z3691⟩,⟨⟨Z406,(R (R Z5572 u90 90) u109 109),Z406,Z406⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7067,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2940 113),(R Z3993 u90 90)⟩,⟨⟨(R u79 Z751 79),(R (R Z5973 u24 24) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R u100 Z2068 100) 102),(R (R Z7513 u24 24) u88 88),(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,(R u63 Z3140 63),Z4835⟩,⟨⟨Z1129,(R (R (R Z6362 u24 24) u88 88) u98 98),Z1129,Z1129⟩,(R u113 Z2526 113),Z3412,(R (R Z5007 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5427 u90 90) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1494,(R (R Z6794 u24 24) u88 88),Z1494,Z1494⟩,(R u102 Z2798 102),Z3756⟩,⟨⟨(R Z482 u42 42),Z5606,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1817,Z7115,Z1817,Z1817⟩,(R Z2990 u42 42),(R Z4736 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6067,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R (R Z7544 u24 24) u88 88),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,(R u63 Z3245 63),(R Z4895 u109 109)⟩,⟨⟨Z1260,(R (R Z6396 u24 24) u88 88),Z1260,Z1260⟩,(R u113 (R u82 Z2571 82) 113),Z3467,(R Z5073 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z5107 u78 78) u90 90),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1370,(R Z6543 u98 98),Z1370,Z1370⟩,Z2647,Z3587⟩,⟨⟨(R u15 Z315 15),(R Z5508 u126 126),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R Z6896 u108 108),(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,Z2859,Z3829⟩,⟨⟨Z587,(R Z5731 u126 126),Z587,Z587⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R Z7403 u24 24) u88 88),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,(R u127 Z3063 127),(R Z4785 u90 90)⟩,⟨⟨(R u20 Z980 20),Z6143,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z7638 u108 108),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,(R u63 Z3270 63),(R Z4949 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5180 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1401,(R Z6635 u108 108),Z1401,Z1401⟩,(R u49 Z2718 49),Z3637⟩,⟨⟨Z364,(R Z5534 u90 90),Z364,Z364⟩,⟨Z1644,(R Z6972 u98 98),Z1644,Z1644⟩,(R Z2907 u88 88),Z3868⟩,⟨⟨(R u15 Z731 15),(R Z5836 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2028,(R (R Z7499 u24 24) u88 88),Z2028,Z2028⟩,Z3112,Z4811⟩,⟨⟨Z1076,(R Z6312 u98 98),Z1076,Z1076⟩,⟨(R Z2477 u46 46),(R Z7767 u98 98),(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3352,(R (R (R Z4975 u76 76) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5394,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6726 u108 108),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R Z2774 u38 38),Z3716⟩,⟨⟨(R u1 Z426 1),(R (R Z5576 u90 90) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7084 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2952 113),(R (R Z4067 u76 76) u90 90)⟩,⟨⟨Z758,Z5984,Z758,Z758⟩,⟨Z2083,(R (R Z7519 u24 24) u88 88),Z2083,Z2083⟩,Z3182,Z4846⟩,⟨⟨(R Z1153 u24 24),(R (R Z6370 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2531 113),Z3420,(R (R Z5011 u76 76) u126 126)⟩⟩,⟨⟨⟨Z261,(R Z5439 u112 112),Z261,Z261⟩,⟨Z1499,(R (R Z6799 u24 24) u88 88),Z1499,Z1499⟩,(R u63 Z2811 63),Z3761⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z5651 u126 126),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u100 Z1863 100),(R (R Z7307 u24 24) u88 88),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R (R Z3013 u90 90) u126 126),(R Z4740 u76 76)⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),Z6079,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90)⟩,⟨Z2192,(R (R Z7549 u24 24) u88 88),Z2192,Z2192⟩,(R u127 Z3250 127),Z4901⟩,⟨⟨(R (R Z1286 u81 81) u90 90),(R (R Z6400 u24 24) u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2594,Z3510,(R Z5080 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5086 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1294,Z6448,Z1294,Z1294⟩,(R u49 Z2606 49),Z3522⟩,⟨⟨(R Z273 u38 38),(R Z5484 u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1506,(R (R Z6805 u24 24) u88 88),Z1506,Z1506⟩,Z2829,Z3773⟩,⟨⟨(R u79 Z551 79),Z5695,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1871,(R (R Z7314 u24 24) u88 88),Z1871,Z1871⟩,(R u63 Z3031 63),(R Z4748 u76 76)⟩,⟨⟨(R u20 Z924 20),Z6100,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2214,(R (R (R Z7558 u24 24) u88 88) u108 108),Z2214,Z2214⟩,(R u127 Z3257 127),(R (R Z4910 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5113 u78 78) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1389,(R Z6568 u98 98),Z1389,Z1389⟩,(R Z2668 u36 36),Z3596⟩,⟨⟨(R u79 Z334 79),(R (R Z5517 u90 90) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6947 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2873,Z3843⟩,⟨⟨(R u15 Z621 15),(R Z5744 u109 109),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 (R Z1973 u98 98) 102),(R (R Z7410 u24 24) u88 88),(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,Z3091,Z4796⟩,⟨⟨Z1044,Z6168,Z1044,Z1044⟩,⟨(R Z2316 u46 46),(R Z7668 u108 108),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u127 Z3295 127),(R Z4958 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5323 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1406,Z6652,Z1406,Z1406⟩,(R u113 Z2733 113),Z3647⟩,⟨⟨(R Z378 u24 24),(R Z5540 u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1656 u88 88),(R Z7004 u108 108),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2912,Z3879⟩,⟨⟨(R u79 Z742 79),(R (R Z5864 u109 109) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2040,(R (R Z7505 u24 24) u88 88),Z2040,Z2040⟩,(R Z3122 u108 108),(R Z4818 u90 90)⟩,⟨⟨(R u82 Z1108 82),Z6348,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u49 Z2511 49),Z7852,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3380,(R Z4988 u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5409 u109 109),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1452,Z6746,Z1452,Z1452⟩,(R Z2779 u38 38),Z3730⟩,⟨⟨(R u65 Z452 65),(R (R Z5581 u90 90) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1786 u36 36),(R (R Z7089 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2965,(R Z4535 u109 109)⟩,⟨⟨(R u15 Z763 15),(R Z6012 u108 108),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2108 u42 42),(R (R (R (R Z7526 u24 24) u88 88) u98 98) u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R Z3201 u46 46),Z4856⟩,⟨⟨(R Z1177 u88 88),(R (R (R Z6383 u24 24) u88 88) u108 108),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u49 Z2543 49),Z3451,(R Z5044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5098 u78 78) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1301,Z6472,Z1301,Z1301⟩,(R u113 Z2623 113),Z3540⟩,⟨⟨(R u102 Z292 102),(R (R Z5499 u109 109) u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1512,Z6826,Z1512,Z1512⟩,(R u127 Z2841 127),Z3813⟩,⟨⟨Z567,(R (R Z5704 u112 112) u126 126),Z567,Z567⟩,⟨(R Z1893 u38 38),(R (R Z7319 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3049 127),(R Z4753 u78 78)⟩,⟨⟨Z961,(R (R Z6116 u24 24) u88 88),Z961,Z961⟩,⟨(R Z2237 u108 108),(R (R Z7565 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3263 127),(R (R (R Z4920 u76 76) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5135 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1394,Z6600,Z1394,Z1394⟩,(R u100 Z2687 100),Z3617⟩,⟨⟨(R u79 Z343 79),(R Z5521 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6952 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2884 u24 24),Z3854⟩,⟨⟨Z676,(R (R Z5749 u112 112) u126 126),Z676,Z676⟩,⟨Z2001,(R (R Z7489 u24 24) u88 88),Z2001,Z2001⟩,Z3096,Z4801⟩,⟨⟨Z1052,(R Z6256 u98 98),Z1052,Z1052⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7724 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3317,(R Z4964 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5337 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1410,(R Z6684 u108 108),Z1410,Z1410⟩,(R u113 Z2744 113),Z3666⟩,⟨⟨(R Z403 u88 88),(R Z5563 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7056,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2927 49),Z3883⟩,⟨⟨(R u79 Z747 79),(R Z5934 u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z2059 102),(R (R Z7510 u24 24) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u63 Z3128 63),(R Z4823 u90 90)⟩,⟨⟨(R u82 Z1120 82),(R (R Z6354 u24 24) u88 88),(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R u49 Z2518 49),Z3395,(R Z5000 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5416 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1480,Z6768,Z1480,Z1480⟩,(R u102 Z2791 102),Z3738⟩,⟨⟨Z470,(R (R Z5585 u90 90) u126 126),Z470,Z470⟩,⟨(R u100 Z1796 100),(R (R Z7094 u24 24) u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2986 u42 42),(R Z4715 u112 112)⟩,⟨⟨(R u15 Z767 15),(R (R Z6048 u24 24) u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u110 (R u106 Z2168 106) 110),(R (R Z7533 u24 24) u88 88),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,(R u63 Z3237 63),(R Z4890 u112 112)⟩,⟨⟨Z1236,(R (R Z6392 u24 24) u88 88),Z1236,Z1236⟩,(R u49 Z2549 49),Z3458,(R Z5054 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5102 u78 78) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1364,Z6532,Z1364,Z1364⟩,(R u113 Z2634 113),Z3572⟩,⟨⟨(R u15 Z308 15),(R (R Z5505 u112 112) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1519,Z6885,Z1519,Z1519⟩,(R u127 Z2850 127),Z3820⟩,⟨⟨Z581,(R Z5728 u112 112),Z581,Z581⟩,⟨(R u102 Z1901 102),(R (R Z7399 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3057 127),(R (R Z4764 u78 78) u112 112)⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z6132 u98 98),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2249,(R Z7583 u108 108),Z2249,Z2249⟩,(R u63 Z3267 63),(R Z4946 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5144 u78 78) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1398,Z6628,Z1398,Z1398⟩,(R u49 Z2701 49),Z3632⟩,⟨⟨Z354,(R Z5529 u90 90),Z354,Z354⟩,⟨Z1629,(R (R Z6957 u24 24) u88 88),Z1629,Z1629⟩,Z2896,Z3863⟩,⟨⟨(R Z695 u46 46),Z5826,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z2024,(R (R Z7494 u24 24) u88 88),Z2024,Z2024⟩,Z3106,(R Z4808 u109 109)⟩,⟨⟨(R Z1072 u81 81),Z6292,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7743 u98 98) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3325,(R (R Z4968 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z5368 u109 109),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u20 Z1414 20),Z6715,(R u20 Z1414 20),(R u20 Z1414 20)⟩,Z2755,Z3697⟩,⟨⟨(R u1 Z408 1),(R (R Z5573 u90 90) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7068 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2943 113),(R Z3995 u90 90)⟩,⟨⟨(R u79 Z753 79),(R (R Z5974 u24 24) u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R (R Z7514 u24 24) u88 88),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,(R u127 Z3163 127),Z4836⟩,⟨⟨Z1142,(R (R (R Z6363 u24 24) u88 88) u98 98),Z1142,Z1142⟩,(R u113 Z2527 113),Z3413,(R (R Z5008 u76 76) u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5428 u90 90),Z247,Z247⟩,⟨Z1495,(R (R Z6795 u24 24) u88 88),Z1495,Z1495⟩,(R Z2801 u126 126),Z3758⟩,⟨⟨(R Z483 u42 42),(R Z5639 u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u100 Z1850 100),(R Z7123 u108 108),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R Z2991 u42 42),(R (R Z4737 u76 76) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6071,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z7545 u24 24) u88 88),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,(R u63 Z3247 63),(R Z4898 u112 112)⟩,⟨⟨Z1274,(R (R Z6397 u24 24) u88 88),Z1274,Z1274⟩,(R u113 Z2572 113),Z3498,(R (R Z5074 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5109 u78 78) u90 90),Z35,Z35⟩,⟨Z1371,(R Z6544 u98 98),Z1371,Z1371⟩,Z2652,Z3589⟩,⟨⟨(R u15 Z318 15),(R Z5509 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R Z6918 u24 24) u88 88),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,Z2860,Z3830⟩,⟨⟨Z588,(R Z5739 u112 112),Z588,Z588⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z7404 u24 24) u88 88),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,Z3071,Z4791⟩,⟨⟨(R u20 Z990 20),Z6144,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z2264 u36 36) u42 42),Z7640,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,(R u63 Z3271 63),(R Z4950 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5187 u78 78) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1402 20),(R Z6636 u108 108),(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u49 Z2719 49),Z3639⟩,⟨⟨Z366,(R Z5536 u90 90),Z366,Z366⟩,⟨Z1645,(R Z6977 u108 108),Z1645,Z1645⟩,(R Z2908 u88 88),Z3873⟩,⟨⟨(R u15 Z732 15),(R (R Z5853 u109 109) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2029,(R (R Z7500 u24 24) u88 88),Z2029,Z2029⟩,Z3115,(R Z4812 u126 126)⟩,⟨⟨Z1085,Z6324,Z1085,Z1085⟩,⟨(R Z2478 u46 46),(R Z7768 u98 98),(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3359,(R (R Z4976 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z5395,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6729,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2775,Z3719⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5577 u90 90) u109 109) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z7085 u24 24) u88 88) u98 98),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u113 Z2953 113),(R Z4409 u90 90)⟩,⟨⟨(R u15 Z759 15),Z5988,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2095,(R (R Z7520 u24 24) u88 88),Z2095,Z2095⟩,Z3188,Z4851⟩,⟨⟨(R Z1154 u24 24),(R (R Z6372 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2534 113),Z3432,(R Z5030 u76 76)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5450 u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1500,(R (R Z6800 u24 24) u88 88),Z1500,Z1500⟩,(R u63 Z2814 63),Z3762⟩,⟨⟨(R u15 Z518 15),(R Z5658 u109 109),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R Z7308 u24 24) u88 88),(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,Z3018,(R Z4743 u76 76)⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R Z6083 u108 108),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨Z2193,(R (R Z7550 u24 24) u88 88),Z2193,Z2193⟩,(R u127 Z3251 127),(R Z4902 u126 126)⟩,⟨⟨(R Z1287 u81 81),(R Z6412 u98 98),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u49 Z2595 49),Z3512,(R Z5082 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19486 ok19486)
