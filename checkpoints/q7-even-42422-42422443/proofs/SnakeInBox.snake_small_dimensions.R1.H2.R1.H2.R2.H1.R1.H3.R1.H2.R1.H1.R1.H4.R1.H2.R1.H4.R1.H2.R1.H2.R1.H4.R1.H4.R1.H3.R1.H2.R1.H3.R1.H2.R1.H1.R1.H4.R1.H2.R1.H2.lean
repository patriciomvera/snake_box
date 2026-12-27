import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s28075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 118758664798250) (lf 57349)) (node (lf 3825524745) (lf 105559559241744) (lf 3825524745) (lf 3825524745)) (node (lf 1810573) (lf 1004393985495842824) (lf 1810573) (lf 1810573)) (node (lf 136355885498596) (lf 7748461248061741924360) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11476787339) (lf 107215269134360) (lf 120960775323708) (lf 11476787339)) (node (lf 3959873587) (lf 6443089944) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 1044957719029415956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 801717703512834060) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 95668451278894) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639513) (lf 1134992876326617116) (lf 8120639513) (lf 8120639513)) (node (lf 1990851) (lf 122608700391484) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 8560117993903508357140) (lf 8657969249) (lf 8657969249))) (node (node (lf 270359) (lf 117660831318102) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 981886979791339578) (lf 1597507) (lf 1597507)) (node (lf 68727060930605) (lf 1099000919389798492) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408193) (lf 111055640952868) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1044932977064640562) (lf 1335435)) (node (lf 102816082665643) (lf 819740897712504856) (lf 102816082665643) (lf 102816082665643)) (node (lf 63227757748243) (lf 990866691188293640) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781975) (lf 972885280778911752) (lf 16577781975) (lf 16577781975))) (node (node (lf 11610988683) (lf 138551552344088) (lf 8707809066472044118084) (lf 11610988683)) (node (lf 4094058517) (lf 1135026961187029016) (lf 4094058517) (lf 4094058517)) (node (lf 51133398294557) (lf 122609640030244) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 1062968268711362572) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759285257) (lf 1135014320695902262) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 1116987273641574444) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443613413) (lf 1004418178778546244) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 8560199058696801173524) (lf 3178765) (lf 3178765))) (node (node (lf 1269903) (lf 1135043458626453624) (lf 1269903) (lf 1269903)) (node (lf 1613957) (lf 963875879816708160) (lf 1613957) (lf 1613957)) (node (lf 7584211047) (lf 9002641686692668473352) (lf 7584211047) (lf 7584211047)) (node (lf 3244363) (lf 1098993765584617508) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 100066497314832) (lf 1044936275599523896) (lf 9463472261)) (node (lf 59926403964941) (lf 94564442800152) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158293) (lf 1004410478438940684) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 8707908112678497615880) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9346855575561) (lf 981874339434151964) (lf 990910679370924114) (lf 9346855575561)) (node (lf 11363716799950966112276) (lf 819740899725983772) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 794719) (lf 1004411579695415334) (lf 794719) (lf 794719)) (node (lf 1056831) (lf 1098959680723779604) (lf 1056831) (lf 1056831))) (node (node (lf 12550643867) (lf 105564055699520) (lf 12550643867) (lf 12550643867)) (node (lf 8389107771) (lf 1135001672419770412) (lf 8389107771) (lf 8389107771)) (node (lf 15503777959) (lf 1044943972181205062) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 801731996492808228) (lf 3490077) (lf 3490077))) (node (node (lf 6509830161) (lf 837755296490422288) (lf 6509830161) (lf 6509830161)) (node (lf 14564253833) (lf 117654187327566) (lf 14564253833) (lf 14564253833)) (node (lf 7852679251) (lf 74770817515528) (lf 7852679251) (lf 7852679251)) (node (lf 3539287) (lf 8560090982201348735014) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355901063) (lf 10939662352) (lf 9002956965054864048184) (lf 13355901063)) (node (lf 11745452199) (lf 1135007169977434136) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061571270) (lf 1004396185324437524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9187586568371679461560) (lf 76969840771084) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013723795) (lf 107213927219244) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 963856087936253980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 122610043469874) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 8560054943508725055508) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663780156267462668) (lf 13087014990) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 100062001266742) (lf 516155) (lf 516155)) (node (lf 7449960523) (lf 122610043732050) (lf 7449960523) (lf 7449960523)) (node (lf 3506479) (lf 828760191729549348) (lf 3506479) (lf 3506479))) (node (node (lf 1368103) (lf 1135001672419213328) (lf 1368103) (lf 1368103)) (node (lf 12175328519691862294538) (lf 138546787516500) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2007157) (lf 8707610875103090622472) (lf 2007157) (lf 2007157)) (node (lf 3309923) (lf 972888581327110182) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 155659) (lf 3506553) (lf 1098971775351881770) (lf 155659)) (node (lf 7046897701) (lf 6443089936) (lf 7046897701) (lf 7046897701)) (node (lf 61028197556295) (lf 74771019038728) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147507) (lf 8707691939896383438856) (lf 8121147507) (lf 8121147507))) (node (node (lf 1155085) (lf 5637693464) (lf 1044956066809086012) (lf 1155085)) (node (lf 63225878470707) (lf 119852807913496) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003407855819) (lf 122606686879780) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 972878683977482252) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10470203524) (lf 1135002774548742190) (lf 10470203524) (lf 10470203524)) (node (lf 8120639513) (lf 819749697698054188) (lf 8120639513) (lf 8120639513)) (node (lf 7315726437) (lf 14967046204) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 891794094777925652) (lf 17249050817) (lf 17249050817))) (node (node (lf 221199) (lf 119857707090010) (lf 221199) (lf 221199)) (node (lf 680003) (lf 105558754050112) (lf 680003) (lf 680003)) (node (lf 13429788191944845590572) (lf 1099005867393450088) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522881) (lf 127550328635428) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 107214061027363) (lf 9002893911361545863218) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 963856087935844376) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 1062972116733624328) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 9002902895471056437256) (lf 2039929) (lf 2039929))) (node (node (lf 11611119757) (lf 878297595318222876) (lf 8560280149878373056580) (lf 11611119757)) (node (lf 7852154901) (lf 136347495825432) (lf 7852154901) (lf 7852154901)) (node (lf 68725987057693) (lf 122610311200804) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 9003056020057410568204) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428896601853558792) (lf 963877535123947578) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260044443) (lf 94565516869676) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274567) (lf 1004423676336767044) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 8707809040083765051412) (lf 3440913) (lf 3440913))) (node (node (lf 1826967) (lf 100059182202896) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854511682) (lf 9298140903429819285568) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449731119) (lf 6789068426640514777096) (lf 7449731119) (lf 7449731119)) (node (lf 3359055) (lf 134154915053604) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221666949) (lf 105557411520528) (lf 972885284000137272) (lf 13221666949)) (node (lf 59927477723149) (lf 819750793317302296) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135043605) (lf 945832893937762316) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283625) (lf 6124985642184786214924) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1224996691971784712) (lf 89620667564060) (lf 9003002015344788996178) (lf 1224996691971784712)) (node (lf 93696104730989123407757334) (lf 8043618171436002656284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 1004423674323501094) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 7231871355800711905300) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 107215269396544) (lf 12550627467) (lf 12550627467)) (node (lf 4362575917) (lf 95663149400110) (lf 4362575917) (lf 4362575917)) (node (lf 7584161895) (lf 1004418179181199434) (lf 7584161895) (lf 7584161895)) (node (lf 3473695) (lf 909818389160312868) (lf 3473695) (lf 3473695))) (node (node (lf 303139) (lf 85768349646864) (lf 303139) (lf 303139)) (node (lf 15638143173) (lf 138546787385422) (lf 15638143173) (lf 15638143173)) (node (lf 8255332403) (lf 990866690986508296) (lf 8255332403) (lf 8255332403)) (node (lf 3244381) (lf 972878685722312742) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1140924423) (lf 138551552344080) (lf 1098997068683182136) (lf 1140924423)) (node (lf 16040452263) (lf 102262098051096) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 122605479100436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 1044912086343516172) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 1135014320024813612) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 1134992876326469660) (lf 3825655833) (lf 3825655833)) (node (lf 1892581) (lf 101161445589048) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 801722101559345172) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230797) (lf 117660831105108) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 1116992771199991862) (lf 1564859) (lf 1564859)) (node (lf 16040960235) (lf 1099000918718709842) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 990889780730806308) (lf 3359031) (lf 3359031))) (node (node (lf 100617059360903) (lf 1116988373152940048) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663173) (lf 1117012562409160794) (lf 1663173) (lf 1663173)) (node (lf 68727597867093) (lf 972870987127537672) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178861) (lf 1098997067475222566) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 9003056036550084984874) (lf 1204357)) (node (lf 1400875) (lf 7516880912) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 1004410478170505224) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896983) (lf 909801896486076424) (lf 7986896983) (lf 7986896983))) (node (node (lf 24740957921293) (lf 119857706909720) (lf 1099005860212703292) (lf 24740957921293)) (node (lf 1089971177395601554) (lf 138546787287064) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675162) (lf 6375833636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492573) (lf 1044912086343712780) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5838659603) (lf 107214598209590) (lf 5838659603) (lf 5838659603)) (node (lf 136352328261814) (lf 837764096207568940) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852630117) (lf 127558314950716) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 1062930883168141332) (lf 3187075) (lf 3187075))) (node (node (lf 778263) (lf 10939662432) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 1116998268757852224) (lf 1728707) (lf 1728707)) (node (lf 15906726061) (lf 6124949611188743929864) (lf 15906726061) (lf 15906726061)) (node (lf 3260741) (lf 118760409694244) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 119859854393379) (lf 9003001997752602951730) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 1116978477548142616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1089988771729391762) (lf 666609717040283660) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306077753) (lf 8117513223126915891208) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 878304192388087836) (lf 9003074065242245660740) (lf 3154255887)) (node (lf 3825508373) (lf 774704903049543708) (lf 3825508373) (lf 3825508373)) (node (lf 12839492374438441861148) (lf 134148203995172) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606975708) (lf 828743699055018004) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946378259) (lf 102265521045562) (lf 1946378259) (lf 1946378259)) (node (lf 1126004372998013082) (lf 963864885774172204) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6912794663) (lf 1098986069003329604) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 1098997066267262996) (lf 3326229) (lf 3326229))) (node (node (lf 2214830105) (lf 5637341200) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 1116998268758130752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856946281) (lf 8117233999950018412552) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195219) (lf 1062977062656868388) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4764917767) (lf 13086867472) (lf 972886383511781432) (lf 4764917767)) (node (lf 130303739125901) (lf 95663954444312) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308438262509764628) (lf 990868890211549196) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905641238713) (lf 7748299120674179547148) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570207763) (lf 783720904101576748) (lf 1099005866923688040) (lf 5570207763)) (node (lf 101717107859607) (lf 864776895597117468) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348640) (lf 1004418177033715754) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105595) (lf 8560036929110215540756) (lf 2105595) (lf 2105595))) (node (node (lf 51129505521677) (lf 1116998271643877440) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311917) (lf 95665028497454) (lf 68723839311917) (lf 68723839311917)) (node (lf 13282196226605860044900) (lf 1004423676739420234) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 1062940778772611108) (lf 3162411) (lf 3162411))) (node (node (lf 1368227) (lf 819749693805658128) (lf 1368227) (lf 1368227)) (node (lf 15638143113) (lf 1135024762163740756) (lf 15638143113) (lf 15638143113)) (node (lf 16443662547) (lf 6272640657369000624136) (lf 16443662547) (lf 16443662547)) (node (lf 3408225) (lf 118758396362790) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1138699) (lf 107213926793240) (lf 9003056044246666379320) (lf 1138699)) (node (lf 8781505959233624260750) (lf 963875879145439256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 1004411578487455764) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255266875) (lf 972868788372684812) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946361877) (lf 107214061289518) (lf 1946361877) (lf 1946361877)) (node (lf 3825655833) (lf 85769423847452) (lf 3825655833) (lf 3825655833)) (node (lf 1876131) (lf 1004413779926663224) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 8560090972305744085012) (lf 2105473) (lf 2105473))) (node (node (lf 121506572181645) (lf 6443139107) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238779568160) (lf 9150449853951027707962) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943819) (lf 127558315868264) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 882806686598234148) (lf 3359035) (lf 3359035))) (node (node (lf 819750800901554310) (lf 102259816349712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832722117) (lf 122605479125012) (lf 14832722117) (lf 14832722117)) (node (lf 68727329300565) (lf 801715504489578504) (lf 68727329300565) (lf 68727329300565)) (node (lf 3285391) (lf 9003056034351061729318) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 9002839868166017318962) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 138546787385360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 63228026200147) (lf 1004413776705437704) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130775) (lf 1044909887320457224) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887652997285959254020) (lf 10939662360) (lf 8117477227315245695044) (lf 9887652997285959254020)) (node (lf 3825623077) (lf 1135024762163740696) (lf 3825623077) (lf 3825623077)) (node (lf 53332555817045) (lf 108858027065380) (lf 53332555817045) (lf 53332555817045)) (node (lf 68726792364093) (lf 972892977628856332) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159239) (lf 100066497658934) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 864785692898099244) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 134155384815676) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 8117450179329202356244) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 138551552344160) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 105559559405632) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980484269) (lf 7231754255613330292744) (lf 16980484269) (lf 16980484269)) (node (lf 3211591) (lf 1098986069003108388) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 89620666875920) (lf 909828284765143096) (lf 4630618117)) (node (lf 24741897609229) (lf 837764092583575576) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045651) (lf 1004393985764278284) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872496543863466164280) (lf 1062968268442927112) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5301985295) (lf 107212853329948) (lf 8117513259410799607882) (lf 5301985295)) (node (lf 7852236837) (lf 774704905331245084) (lf 7852236837) (lf 7852236837)) (node (lf 139103053766813) (lf 1004403883113906214) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 118757188206612) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 105558351282211) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 94565516967980) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911047) (lf 118760544133190) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 8707908119275567382548) (lf 3490073) (lf 3490073))) (node (node (lf 2214797329) (lf 7516389392) (lf 2214797329) (lf 2214797329)) (node (lf 1777863) (lf 119852807913550) (lf 1777863) (lf 1777863)) (node (lf 1657395039200723052) (lf 747672307484622856) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3424597) (lf 8560054953404329705510) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208302727) (lf 119857706909712) (lf 8117477220718175928376) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 100061195714584) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248672278) (lf 1098955282677751820) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136904835801273) (lf 9002677717688710758412) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10134659219) (lf 107213927120940) (lf 9003074085033454960744) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 864776897878818844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 122607492366386) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 6789167512429386874900) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569869) (lf 13086916686) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107741) (lf 9150449851752004452406) (lf 8389107741) (lf 8389107741)) (node (lf 1925227) (lf 1062972121162809418) (lf 1925227) (lf 1925227)) (node (lf 3375405) (lf 118758664650788) (lf 3375405) (lf 3375405))) (node (node (lf 3020201989) (lf 981879282806915088) (lf 3020201989) (lf 3020201989)) (node (lf 50033081278475) (lf 7516979284) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846315731) (lf 7231871349203642138632) (lf 16846315731) (lf 16846315731)) (node (lf 3514795) (lf 1098969576328626214) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033517067) (lf 102258473984024) (lf 1098986069003108412) (lf 5033517067)) (node (lf 1425580) (lf 1116998268757737496) (lf 1425580) (lf 1425580)) (node (lf 50033349713947) (lf 118757188689940) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599019) (lf 765688906493804556) (lf 16980599019) (lf 16980599019))) (node (node (lf 5704458261) (lf 963877534318641198) (lf 5704458261) (lf 5704458261)) (node (lf 4362543129) (lf 981870487116922908) (lf 4362543129) (lf 4362543129)) (node (lf 1892515) (lf 1004423675531460664) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 7231952420594004721684) (lf 8658067521) (lf 8658067521))) (node (node (lf 990879889489084556) (lf 136352529055828) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705568800) (lf 102261024522298) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772246187) (lf 1044956066809110620) (lf 15772246187) (lf 15772246187)) (node (lf 3522875) (lf 1044936275599491108) (lf 3522875) (lf 3522875))) (node (node (lf 8486322024707295297670) (lf 105558351282192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810629) (lf 1004379691844468744) (lf 1810629) (lf 1810629)) (node (lf 139104933028069) (lf 9002812823478508863496) (lf 139104933028069) (lf 139104933028069)) (node (lf 3482023) (lf 828755793951522858) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 990885382684377130) (lf 90117)) (node (lf 7046897703) (lf 105560632983568) (lf 7046897703) (lf 7046897703)) (node (lf 1941645) (lf 1004396184519131144) (lf 1941645) (lf 1941645)) (node (lf 138554908754148) (lf 972878683709046792) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11476885643) (lf 13086867480) (lf 127557845188668) (lf 11476885643)) (node (lf 3959840787) (lf 7516831768) (lf 3959840787) (lf 3959840787)) (node (lf 104576584825608357357895706) (lf 1062972117538930708) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 8560090967907697573900) (lf 16846250203) (lf 16846250203))) (node (node (lf 10470203538) (lf 107214061568046) (lf 10470203538) (lf 10470203538)) (node (lf 4362543129) (lf 1116978477548830748) (lf 4362543129) (lf 4362543129)) (node (lf 1990819) (lf 122608834625596) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 8707691946493453205524) (lf 8657969217) (lf 8657969217))) (node (node (lf 270351) (lf 1135024766928781398) (lf 270351) (lf 270351)) (node (lf 565315) (lf 9298140900131284402234) (lf 565315) (lf 565315)) (node (lf 110016824881924623630630956) (lf 1062977062656868447) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440961) (lf 115454224334884) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3441023) (lf 1062947375842558002) (lf 1597579)) (node (lf 129204361732267) (lf 864776894657298456) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222141603906) (lf 1004423672310235144) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 8117450172732132589576) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293049477) (lf 774708756574732316) (lf 9002956971651933814852) (lf 95118293049477)) (node (lf 7852236851) (lf 7516979224) (lf 7852236851) (lf 7852236851)) (node (lf 68725718605853) (lf 14496292900) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 1098997065730392076) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84626873552489231146975240) (lf 864793393975787578) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 963864884029325356) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676933) (lf 118760409915460) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 972892978165727252) (lf 3244301) (lf 3244301))) (node (node (lf 1564827) (lf 85763786211344) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 981890278326222912) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 666607514057605128) (lf 7584211023) (lf 7584211023)) (node (lf 3260747) (lf 120960775323684) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000343173) (lf 107214597963792) (lf 1062950674377441336) (lf 10000343173)) (node (lf 33538124849165) (lf 94565516541976) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045637) (lf 891789698409218060) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 9003056017858387312648) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 18143082815497) (lf 981891931620196380) (lf 1098997070428012626) (lf 18143082815497)) (node (lf 1499191) (lf 7084387479601361141788) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 1004413778718703654) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 6567788569145960087572) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 107215269298240) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 9298276000423524368428) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076870068535266164902) (lf 1044957722384859206) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 828753594659684388) (lf 3522845) (lf 3522845))) (node (node (lf 6510092321) (lf 864776894657298448) (lf 6510092321) (lf 6510092321)) (node (lf 1777861) (lf 119853210615886) (lf 1777861) (lf 1777861)) (node (lf 7852679219) (lf 882780298319003656) (lf 7852679219) (lf 7852679219)) (node (lf 3359067) (lf 9002812839971183280166) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13356032135) (lf 13087146000) (lf 990910677626093624) (lf 13356032135)) (node (lf 11745452175) (lf 864793387331960856) (lf 11745452175) (lf 11745452175)) (node (lf 8191327264458147414166) (lf 1004400583371014164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302006923448) (lf 882782497342259212) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14161207443) (lf 107213927350316) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 85768350056476) (lf 1515577) (lf 1515577)) (node (lf 876579) (lf 990889780932476978) (lf 876579) (lf 876579)) (node (lf 2023663) (lf 8707628896098669903892) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736230924) (lf 13087146062) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 100063075008566) (lf 516151) (lf 516151)) (node (lf 8255266891) (lf 1004423677276291154) (lf 8255266891) (lf 8255266891)) (node (lf 3522863) (lf 97860561813540) (lf 3522863) (lf 3522863))) (node (node (lf 3691372583) (lf 95663149137936) (lf 3691372583) (lf 3691372583)) (node (lf 15772377291) (lf 981902372954128470) (lf 15772377291) (lf 15772377291)) (node (lf 66528306159701) (lf 9002758780282980319240) (lf 66528306159701) (lf 66528306159701)) (node (lf 3342691) (lf 9002956955159259398182) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 1062968270724628522) (lf 77978150488493595035746308)) (node (lf 7046733833) (lf 117653516222480) (lf 7046733833) (lf 7046733833)) (node (lf 43435743043599) (lf 74773166522376) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147495) (lf 9002839845076273135624) (lf 8121147495) (lf 8121147495))) (node (node (lf 24740152582155) (lf 13086916632) (lf 1062970465587003452) (lf 24740152582155)) (node (lf 133603213631667) (lf 6443139096) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855771) (lf 122606955348004) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 8560117989505461846028) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1135014320159031342) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 9297978762848117375020) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 120952655151164) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 909808493555843092) (lf 17249018049) (lf 17249018049))) (node (node (lf 778267) (lf 119859854573658) (lf 778267) (lf 778267)) (node (lf 1614019) (lf 981890277923471424) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314358828) (lf 1099008059235991647) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3547567) (lf 129749620326436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 95668450910254) (lf 8560199075189475590194) (lf 1089541)) (node (lf 6862972516324592599178) (lf 981870486713761816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605361344659) (lf 1098953083654234120) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440393833) (lf 972888579313844232) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 774704907278172292) (lf 819744752848519196) (lf 9003002007648207601732) (lf 774704907278172292)) (node (lf 4094107685) (lf 138546787516440) (lf 4094107685) (lf 4094107685)) (node (lf 68725718556701) (lf 127558314950692) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527069) (lf 747678904554389524) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330428900450345598984) (lf 981891933633462330) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 855786745484361882) (lf 1116987273641623596) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047274535) (lf 1044942872669577284) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 9002956945263654748180) (lf 3457297) (lf 3457297))) (node (node (lf 1826959) (lf 102258473893904) (lf 1826959) (lf 1826959)) (node (lf 12027664488512300269574) (lf 105560633245760) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943791) (lf 666607515668217864) (lf 16040943791) (lf 16040943791)) (node (lf 3457359) (lf 1044956066809085988) (lf 3457359) (lf 3457359)))) (node (node (node (lf 882786900221427845) (lf 105564055535632) (lf 8117450199120411656248) (lf 882786900221427845)) (node (lf 11068532865973856010252) (lf 864786790262095896) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12544308438262509879364) (lf 1004418175020449804) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303956283609) (lf 6567707499954620760076) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1224996691971768328) (lf 107212853608476) (lf 9003056058540317540434) (lf 1224996691971768328)) (node (lf 101717107957927) (lf 837755299040804892) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 1062972118746890278) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 7748380189865518874644) (lf 974943) (lf 974943))) (node (node (lf 14698373275) (lf 105564055928896) (lf 14698373275) (lf 14698373275)) (node (lf 4362575901) (lf 95663954706478) (lf 4362575901) (lf 4362575901)) (node (lf 66528037642341) (lf 118760812568650) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 118758396182564) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 85769423388688) (lf 319523) (lf 319523)) (node (lf 1908953) (lf 981902372551442516) (lf 1908953) (lf 1908953)) (node (lf 7718199347) (lf 1044909887320260616) (lf 7718199347) (lf 7718199347)) (node (lf 3277149) (lf 8560118003799113007142) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1140924421) (lf 89620666875928) (lf 8560280143281303289912) (lf 1140924421)) (node (lf 16040452239) (lf 1135009369000722456) (lf 16040452239) (lf 16040452239)) (node (lf 16711885015) (lf 882786897200971796) (lf 16711885015) (lf 16711885015)) (node (lf 8389615675) (lf 1062926485121433612) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 819750800632234030) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 963856087936303132) (lf 8120639543) (lf 8120639543)) (node (lf 1925349) (lf 122607895019576) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 7231925398996240449556) (lf 1958079) (lf 1958079))) (node (node (lf 88521223348365) (lf 119852807913507) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 864793388271534138) (lf 1564855) (lf 1564855)) (node (lf 16846266603) (lf 120960775348316) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 1044932977064558628) (lf 3424567) (lf 3424567))) (node (node (lf 127005875364007) (lf 100061195714576) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810635) (lf 1135026961187078234) (lf 1810635) (lf 1810635)) (node (lf 8389599349) (lf 8560054936911655288840) (lf 8389599349) (lf 8389599349)) (node (lf 3244397) (lf 8560280133385698639910) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 828760191998033970) (lf 1335429)) (node (lf 32438747504683) (lf 138546787287056) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 891787499385962504) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 945830694041911304) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887580933094851559428) (lf 119859854393368) (lf 1099008059235991612) (lf 9887580933094851559428)) (node (lf 1089973376418857106) (lf 981902372551442456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029609626) (lf 14965768228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 1062926485121630220) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 963877534855512118) (lf 5838921751) (lf 5838921751)) (node (lf 16644513974) (lf 9150422824656682041388) (lf 16644513974) (lf 16644513974)) (node (lf 7315693637) (lf 129749620613180) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 1098959680723976212) (lf 3195139) (lf 3195139))) (node (node (lf 778255) (lf 13087146080) (lf 778255) (lf 778255)) (node (lf 1613893) (lf 1135012667535769664) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 6272523563778688778248) (lf 16980484325) (lf 16980484325)) (node (lf 3293509) (lf 990899676335603748) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 136352529055779) (lf 8707908135768241799218) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 1134992876326060056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970752647314) (lf 1004384090159480844) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515496) (lf 9002956938666584981512) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5301739535) (lf 864776894657355804) (lf 990910678565617734) (lf 5301739535)) (node (lf 7852204069) (lf 774704903452196892) (lf 7852204069) (lf 7852204069)) (node (lf 12839492372788973043740) (lf 134155384815652) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609606910172) (lf 81367887282196) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3959660571) (lf 1116999922454822970) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 981879283209945132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 1099000917779185732) (lf 16040927463) (lf 16040927463)) (node (lf 3375385) (lf 8560280123490093989908) (lf 3375385) (lf 3375385))) (node (node (lf 2214830097) (lf 117653515730960) (lf 2214830097) (lf 2214830097)) (node (lf 15503909063) (lf 1135012667536048192) (lf 15503909063) (lf 15503909063)) (node (lf 70926084186217) (lf 8559955857719852957704) (lf 70926084186217) (lf 70926084186217)) (node (lf 3227987) (lf 1099005860212703268) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4765048839) (lf 10939432976) (lf 8560181064089500958776) (lf 4765048839)) (node (lf 15906218125) (lf 95665028186136) (lf 15906218125) (lf 15906218125)) (node (lf 1761367) (lf 1044912086343999500) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 972858892767887372) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3422773267) (lf 878301994438541356) (lf 1099008065946943596) (lf 3422773267)) (node (lf 135802102669479) (lf 864776895999770652) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 1044957720505810986) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 8707610881700160389140) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 1116998268757762112) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 1116988373153251374) (lf 68723839311901) (lf 68723839311901)) (node (lf 16712016103) (lf 1044946171204460618) (lf 16712016103) (lf 16712016103)) (node (lf 3244331) (lf 1098969576328445988) (lf 3244331) (lf 3244331))) (node (node (lf 1400995) (lf 864785690750451728) (lf 1400995) (lf 1400995)) (node (lf 1044953874094915720) (lf 119853210615892) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16443662515) (lf 6567788562548890320904) (lf 16443662515) (lf 16443662515)) (node (lf 3440993) (lf 990883183661121574) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2885787659) (lf 95668450738200) (lf 945863679390810172) (lf 2885787659)) (node (lf 12953444525) (lf 981890277923356696) (lf 12953444525) (lf 12953444525)) (node (lf 67626206978131) (lf 909808494965243924) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255135803) (lf 8117315066942334484492) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 95668451049518) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639543) (lf 1116978477548601372) (lf 8120639543) (lf 8120639543)) (node (lf 1925351) (lf 118759604346936) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 8707664924895688933396) (lf 8658067577) (lf 8658067577))) (node (node (lf 720662262378037388) (lf 10939531348) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705601592) (lf 9298023806540972556346) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943787) (lf 129756868477023) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 891813885987192868) (lf 3391803) (lf 3391803))) (node (node (lf 1035927981531652258) (lf 102260219002896) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15906463941) (lf 14967046207) (lf 15906463941) (lf 15906463941)) (node (lf 8389566549) (lf 7453286321284087955464) (lf 8389566549) (lf 8389566549)) (node (lf 3375473) (lf 9003074048749571244070) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 882803388063383602) (lf 1335431)) (node (lf 90068884532267570048622626) (lf 138546787516432) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 50033483997203) (lf 1004418174752014344) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712130743) (lf 1062924286098374664) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887652997286160605188) (lf 13087146008) (lf 972892981386952772) (lf 9887652997286160605188)) (node (lf 3825623061) (lf 119853210615832) (lf 3825623061) (lf 3825623061)) (node (lf 68725987057755) (lf 122608834625572) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 8117513225325939146764) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642887) (lf 107214598307894) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 864785693971841068) (lf 33539064487979) (lf 33539064487979)) (node (lf 6778560549) (lf 891820484734795844) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 8560172037099036901396) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 136352529055856) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 105560633147456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135037413930598572) (lf 8117197971152999383048) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3227975) (lf 1044946171204288548) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 107212852920336) (lf 945857082320977976) (lf 2483200005)) (node (lf 59926403964965) (lf 864785690750451736) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995624981) (lf 76972189777932) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259417144) (lf 1098997065461956616) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11745222795) (lf 89620667334684) (lf 1098997069891141706) (lf 11745222795)) (node (lf 7852236821) (lf 9297933718055750565916) (lf 7852236821) (lf 7852236821)) (node (lf 16980353181) (lf 122606687060006) (lf 16980353181) (lf 16980353181)) (node (lf 1056887) (lf 990873288056274964) (lf 1056887) (lf 1056887))) (node (node (lf 85232590957988797898440714) (lf 105564055650368) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311931) (lf 1116987273641721900) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911015) (lf 122610043633734) (lf 16040911015) (lf 16040911015)) (node (lf 3244315) (lf 9003056024455457079316) (lf 3244315) (lf 3244315))) (node (node (lf 4362346521) (lf 136347495104528) (lf 4362346521) (lf 4362346521)) (node (lf 1908935) (lf 6443139150) (lf 1908935) (lf 1908935)) (node (lf 1657395039200723048) (lf 765686706262540296) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3408215) (lf 9002776811174164250662) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208351879) (lf 119859854393360) (lf 8560199078488010473528) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 100062001020952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748167) (lf 1099000914021089292) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360920) (lf 747674506507878412) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10403094675) (lf 963877534184423468) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 9150449837458353291292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876645) (lf 882803389875388466) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 765693304540315668) (lf 2056439) (lf 2056439))) (node (node (lf 85837127537679366701088780) (lf 117660831105102) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570745373) (lf 100062001217590) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449976939) (lf 1098989367538212938) (lf 7449976939) (lf 7449976939)) (node (lf 3391789) (lf 990885382684229668) (lf 3391789) (lf 3391789))) (node (node (lf 6778363941) (lf 94564442800144) (lf 6778363941) (lf 6778363941)) (node (lf 12175328519692063694914) (lf 136347495694420) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315699) (lf 972868788104249352) (lf 16846315699) (lf 16846315699)) (node (lf 3539297) (lf 7748515307749944885286) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9597722763) (lf 107214866432024) (lf 1044946171204288572) (lf 9597722763)) (node (lf 1573038) (lf 1135012667535654936) (lf 1573038) (lf 1573038)) (node (lf 67626072629275) (lf 122610043224084) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599003) (lf 7231889365801174908940) (lf 16980599003) (lf 16980599003))) (node (node (lf 5704491029) (lf 981891932828155950) (lf 5704491029) (lf 5704491029)) (node (lf 8120705081) (lf 9298140883638609985564) (lf 8120705081) (lf 8120705081)) (node (lf 1990891) (lf 1044957721445335096) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 7453313349478921994260) (lf 8658034801) (lf 8658034801))) (node (node (lf 990878240020267148) (lf 138551552344148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526433) (lf 102262098264122) (lf 12953526433) (lf 12953526433)) (node (lf 1941613) (lf 1044957723861254236) (lf 1941613) (lf 1941613)) (node (lf 3326269) (lf 1062950674377408548) (lf 3326269) (lf 3326269))) (node (node (lf 3825524773) (lf 105558753935376) (lf 3825524773) (lf 3825524773)) (node (lf 1941701) (lf 1004384089891045384) (lf 1941701) (lf 1941701)) (node (lf 1135043461982863588) (lf 828737102253850632) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3506545) (lf 972878685990748202) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 1044928579018129450) (lf 155653)) (node (lf 7046750217) (lf 1116998268757737488) (lf 7046750217) (lf 7046750217)) (node (lf 15906611341) (lf 1004400582565707784) (lf 15906611341) (lf 15906611341)) (node (lf 138555110105316) (lf 8117396129536604045320) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13624369291) (lf 5637431320) (lf 129756868476988) (lf 13624369291)) (node (lf 7718002739) (lf 138546787237912) (lf 7718002739) (lf 7718002739)) (node (lf 138003542139091) (lf 1098983322371915796) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 828739301277106188) (lf 16846250171) (lf 16846250171))) (node (node (lf 10000416900) (lf 1116988376039227438) (lf 10000416900) (lf 10000416900)) (node (lf 8120705081) (lf 1134992876326748188) (lf 8120705081) (lf 8120705081)) (node (lf 1597603) (lf 122609103093820) (lf 1597603) (lf 1597603)) (node (lf 8657838145) (lf 9002839851673342902292) (lf 8657838145) (lf 8657838145))) (node (node (lf 778273) (lf 119857706958938) (lf 778273) (lf 778273)) (node (lf 581699) (lf 1135009369001033786) (lf 581699) (lf 581699)) (node (lf 13429734148749317144620) (lf 1062977070374420584) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3473729) (lf 14496006180) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 3506559) (lf 1098976173398392882) (lf 1335443)) (node (lf 102815948431499) (lf 85767141687320) (lf 102815948431499) (lf 102815948431499)) (node (lf 102157552558725185994768402) (lf 1044909887320743944) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 8560172030501967134728) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246853) (lf 878296495806578716) (lf 990910678431400004) (lf 10537246853)) (node (lf 3422855189) (lf 136347495694360) (lf 3422855189) (lf 3422855189)) (node (lf 68725987057749) (lf 14967046180) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245789) (lf 8560280119092047478796) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330320810210796666888) (lf 107214866595898) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 981879282807242796) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443547845) (lf 122610043617348) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 8117513229723985657876) (lf 3326221) (lf 3326221))) (node (node (lf 1826971) (lf 94560952975376) (lf 1826971) (lf 1826971)) (node (lf 56630687948871) (lf 981890279399964736) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584210991) (lf 6124985639985762959368) (lf 7584210991) (lf 7584210991)) (node (lf 3293515) (lf 127557845188644) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 102265520603152) (lf 1098979471933276216) (lf 10000375941)) (node (lf 59927477723173) (lf 1116987273641295896) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995510293) (lf 1004411577950584844) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775456441) (lf 9003074032256896827400) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1224988445433233416) (lf 89620667432988) (lf 8560280157574954451026) (lf 1224988445433233416)) (node (lf 93694038668630720082395158) (lf 837755297832845340) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778327) (lf 1004418176765280294) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 6789149498030877360148) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 981891934036115520) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 864786791604420654) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908841) (lf 1062958370959122502) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 91263491948580) (lf 3359007) (lf 3359007))) (node (node (lf 12953329821) (lf 85767141687312) (lf 12953329821) (lf 12953329821)) (node (lf 1908933) (lf 7516979278) (lf 1908933) (lf 1908933)) (node (lf 7986896947) (lf 909801896485879816) (lf 7986896947) (lf 7986896947)) (node (lf 3391835) (lf 828753594928267302) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 136352529055760) (lf 1044953873154637880) (lf 1122313)) (node (lf 16040452267) (lf 102260219002904) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571222) (lf 1004403881905946644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854496202495295672) (lf 118756651335692) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12013756563) (lf 1116999921515298860) (lf 12013756563) (lf 12013756563)) (node (lf 4362543159) (lf 85769423798300) (lf 4362543159) (lf 4362543159)) (node (lf 942115) (lf 1044957721042681906) (lf 942115) (lf 942115)) (node (lf 2023647) (lf 9002776801278559600660) (lf 2023647) (lf 2023647))) (node (node (lf 86322065875085) (lf 136352529055822) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 1116992771199762486) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 1044957723190165586) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 882803388063301668) (lf 3424565) (lf 3424565))) (node (node (lf 3691307015) (lf 963865983540641808) (lf 3691307015) (lf 3691307015)) (node (lf 14698504331) (lf 1135024762163822678) (lf 14698504331) (lf 14698504331)) (node (lf 68727329415253) (lf 6789167505832317108232) (lf 68727329415253) (lf 68727329415253)) (node (lf 3309929) (lf 990910676418134054) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 8707854088174666743850) (lf 1106053)) (node (lf 7046897673) (lf 119852807913488) (lf 7046897673) (lf 7046897673)) (node (lf 12322920488879339946054) (lf 122604673794056) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8121147479) (lf 882780298319200264) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944059559941) (lf 117658683621400) (lf 1098999263142838332) (lf 15944059559941)) (node (lf 837769598262853778) (lf 7516880920) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675210) (lf 122607492284452) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732019261) (lf 8707691942095406694412) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3691192343) (lf 878304194132918326) (lf 3691192343) (lf 3691192343)) (node (lf 12886417590) (lf 837764094328520748) (lf 12886417590) (lf 12886417590)) (node (lf 7047258181) (lf 122610311200828) (lf 7047258181) (lf 7047258181)) (node (lf 141304157634752) (lf 118757188403220) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 188431) (lf 1117012567442522202) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 105559559356480) (lf 1630403) (lf 1630403)) (node (lf 16980484331) (lf 5460866824533992112136) (lf 16980484331) (lf 16980484331)) (node (lf 3178821) (lf 134148203708452) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 13086916643) (lf 9002956961756329164850) (lf 872488965)) (node (lf 8633913991695816810658) (lf 85768349646872) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1089990970954113218) (lf 1098953083654496264) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528440295481) (lf 9002920909869565952008) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1140973579) (lf 878301993364799516) (lf 8707908145663846449220) (lf 1140973579)) (node (lf 4094107669) (lf 1135043453861691416) (lf 4094107669) (lf 4094107669)) (node (lf 12839492374438441861204) (lf 129749620613156) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131228) (lf 765693303332306964) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428900450345582600) (lf 102265520914490) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1126004372998078634) (lf 1135001672419541036) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7449927751) (lf 1044957722250641476) (lf 7449927751) (lf 7449927751)) (node (lf 3490065) (lf 990910675210174484) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627507527822) (lf 105557411430416) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 1116998268757999680) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911023) (lf 7231790284410349322248) (lf 16040911023) (lf 16040911023)) (node (lf 3490127) (lf 1062970465587003428) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 105557613084688) (lf 8560172056890246201400) (lf 2617319431)) (node (lf 11611234445) (lf 95662746484760) (lf 11611234445) (lf 11611234445)) (node (lf 12544200348022960848916) (lf 118756651819020) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303956283577) (lf 6789068428839538032652) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1204243) (lf 1116999920441557020) (lf 9003074072938827055186) (lf 1204243)) (node (lf 101717107957911) (lf 837755300114546716) (lf 101717107957911) (lf 101717107957911)) (node (lf 70925010313249) (lf 1099000915765919782) (lf 70925010313249) (lf 70925010313249)) (node (lf 909407) (lf 972868788909555732) (lf 909407) (lf 909407))) (node (node (lf 8043618171440365453450) (lf 107215269527616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389140541) (lf 981880382318870574) (lf 8389140541) (lf 8389140541)) (node (lf 7584161893) (lf 122610043666506) (lf 7584161893) (lf 7584161893)) (node (lf 3522847) (lf 990883183660941348) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 1116978477548142608) (lf 352291) (lf 352291)) (node (lf 1777801) (lf 117654187327572) (lf 1777801) (lf 1777801)) (node (lf 16577896691) (lf 1062924286098178056) (lf 16577896691) (lf 16577896691)) (node (lf 3318163) (lf 9002839861568947552294) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1677860873) (lf 107212852920344) (lf 9003002001051137835064) (lf 1677860873)) (node (lf 131403384971431) (lf 105558351282200) (lf 131403384971431) (lf 131403384971431)) (node (lf 16644776150) (lf 1004410478975811604) (lf 16644776150) (lf 16644776150)) (node (lf 8255332443) (lf 1098955282677268492) (lf 8255332443) (lf 8255332443))) (node (node (lf 46730922074131) (lf 878301994572759086) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362543159) (lf 981870486714220572) (lf 4362543159) (lf 4362543159)) (node (lf 1990885) (lf 882806688410271800) (lf 1990885) (lf 1990885)) (node (lf 1827007) (lf 7748434233061047418900) (lf 1827007) (lf 1827007))) (node (node (lf 121506840682645) (lf 119857706909780) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 864793388674187322) (lf 1564847) (lf 1564847)) (node (lf 15906726091) (lf 122610312216668) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 1098976173398310948) (lf 3506487) (lf 3506487))) (node (node (lf 127005338427527) (lf 1116992771199516688) (lf 127005338427527) (lf 127005338427527)) (node (lf 1941707) (lf 1135026961187209306) (lf 1941707) (lf 1941707)) (node (lf 66528306045013) (lf 8707628889501600137224) (lf 66528306045013) (lf 66528306045013)) (node (lf 3309933) (lf 9003001991155533185062) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 972878686527619122) (lf 1597573)) (node (lf 32438613270539) (lf 119853210615824) (lf 32438613270539) (lf 32438613270539)) (node (lf 50033618231379) (lf 1004411577682149384) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 118756383096840) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887652990688889487364) (lf 10939531288) (lf 7748524331441874059332) (lf 9887652990688889487364)) (node (lf 8929061901273685835922) (lf 117654187327512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 107758515421220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 1098955282677465100) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159251) (lf 981884785264377910) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 864785691690139692) (lf 136352328261814) (lf 136352328261814)) (node (lf 7315693605) (lf 129757338239036) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 7748515297854340235284) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 136352529055840) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221260487139394) (lf 963875879145603136) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 139104127590573) (lf 6789032397843495747592) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342661) (lf 1044942872669356068) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 10938941456) (lf 9003056040948131495986) (lf 1409392645)) (node (lf 1417261) (lf 783720896249823256) (lf 1417261) (lf 1417261)) (node (lf 8929206034056095482002) (lf 76972189581324) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943288) (lf 990910674404868104) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301723147) (lf 864780749122306076) (lf 9003002008747719229510) (lf 5301723147)) (node (lf 7852204053) (lf 8043555121041219354652) (lf 7852204053) (lf 7852204053)) (node (lf 16980353243) (lf 1004396186532397094) (lf 16980353243) (lf 16980353243)) (node (lf 1139548161054703836) (lf 882786895388770324) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6107144219) (lf 1135009371618508858) (lf 6107144219) (lf 6107144219)) (node (lf 4362575931) (lf 981879284283686956) (lf 4362575931) (lf 4362575931)) (node (lf 16577798375) (lf 909835982755938374) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 8707854076080038838292) (lf 3424537) (lf 3424537))) (node (node (lf 4362346525) (lf 119852807421968) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575395639430) (lf 9298276011418640646208) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577380161132323242088) (lf 8707529810309797806088) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277139) (lf 1099008059235991588) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9597689991) (lf 13086916624) (lf 7748542339243313807416) (lf 9597689991)) (node (lf 129753983303820) (lf 1116988373152940056) (lf 129753983303820) (lf 129753983303820)) (node (lf 65426781003847) (lf 1044957718492545036) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956185273) (lf 8117234002149041668108) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570256915) (lf 837764099630121004) (lf 9003056064037875679324) (lf 5570256915)) (node (lf 100617327796375) (lf 8043645193033766928412) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 1062972119015325738) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 9002758786880050085908) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 1116999922857476160) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094009373) (lf 1135002771931168814) (lf 4094009373) (lf 4094009373)) (node (lf 16712016101) (lf 1044957722653294666) (lf 16712016101) (lf 16712016101)) (node (lf 3309867) (lf 828755793682972708) (lf 3309867) (lf 3309867))) (node (node (lf 1466531) (lf 94563637493776) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 119854284357716) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 6789149491433807593480) (lf 16577880275) (lf 16577880275)) (node (lf 3473761) (lf 1044926379994873894) (lf 3473761) (lf 3473761)))) (node (node (node (lf 5033271307) (lf 100066497314840) (lf 118760409694268) (lf 5033271307)) (node (lf 12886327468) (lf 105559559241752) (lf 12886327468) (lf 12886327468)) (node (lf 67626206978123) (lf 1004413777510744084) (lf 67626206978123) (lf 67626206978123)) (node (lf 114248065300118170422165562) (lf 8560036924712169029644) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1677893637) (lf 107214061338670) (lf 1677893637) (lf 1677893637)) (node (lf 66524279136281) (lf 1134992876326518812) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 118760075100216) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 9002812830075578630164) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117288054694580748428) (lf 13087014996) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 102261024473146) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 129757339123820) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 118759604289572) (lf 3440955) (lf 3440955))) (node (node (lf 1035923583015338118) (lf 102262098051088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906611403) (lf 127558314950719) (lf 15906611403) (lf 15906611403)) (node (lf 112434676557187077582389332) (lf 8560090965708674318344) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3408241) (lf 801734196187250730) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 118759201669170) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 774704900767711256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63228026216531) (lf 118756383383560) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880279) (lf 1098953083654209544) (lf 16577880279) (lf 16577880279))) (node (node (lf 95118293049483) (lf 136350381572120) (lf 8117513256112264724548) (lf 95118293049483)) (node (lf 7852204083) (lf 119854284357656) (lf 7852204083) (lf 7852204083)) (node (lf 53332555816989) (lf 111057050353700) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 9002956940865608237068) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429905047) (lf 100066497790006) (lf 14429905047) (lf 14429905047)) (node (lf 67624059232299) (lf 9150449846254446313516) (lf 67624059232299) (lf 67624059232299)) (node (lf 15906709733) (lf 909834883244310596) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 9002893894868871446548) (lf 3318163) (lf 3318163))) (node (node (lf 1826977) (lf 138549404860528) (lf 1826977) (lf 1826977)) (node (lf 11953940565910645915652) (lf 1116998268757901376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 8559919828922833928200) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 118761349333028) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 107213926793232) (lf 118759604322360) (lf 4630683653)) (node (lf 33538124898317) (lf 94563637493784) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158341) (lf 122604942229516) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710125199416) (lf 8560280116893024223240) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 11745222791) (lf 107212853379100) (lf 9003002010946742485066) (lf 11745222791)) (node (lf 7852040213) (lf 783712102706954268) (lf 7852040213) (lf 7852040213)) (node (lf 138553297944732) (lf 882796792805621798) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056879) (lf 1044916484390027284) (lf 1056879) (lf 1056879))) (node (node (lf 10537361555) (lf 105558351306816) (lf 10537361555) (lf 10537361555)) (node (lf 4094124077) (lf 1135001672419639340) (lf 4094124077) (lf 4094124077)) (node (lf 16577781959) (lf 990900776048754758) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 9003074038853966594068) (lf 3391773) (lf 3391773))) (node (node (lf 6509830169) (lf 138546786795536) (lf 6509830169) (lf 6509830169)) (node (lf 1630345) (lf 7516880974) (lf 1630345) (lf 1630345)) (node (lf 1657395039200706664) (lf 801715503818375176) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3424599) (lf 801731997163995174) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 10939531280) (lf 972892980581646392) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 100063074762776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415315) (lf 122605478903828) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360888) (lf 765688905285795852) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013707411) (lf 981891932693938220) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 9298023790048298139676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 1004410480989077554) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 7453250299084138692628) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 119859854393422) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 95509714830349899919622172) (lf 963870381587464246) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7315742795) (lf 1099000918181838922) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 1044928579017981988) (lf 3359023) (lf 3359023))) (node (node (lf 303109) (lf 94565516541968) (lf 303109) (lf 303109)) (node (lf 12175256455500754599946) (lf 138546787385428) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16309182643) (lf 8117315064743311228936) (lf 16309182643) (lf 16309182643)) (node (lf 3162467) (lf 8560172046994641551398) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10403029131) (lf 105557411520536) (lf 1044950569250865212) (lf 10403029131)) (node (lf 1573036) (lf 5637783576) (lf 1573036) (lf 1573036)) (node (lf 104576584825608357357961290) (lf 990873288258060308) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980598971) (lf 972870987395973132) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980732527781374738436) (lf 95668451147822) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 466969) (lf 85769423945756) (lf 466969) (lf 466969)) (node (lf 1925315) (lf 1099000916973879352) (lf 1925315) (lf 1925315)) (node (lf 8658034785) (lf 972878684514353172) (lf 8658034785) (lf 8658034785))) (node (node (lf 990879889489035404) (lf 981902379597906006) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17248559289) (lf 1135009369000935482) (lf 17248559289) (lf 17248559289)) (node (lf 68727060930667) (lf 1062970465587028060) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 1098979471933243428) (lf 3350935) (lf 3350935))) (node (node (lf 2617548809) (lf 963875879145439248) (lf 2617548809) (lf 2617548809)) (node (lf 1613965) (lf 74773166325768) (lf 1613965) (lf 1613965)) (node (lf 1135043461982863588) (lf 7231952413996934955016) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3539313) (lf 8560118005998136262698) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 1062942977796046890) (lf 90119)) (node (lf 3825508361) (lf 1135012667535654928) (lf 3825508361) (lf 3825508361)) (node (lf 1062970471896088716) (lf 1004403881100640264) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2023543) (lf 8560117987306438590472) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 10939432984) (lf 134154915053628) (lf 13624500363)) (node (lf 32439284424723) (lf 117653516222488) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439131) (lf 1099000914557960212) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 7305739392490930634764) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 1116999921649516590) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023577) (lf 7896026213243641315372) (lf 66524816023577) (lf 66524816023577)) (node (lf 8929278100447367282850) (lf 122609640030268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050873) (lf 882786895388966932) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 119859854442586) (lf 221207) (lf 221207)) (node (lf 614467) (lf 1135009369001164858) (lf 614467) (lf 614467)) (node (lf 13429788193594314407980) (lf 1099005860212703327) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506497) (lf 120952453562404) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3539327) (lf 8560172053591711318066) (lf 1597587)) (node (lf 129205167038635) (lf 85767544340504) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020455122562727954) (lf 1062924286098661384) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 9002893888271801679880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11610988677) (lf 783715955829489692) (lf 1098997069488488516) (lf 11610988677)) (node (lf 7852154917) (lf 138546787385368) (lf 7852154917) (lf 7852154917)) (node (lf 53332555767837) (lf 120952655151140) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719085) (lf 9003001976861882023948) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345598996) (lf 107214866645050) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260109979) (lf 94564443127852) (lf 138001260109979) (lf 138001260109979)) (node (lf 1099008067021611204) (lf 990899676537126980) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375377) (lf 8560235087493820203028) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 95660598820880) (lf 1237135) (lf 1237135)) (node (lf 47834057990151) (lf 9150566950839874437184) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449960527) (lf 6567707497755597504520) (lf 7449960527) (lf 7449960527)) (node (lf 3342667) (lf 129756868476964) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 107214866432016) (lf 7748515317645549535288) (lf 13221601413)) (node (lf 59926403915789) (lf 1135001672419213336) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045589) (lf 909804096918732812) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775325369) (lf 666609713080860684) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1224996691971784716) (lf 107212853477404) (lf 8707854110164899299410) (lf 1224996691971784716)) (node (lf 93696104730989123407855638) (lf 837755298235498524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 122610043371558) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 747678906030800916) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 105564055797824) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 9150449847353957941294) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642343) (lf 1098987168514957382) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440927) (lf 882796790993436708) (lf 3440927) (lf 3440927))) (node (node (lf 12886220956) (lf 85767544340496) (lf 12886220956) (lf 12886220956)) (node (lf 1613961) (lf 136347495694414) (lf 1613961) (lf 1613961)) (node (lf 8255332435) (lf 118756382900232) (lf 8255332435) (lf 8255332435)) (node (lf 3178845) (lf 7231952430489609371686) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13745036271623) (lf 138549404860432) (lf 1062968271664152632) (lf 13745036271623)) (node (lf 11745419407) (lf 102261024309272) (lf 11745419407) (lf 11745419407)) (node (lf 9076798002144061472918) (lf 81370236289044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 990868890009763852) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 1135001675037114412) (lf 14161240211) (lf 14161240211)) (node (lf 466999) (lf 1116978477548552220) (lf 466999) (lf 466999)) (node (lf 106994141370981130044981282) (lf 1099000916571226162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 6789203541226405904404) (lf 2023615) (lf 2023615))) (node (node (lf 121506572230805) (lf 138551552344142) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 1135007169977679926) (lf 1581247) (lf 1581247)) (node (lf 109412288176133265261412394) (lf 1062972121699680338) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506485) (lf 118759201587236) (lf 3506485) (lf 3506485))) (node (node (lf 6912663591) (lf 95665028186128) (lf 6912663591) (lf 6912663591)) (node (lf 1053962173196812426) (lf 119854284406874) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389566579) (lf 765686707470549000) (lf 8389566579) (lf 8389566579)) (node (lf 3506539) (lf 1044953871946678310) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138821) (lf 3244411) (lf 9003001993354556440618) (lf 1138821)) (node (lf 1333122668064718884) (lf 6443139088) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 12322920488879339945998) (lf 882780300131205128) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147447) (lf 891787497708158984) (lf 8121147447) (lf 8121147447))) (node (node (lf 24740152582149) (lf 117660831105048) (lf 1062977062656868412) (lf 24740152582149)) (node (lf 1089973376620322978) (lf 136347495596056) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191345281055680184474) (lf 122607894986788) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558109) (lf 118756651532300) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838675991) (lf 107214598160438) (lf 5838675991) (lf 5838675991)) (node (lf 136352328261814) (lf 837764095133827116) (lf 136352328261814) (lf 136352328261814)) (node (lf 7047258149) (lf 127550328660028) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 1044916484390223892) (lf 3162371) (lf 3162371))) (node (node (lf 516119) (lf 1135026965952036954) (lf 516119) (lf 516119)) (node (lf 1663171) (lf 105560633098304) (lf 1663171) (lf 1663171)) (node (lf 139104127639725) (lf 630578717038575624) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227973) (lf 945863679390810148) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 117660831105059) (lf 1098997068280528946) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 85769423388696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981902380672499858) (lf 1099000913752653832) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926621122665) (lf 972892977360420872) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1140973575) (lf 837759151358033948) (lf 9003056050843736145988) (lf 1140973575)) (node (lf 7852236857) (lf 6862963500321660567580) (lf 7852236857) (lf 7852236857)) (node (lf 12839366271999406669852) (lf 129757338239012) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606975724) (lf 801722100888141844) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269787) (lf 107214866743354) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 963864884700430380) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7986798663) (lf 1062957271447494724) (lf 7986798663) (lf 7986798663)) (node (lf 3522833) (lf 1044953870738718740) (lf 3522833) (lf 3522833))) (node (node (lf 1318945) (lf 5234688016) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 1135012667535917120) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407344877742) (lf 7748299118475156291592) (lf 131407344877742) (lf 131407344877742)) (node (lf 3162451) (lf 1098999263142838308) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764803079) (lf 107215269134352) (lf 9002893914660080746552) (lf 4764803079)) (node (lf 15906218155) (lf 95663149137944) (lf 15906218155) (lf 15906218155)) (node (lf 12544308438262509879316) (lf 122610043158540) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905641238745) (lf 666609714691473420) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1812111379) (lf 1135014318951071772) (lf 1098999269853921372) (lf 1812111379)) (node (lf 135802102669491) (lf 9297996768450533867548) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585337444088922204) (lf 1004410480452206634) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457138689183988937637950) (lf 8117315071340380995604) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 1116998268757737507) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 95663954755630) (lf 35738221912093) (lf 35738221912093)) (node (lf 8121098345) (lf 990902975072010314) (lf 8121098345) (lf 8121098345)) (node (lf 3522857) (lf 1044926379994693668) (lf 3522857) (lf 3522857))) (node (node (lf 417827) (lf 1134992876326060048) (lf 417827) (lf 417827)) (node (lf 1908873) (lf 117655261069396) (lf 1908873) (lf 1908873)) (node (lf 16846332147) (lf 1098953083654012936) (lf 16846332147) (lf 16846332147)) (node (lf 3375457) (lf 882796790993616934) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9195012228) (lf 94568939094040) (lf 8707908139066776682552) (lf 9195012228)) (node (lf 131403384938639) (lf 105558753935384) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 891794096455729172) (lf 1794139) (lf 1794139)) (node (lf 8255332411) (lf 747674507984289804) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946329107) (lf 837765199141748782) (lf 1946329107) (lf 1946329107)) (node (lf 66524816023607) (lf 85768350105628) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 1004410481391730744) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 972875385979420692) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682637) (lf 119859854393428) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 864793389479493690) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 127557845188703) (lf 15906726059) (lf 15906726059)) (node (lf 3522871) (lf 101159096746020) (lf 3522871) (lf 3522871))) (node (node (lf 127005875298439) (lf 864793387331960848) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663117) (lf 138546787516512) (lf 1663117) (lf 1663117)) (node (lf 8121131093) (lf 6789203534629336137736) (lf 8121131093) (lf 8121131093)) (node (lf 3342701) (lf 8707908129171172032550) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 8560118010396182773810) (lf 1138823)) (node (lf 58827831877675) (lf 1135026961187029008) (lf 58827831877675) (lf 58827831877675)) (node (lf 47834460741651) (lf 909801897895477256) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130791) (lf 990866690986704904) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887652997286160605194) (lf 13087014936) (lf 7748542345840383574084) (lf 9887652997286160605194)) (node (lf 4094107699) (lf 117655261069336) (lf 4094107699) (lf 4094107699)) (node (lf 1810525) (lf 122608700391460) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 972885281047347212) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642899) (lf 981891933365026870) (lf 14429642899) (lf 14429642899)) (node (lf 16644571321) (lf 864785692092792876) (lf 16644571321) (lf 16644571321)) (node (lf 7852564549) (lf 134148203995196) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 972885281584218132) (lf 3227907) (lf 3227907))) (node (node (lf 1319067) (lf 138549404860512) (lf 1319067) (lf 1319067)) (node (lf 1459212463387459588) (lf 981890277923520576) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15906676909) (lf 630578718649188360) (lf 15906676909) (lf 15906676909)) (node (lf 3162439) (lf 1062957271447273508) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 13086425104) (lf 882806686598266936) (lf 2483134469)) (node (lf 33538124898341) (lf 819749693805658136) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132995625029) (lf 122604942032908) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 1044953869933412360) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5301723143) (lf 878307490923020316) (lf 9003074066341757288518) (lf 5301723143)) (node (lf 4093943829) (lf 774704904257503260) (lf 4093943829) (lf 4093943829)) (node (lf 14832853149) (lf 1004400584578973734) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609204256988) (lf 945837291111481364) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6107127827) (lf 1135014320964337722) (lf 6107127827) (lf 6107127827)) (node (lf 35738222026797) (lf 9298140892434703007788) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638257831) (lf 1004413780866187334) (lf 15638257831) (lf 15638257831)) (node (lf 3473689) (lf 9003001981259928535060) (lf 3473689) (lf 3473689))) (node (node (lf 6509830173) (lf 6442647568) (lf 6509830173) (lf 6509830173)) (node (lf 1630405) (lf 117653516222542) (lf 1630405) (lf 1630405)) (node (lf 1657386792662171752) (lf 9002677715489687502856) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3391829) (lf 765703200144965670) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10134560903) (lf 117660831105040) (lf 972888582535069752) (lf 10134560903)) (node (lf 1433647) (lf 864791188308672536) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672326) (lf 1062926485121916940) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303956054201) (lf 8559955859918876213260) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5570453523) (lf 107213927071788) (lf 9003074078436385194076) (lf 5570453523)) (node (lf 135801968418983) (lf 864776896805077020) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 1004403883919212594) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105567) (lf 6567806583544469602324) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 1135014321366990912) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107757) (lf 864791189650931766) (lf 8389107757) (lf 8389107757)) (node (lf 136355080093924) (lf 1062960569982378058) (lf 136355080093924) (lf 136355080093924)) (node (lf 3326251) (lf 93462515236900) (lf 3326251) (lf 3326251))) (node (node (lf 368677) (lf 963864884028997648) (lf 368677) (lf 368677)) (node (lf 58829979639883) (lf 1135026961187029076) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880243) (lf 747672308961034248) (lf 16577880243) (lf 16577880243)) (node (lf 3490145) (lf 1062940778772791334) (lf 3490145) (lf 3490145)))) (node (node (node (lf 5033385995) (lf 107214597963800) (lf 1044942872669356092) (lf 5033385995)) (node (lf 12886327468) (lf 105560632983576) (lf 12886327468) (lf 12886327468)) (node (lf 51133398212635) (lf 1004418175557320724) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 9002758782482003574796) (lf 16980599027) (lf 16980599027))) (node (node (lf 46730922074117) (lf 963865988708352046) (lf 46730922074117) (lf 46730922074117)) (node (lf 532537) (lf 963856088607408156) (lf 532537) (lf 532537)) (node (lf 1892547) (lf 122610043519032) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 828743699323617300) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489084564) (lf 13087146068) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705601568) (lf 1135009369000886330) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 134155385634932) (lf 16846250155) (lf 16846250155)) (node (lf 3506491) (lf 990893079265738788) (lf 3506491) (lf 3506491))) (node (node (lf 1035927981061849222) (lf 1135009369000722448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906463885) (lf 630578720997998600) (lf 15906463885) (lf 15906463885)) (node (lf 139104933028083) (lf 8707664918298619166728) (lf 139104933028083) (lf 139104933028083)) (node (lf 3457393) (lf 8560090984400371990570) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 990889780730888242) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 783712100156669976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618214931) (lf 122610043125768) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 7748515291257270468616) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246859) (lf 136352529055768) (lf 8560235113882099269700) (lf 10537246859)) (node (lf 4094058533) (lf 1117012562409111576) (lf 4094058533) (lf 4094058533)) (node (lf 68725718605909) (lf 122609103093796) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 990910674673303564) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 963870385950048390) (lf 107214598438966) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 94564443078700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443580645) (lf 1004413780731969604) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 972888580119150612) (lf 3326211) (lf 3326211))) (node (node (lf 1269911) (lf 138551552344176) (lf 1269911) (lf 1269911)) (node (lf 1876165) (lf 1135012667535818816) (lf 1876165) (lf 1876165)) (node (lf 7584211051) (lf 8707493781512778776584) (lf 7584211051) (lf 7584211051)) (node (lf 3195211) (lf 990907372917112868) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 95668450738192) (lf 990893079265771576) (lf 4630814725)) (node (lf 59927477723179) (lf 981879282806915096) (lf 59927477723179) (lf 59927477723179)) (node (lf 46734814781461) (lf 882782499154460684) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554793) (lf 9003001974662858768392) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 95667109314694) (lf 963877533110681628) (lf 9003074068540780544074) (lf 95667109314694)) (node (lf 11363464596172407341076) (lf 9150368772665060474908) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1826911) (lf 1004410480183771174) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 1062930883167944724) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 107215269249088) (lf 10537361547) (lf 10537361547)) (node (lf 4094124061) (lf 1116987273641852972) (lf 4094124061) (lf 4094124061)) (node (lf 16577781927) (lf 1004423676470984774) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 765703198936973348) (lf 3440925) (lf 3440925))) (node (node (lf 4362346513) (lf 774704900767711248) (lf 4362346513) (lf 4362346513)) (node (lf 15638143175) (lf 138546787287118) (lf 15638143175) (lf 15638143175)) (node (lf 1990771) (lf 828737101985251336) (lf 1990771) (lf 1990771)) (node (lf 3490135) (lf 7453286337776762372134) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208417415) (lf 13087014928) (lf 8117513249515194957880) (lf 11208417415)) (node (lf 91277957943849737030778894) (lf 1116992771199516696) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441748119) (lf 1004393986301149204) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812229816) (lf 828739301008506892) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161191059) (lf 94568939520044) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 85767544750108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 1004413779524010034) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 972870987932844052) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280076) (lf 10939531342) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 981884780365381686) (lf 532543) (lf 532543)) (node (lf 7315742763) (lf 118761349439570) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 1062942977795899428) (lf 3408175) (lf 3408175))) (node (node (lf 827429) (lf 1116987273641295888) (lf 827429) (lf 827429)) (node (lf 12175328513094792527882) (lf 136347495825492) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224480056519836713138) (lf 8560036922513145774088) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3228003) (lf 9002893904764476096550) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11476770955) (lf 105557613084696) (lf 1098993765584617532) (lf 11476770955)) (node (lf 1466419) (lf 117653516173336) (lf 1466419) (lf 1466419)) (node (lf 104575551798932480008470554) (lf 1004423673115541524) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315739) (lf 8707628891700623392780) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 107214061436974) (lf 85771907383428) (lf 85771907383428)) (node (lf 991289) (lf 1116978477548699676) (lf 991289) (lf 991289)) (node (lf 1925283) (lf 107758515421244) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 8117396136133673811988) (lf 8658034753) (lf 8658034753))) (node (node (lf 270363) (lf 117660831187030) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 963872581281824826) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68727060930661) (lf 1098999263142862940) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375425) (lf 107756703416356) (lf 3375425) (lf 3375425))) (node (node (lf 7046750245) (lf 981890277923356688) (lf 7046750245) (lf 7046750245)) (node (lf 1941725) (lf 122604673597448) (lf 1941725) (lf 1941725)) (node (lf 138555110105330) (lf 7453313342881852227592) (lf 138555110105330) (lf 138555110105330)) (node (lf 3277173) (lf 8707691958588081111082) (lf 3277173) (lf 3277173)))))))
set_option maxRecDepth 524288 in
private def p28075 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdac16c42dd86d60b7214ac1d505290a3e0ea828e85270754149423383a608ca1dac38d076910ce1c8843288c3132c23044638996118a24ac4c9092912462648490891f132424744938992124a8d0c38d23a546461c891908a0b14148d051158996445288ec1d52239446e1b5911a8b1707442c551e3824e47863e98735900e1cd28efd0e903ee14dc1e941f58a8207d28eec03d0735476e27a85fc8f7f1f643df476b900e1daa8d4c14102e53b2e76591a8a3b3098c040822ea3af14fc29b865ca3ab016403183d284df1bbc13781aca3a7018c2a083b4a3a302f405d8028a39f454c8d9439b87060e6a8e6c4f7003a452a8e5c4c10e0a134a8e3c339238d47268e48441087a3c5a8e4cf230892426a7edc67b09721ac2218c39108613b2e8e48ecb08923f6a8e4c441087a3b228e3c4a723754716099815ca387110484e51c18892110484f51bf8dfa13148dc84150f861f1441088150f9e1eec269818108b146f637e84a7236606dc3ed815d0e871e2c3a151bb838646928dcc1390ce6105424051b78cfa0cb28a2c091228a056a8c4d1891f1e3ad421d8f9289af130426b4e719d9a3f440a98e70a36b1f4c402c807100946ce26081b7094e134a8d8c309060a22028d6ce191b3a054c6d94db1a35a36c40ab81591b1936c66d881531b3546be29b8556a35b36ac6cb81551c2d432602c9120a1573cdc855843f219110c62ee8430a357132c31083b308cd46a676a8fe3087e3f7a8d3cc871ad210fc699507f9e2641fc21f9078886303a4218495592aa0c0c44f51a589821c14269913d06ed468e022824d221139ce7678e7302a63f4a8d0c4f7003a07da197c369065d467e02c806ea33b157c03984e7043a1f8c3abc77d0ead466e06f8432a333005400e806ea32f010c0809195803201ba8c9c4cb08d9464626484cb0859463e29f853b0ddd46361c880df0861462e33e832ea313462475b84371d754626222843f1f3d0dfe384837ea30f0e44218514191060c0c49f50fd83a214dc0f9475d81620d8c2d28701228216ec87e875ca30b02c412e433186d20cc28c1c3690cfa0cc28c0c14102f145fe37985eb0d3d08660e68073043116ae2d685ab0a0d0e5e1c18396a2fb0734039821ea2df09048b7517b876a0f4a8bcc6db0da2198a8bbc6f50d3d45d601c839ca2e70da42e785d3065945c60e68079043d0e76289839ca2df144c2af8383039a01cc01c821f0ea20e723c9c7cd0f251cc63be87309c7f38c471f843d1c4545b627984f50d1143a62a090e8a2d703ec0ae51698dc21b7436d81eb05c2069c13841ed8dc21b740f68270a2cf1c2435951658b4a0d94058825aa2c7204c40a87f4a2c31be41ba515f89821c0426a50f78a2243da8aed14f0e0e1bba8adc6450caa1bba858c079043914668ad85190a2a42c28adcf970a223e6221ac0e908690b1e1b182c6a2730d7c89c515980660e620fac1d100c609a40fa515790421d728aac4c109aa056c8a9c7d122a3205439e514f8cf219dc283514d8ae216ba8a5c1d103e943a60e890e8a2930d9c1bf51478a3e19442ab51458312031a4f2c67b09721aca4ebc9e504e6275a8a1c5a50b7545062d281e304b944fe25c86b4a27b1e1c3ebc7d90fad44ee1b182ed2273070c1bc51378ce604e418f512f89920da434386eea23b1774074829082fb173428386170c0105ee0bd819702f94466273912f0b11199688c90651eea147c33250699eea199688e90688cc319943698660a26b1a4c2c451338e221e32898c237207944be3f4880d0fb944b62ae8584a2571a542c35123a2463f22894c0ab02ca05ac0d6512787321624892c78f0fd720043f5512383fe3dd288ccf7503fe082c7e48e0300b2448477e82b720791d4688c8750a243010c037511fa0ce091481e511d857240f288dc625023a0b723cec79d223320343c651178bb61a1c14951158c4a04742325113836e0654269874510421f3a888c79d101a1c82887c63f0c921bba886c1550135442e087860d025618ec084c7390fb22022081c1090022040a884c07f0155162e29b82d100be07da2c3c58b09b6161a883cf5b01fd44162ae8588a207141c2d785cf0ddd440603f8261045d3d6e06d80d903591ade11f8f5a8d6b1ad436886b6a1cb075487250f1a1e21d4287fc6cf0b76207c87ec8210fe51e5e406879c8e231c443cb50fb81ba04123dac80d0ea11c6638c87b4a1f3037c08050f78d2a16223ccc01f02011c5638a8798a1eb1e8440087b2a1e71c743aa50f1901a1fa23d2c6f50b751c7638e87a48ea720043a950ef819643b63ea872b8ff21caa08dc117023600a208ac119022a00a2875c67b02861242874c06303ed0dde1af837696b3020413182328c0b037414845ff8c0a13b42ff42e585ca2d6418082eb14ad2d661728b5905d229e2172c2fb05ca0be452f50e7867a2db282ed049086e4172872c0dd0ba60a42870c199033e05e2836c14105160caa830c19b034205e280cd06d05723dda74ac443086e418214ed019053a4382740ce811cc20a9c74a429d853a3e3414c9024a0334064157829705563db2871c6d90da20504197429d853a0acc7b150e1a1c2406680c82a305723d8280ccf7d053e4062870cf6f20260a9c82250df808a041a86ed0dd21be00b40188e46a1bf43746d180371b19437601780350076363a86dc1c306e9) (q (ReplayFast.packedGroup 6 0x4582947c391071e123a946c14102ed4a2e30982c6a513489409152878e8205728dfd1bf01914a163a1815e8d7b160435e5283841a16ea884c04522114a0602280aa89ab12a426a527f80da451238ec411081e14a438e83e0a4fb1c943ca413181de04c293dc6e10d6549e634282270661449e893806ea4ef45648f24fd39c2e3f4c0fe8f86a4eb1cd43c18378a4ab06dc0799255236549ce27584fb0c0149c61088330a4df147c300526d8f8a1f42935c1b924d301b406452678166031a932c5a301664432190c1330641498e09e813f00510c861a38320a4c3050c0bc4fdb9fb605dc92fc5d1231949763958744a4b704ac91280c8a4b305048c1525789ae49568f0812ca4a7149430052418b4a02c43e787d522ae1cac3f391652482031a928c6d30db61aca3f7c7250fdd493e0548599230205e4359813f0cf208cc12a524da45e474a925c67d0d65492606f8104a48f187437752458b52103a2ebc5d70ddd096e2d4825aa48707148c05241848216e291fc7870fae135a38ec71d0e8d48f601c8098a47715dc11952398af61aca91bc0b10b4a443291ad1bf018d48ce3718270a4631bdc8f2522f8faa1f9c39587cf22ae02c42d291430ffe0814064521786a6485a916c49722cd0c863358320845b15bc116522b8fc61e02914d1f10b71489e26b91e10255489639a8728a44743b426b5221a2ae1c9a90fc11505bd487605c8410a4371cbc0635219895247da90bc1b5095246928ffc687092904c6098815ca3ef06dc04891d323fe1f540c4872b018d20762d191f68e871d0c40e4e7d9cfa091c805521580b2452a909c53722954846087812aa41f050c249520d8b46103a905c135094648263348482a40b02cc2d180c9041616ea8ffc1b723fd1af637a920523a516f60a58687092516de2de86bd0b6d48163e887d50fc61f9c90252078e060dda902c6a10d8a16e2109c21304b5480e3968786a4031c141bb51ffa3a647f68a9815ea3f747948fcc7d70ec147de059840ea3eb1cac06451f38fce16ea3fec7890ff947c68ef84d6a3df1ce43c351ed826a19a48f5c415090147a62d185baa3cf47948efc7d70ff546fe3d48726a37316a412e51b181921cbc2dd519d8e321e428c2c669090145868f286a122b31f8c3e85155a3a6451687680c8a2771e4c3a347578eae1d2289ac71f0f9d44a603680910195363603680911b19449e02a805703591c6e38d8746a22714742ab50efa1de474a886c0c70b721cbe39787fca203010405590db802e01ba858c0b3019141b637b84a923c91de63bc87da92ab03a42ee8292820f003400c810684df0db4137482783664512412c0452251208e0e6919c90431304889481f8706449a40ac1d123bd204e30691be901f06dc8aa44d38dfa134a406c035221914462889134900f130c8dc4801a36225523ffc36523091fe61af9160873b0e0c1ce47f7870645623f8c56521611f66382913a8f9b074c880437986be0de212dc36504b5086e0e6821a843f073410f421d839a08723d6c36b20d90ea61c283a8875f0e141d742c986c60b2212ec36504b90f7e1c383de858b0d8c162425f86ca097a12cc36504b11e2e1af90da86eb0d7c1ba437386be0dca1b8c35f06e10e661c18398872b0e0c1ca43ab870a0eaa1d6c38507590ec61c283b088470e242114429871210a2212c389084911fe261847e8907130c241440f898e103a23ec4c308f91cf63c5873c8f131e2c3c447798f161de23b7c78b0edd1d8e3c587628e9f1e2c3a7472f8f161cba0cac7d903291d063ec87408efb1f643d6472d8fb21cb239cc7d90e71002e3be800a8ef71df43bd47258efa1c9238dc7cd0e351f9e3fc87f68f571fe43d547b9900e1ee23b2c8070ec91ef640387bc8fc7205440947c5902a1f123dbc8150f6d1dce40a87728eb720543ad474d90421d3238fc8210e3d1f0e41087c28f5320843d4477190421dc23b4c8210ed11f863f887fe8f971fc43e54675900219d209dc80102751f2640087c88f4320043d0472390021c8a3a5c80d0e951c3e406870e8f5f20343d746cf904e1b3a3efc8250d9d1f7641186ce8e9b207c3674675901e19d22b3c7e70acd139e3ef84e68e971f7427347498fc6139a3a3c7e109cd06563a581948e8b1d240ca473d8e9a065239dc74703291c7e3a2819482771cec09d400b8e3e002a38dc71b00151c5e38b800a8e271c4c005470f8e1e002a26ac1b7098213543e888150e7a04cc0ae88130cd61a7c3e788210ee20aa418fc361063d0c861b083208903130c2404457898a115a22cc4c508b11036263840c8823131c20843dd870e0f721f0c38707c10f6e1c383da884f0e2421351e58982134a267c4c1099d134626084d0a3b3074c8ec51cb8386472a8dbc369236d0dfe1b3837ea3170da48c5519b8722466a8e9c1c122bd44e63829138a2e315948b841ed817a07b221ac5dd0869445e0ea9116a26f0d8489b50eb897243aa138c36d04e108ae0e9822a845f074c117422d83a608b2246c4c909190f9e1c783e68c0b075430242db86d60b6a16fc36b05bd0b861b582e0885b0e44216433386d20cca196c36906590cae1b4832a83ef07440fb41f383a207ca0fcc1d103f108c60e9823096b3074c5ac428d83aa0a32148c1d5052110be1c8842e83e307440f84469899611a2233c4cb08cd1196265846485b3) (ReplayFast.packedGroup 6 0x2bea655c471269529fe3f58a7e9903174c62ac0dd052529fe03a855d26760f8453f8247194129fe03a93388adb341414f8cc319e2337c1fac2cb21c90336986927d073901c66888cab00e235c4265846d0ca60aac67d40b7897605da038c071270e34b2038cd89016e4dec6c4938f259e362453f85c1019a145c1cd87910fc21e5439285f500e20fd46c286951a210fd66408d7b07ea10160a7810287eb10141fa8c551aaa01d404c83571a2101c6264847109461a4c6aa8d8527160fdc2b683e719a631540389383013129fe6c484cb099229fa066cd89099613240668a7f9aca0e4421a8ce526e20aa464040cd9b12145c1cd87910fc21e343d785c10846109c06880cd272a29fc2fa92cf8c524b3a9cac6d70dca0b8c32e92ce94ff29fc2648bd317eb043c0de86f701ab478c8f240cd9b12145c1cd878d0f5e170421380d119020354066800914fe108c08787910fc21e543928bf50dae12fc37284c917a62ee46b881bd232618a432e85f505c612a40938103020a1ccc052871f18aa02cc04947198aba1ecc38c87a10f220f84001839c816f112421e80b719014e4e3498bd6a72302240ce81a5099203ac0aa817508e210ec576538f85763442288c2410a214e362648af517ae12745ee538b89924e26043857907cd4e162e98292a70708f468851918d1612f26a1c017015529fe6b891911aaa29fc1dc8d42a3230fac9c14a7f94fe46446b293871a5a4e1462a938327120ffc6c2538980ea00e41c485130aba0e643c687930f2e4d4c1f083a5082a10744428746a70f0fe49c15191a322132c9b88c810ba2362421882a919c94e162009382816f4dc46b240b5816a02dc3874a9389922a4a9c1c19d034a34449c1938502f20114655829f21f633929c2c1032707344464082b719554e0636f86d70d654b3e8c98d7095434b3c9c08a9b09522a829c0c49d09462a9a549ca89151612745134a878ba6180a12dc0b904b529fe5438a7f152635ea9bfc4030d652a4e26584c91526126454a4a7f892e132c54a8a7f152e168c9bc89b2950f132c543537d836e4ddc8f2537b807e32aa8f9d1f306f14de638091d326ef477c2dd53758e461c5a1b9c70306e547ce8f98784a6e715bc2cd531b85960c323f2d31b0fc94dc626584c926d94dbe2e89190a6db037c2174c45872210d261ccc45234230e29b5caf526d3126c57653678d0e052c198533d8aba144c99e5365898212942f484d3236a18da967ca2b259e28b29b1c53726a14cee03a933a8ee71dcc18f5361a6c20a9c1548da2a6c3369c15e8dbca2170c24885535f8cf612329aec4f503ed4d6e279914aa6b309848a5409580ea02529abc14309294d4e03a9352a6ab14a402783aca6a715741ef517d8abe09048be5351859607da9a7c67d0d5d4b8e1658290a5a318949684cef99de194c6924d99806e00c46cc4225844a0524195519da33a0e6a0f3c03f25c507960e581e503ce1c6a9a6c79107354d2e06b85cb084d4c7698e87dea6931aac9a3c5210c054d162af8588a687194c2ff44dd89ba0e6a9a0c80b0f120de299fc4eb265d4cf61cd91250b0914462af8510a67711c41f053398132128c88253378ba2461a99ac4fb04654cce3a88398a66304240934b6585da2d92997c4fb0bf94cb6006932b80320412994c36906d60db40f88019052a13d40f95327803207e2992c07301294c8e2bc808704654c862af874aa63f15941ef531d898e02e40ca47138e2a1c4a98dc79307314c6629483a8a62f01e42b283e0a62b01d404c53138e72049a988c0e90bba0a52984c36906da4c22987c5d3051d4c360398098a61705c486f530980fe08aa983c529009e0eba22dc45b23194c1625d86b284eb0db41b38274a6070db41b3827aa60317448cd52ff86d60d9c18652fd80b207c297dc3610cd61d3294fc19b03424a7a2ebc5db0bad1a8633586a0a48b02e492252a3838202cc95184d6a5f3043c37e92f7837a049c39a87d309ad4bd60a5868709214a5637b9294a407480c1bc52f38cd60c7a978c5990d654bbe31182e0a5db1bdc24d91e4a4cf070493352eb8382135a089c61302260b22974c4a902bd4b9e087860d08b14b963b58774a5c7146c1cd52e18b4616e296fc4a309422f7296ec1b7026a12748fed1fd23c94b6e17a810d0c1e0b22729c15702b2394a96cc60d259220243eb87bf09ae4b5e0c08458a5ab4b4c59b849d15754b4e24d84a9156947a62a791e8a5a3047423452cf893628ca966c66922c14b2e0de812aa593183431b4b07821a043c58340e381ce038c0d652c78dfa489e0de9226a58b06ec1a686f905f20dd2961c369028206b2960c14106614a2e089928aa57f012408247818ee61e02900c1c324014af60a0918aa577174c30052b98dea0704252924ca56f06cc38084a724994ad605981b320db41b4876d0ed018d499638081c124c9497692e80c6a5670704958d22301914abe02080aaa26b1304087913509ad1cee39d873502454a96952814705194a9688e92a5051d4ab607881b102b94aae0db906ca55319a435052a78e721db2952c5db09214a8e20787ab8f561f52950c0a923014a7e0548172a53b0a0489b529185020c7a8bbc113252145668ac9176a53703741465299823a119a94bc4a50d794a568f29293a2b21a7a948c4c506c2184c14082c70edf1dbc36751618dee))) (q (q (ReplayFast.packedGroup 6 0xfac35984af083e0d642c444af955e0d0455d441f8fd21ed419f917c8783002c9c5807118c24e2c10581ff1806432465a43af848e08e466a417587da002a088c39b24fa0262026c4c9095d002e0ba804d00e2002c1d3820b185e0ae4606400b8016073c5ff83f9009a044420f8c96839f0f346524175801601340ba81cf075e04441e0855d00e21424271868b0b121fb43c984cd09c1138e005804d02ea073c1d780710a120f040888075099a132425e814f01321c943ca84e187f20e6464b44cd80e2082c10481ff074e301c6068c01053e0fd460244bf9822432465f411180e2327c0888d5d05723412257c7950f1e1c943f580990b12053c8c8441f80e2073c005804d02ea0ebc2ae80750782142426487f7103e1e5434587250132053c25e43c1806e00e41fc8c96875f0e9c6148071041632ba1d3c043265644820e7c175039e34541218cae839f091c1248c9282eb0ffc00541518ade08c2088c20903fe15b205ac2b90169034e64491a11935024e2e9934880a3070c3828379227a472a026c00b009a002c63a8071011206740d284c90a1a00e41cc83ff190601443458173097901463c787eb0a1a44141248c68809b0fe4636400b80e2132c005804d18ea33c463d805118e246841e08c5f040a2fea028cc8718fe31b4221850b00720e6c3c6879700ea02240ce81a502ea01441f085630ac2138c27083dd084e1c441c3840b01a6024c1d7804f079a2fea049c4430a1600e41cd878d074e024c38740d3990e31fc6368443011206740d2817509922bb466980911419024e08884430a1600e41cd87910f961f845f884cb097e132463b8391086a318c06981510c1a024a0a8c4590f821ef439e87dd02a213342574051884e110c285803907361e443f0878d0e220e1c5f884cb097e1324238847518ee0e4421a8c63039e170c20f862b0c5e1d2c2b083d70fbe1efc295845708b201441d6452b89962f0424e8ae0884f132c295852918be4684638441f8b86024e2fa869718d10136026800b0126107c9b883c31aee1b7c36b84c91ac210e423883fb0d5a4e4c6ba441f87863532049c04d001601c420f93710ace0e0c28680390126109c6a48d5d086e17041cd878d0b4e1d2c0e48c9e8b4f132c29585291986468469b442780e214349b885a70b8e109a2d3c039086e4cec3ce839a884f4dc42d34093883e01c49b880931a9215742b28d6719a2109c2d3c3cd1835109e9b8824f040a09e41308cc4812701c404984271832082c64f4427879a107a049c00b083e01c40498cb304160f34617409389c2013420f8567086e00e4038850d07361e343d7847108461e443f08093079a109c2fa869704163032213c6310992109c2a78be6884f132497c854f15390afe05992b28127107c1e6800b009a107c2b3843709c200e4038850d07361e343d784710846109c088807519561e443f087950e4a1b5c37284c90b4e17d434b868f012619741718a8917a60afc0de93130ecd024e2648be9153e12a417e922700da024a2d3c0710c6218a46558c8d191e2ffc1028313059632222b3c3cd192e01c41058c1088e70164165826103e1107e038841f08ab07fc652441f8996331c8d0841da1920f4a05ac2a719b10136005804d006e32a2026cd8100e202240268407078635b2026c04d07f634a2026c45526e2358c2e080b50a16354403a8387099210f41cd878d0f2a1c943a5804d1952107c20e8b24883f132411a859901322f5c1ac8d0c809b4dc46b18387099601341eb8bb6816b132c29585291992468469f400b80e2002c05a8d6d079a308c1058ca8809b107c387804d1a7e013c6b683cd1845013626591a119920ef40268c2288ab0724654441d8486343205ac0b500ea0224203841d0ace115421b8d25192e0824677919288ab4dbc69084550a1a00e467d84728acf01d49b784710942348422a850d0ab300e4239c0990e4a1e541cc441d816a01d49b7841d08e23484286803907361e5439284550132056468344559942090c683441d8112101c29080b500ea4dbc22a8d210a1a00e41cd878d0f2a1e443cb87250f960f842ac841d013212cc11a868b0b351156044819d034a132422a81791a02056457644558992022405a819d034a143401c839b0f1a1e5c99d841d02f22bb220ec0b50ac213245e98089080e15ec0a88bd5082f1c0491440b5a6de35246a88d1f0a1a00e421b839b0f1a1ebc20b8d590a4202d49a58cdf0ba6180c22a81591a0902d66a8936f1a9210dc6ac80390a1a0e6c3c68389099611cc3d38bcd177625c420e841f016a35341dc8d370a520e9c3a5870f0b4e01cc207877d0acd1e9e6a88089033a069424d849d08aa05e457a4455811206740d2859902f2341464f82431565105e044857b080d002e03883fb07860f1c1db8d4d26de0e1c03a8d6d14fe11546ba8c1f1a7614242ae802d009e14a499d896b0f4e1e6c1d784171a22002a53fc5c7183525ae3d0872314fd171e1058ca088ab01d426584c908e22f4c5dc896b179628345ea81c10166168c3808d3b070e12fc22a8bf31aea135c284855d0f9e1ea43a685c70e3934460e48ca499f7132425384ab166616645f54cf1878631ea669c4710992334c5928ab5094e2cca669c47119a6320c284855d26761e5c3f4910519cb1a646344cd399a605646344cd389922bb457c84a50b32) (ReplayFast.packedGroup 6 0x12948f251a5882a11628c9c4a906a635228bac117086545be249848d028e461a89ac70109ad44a60868126a243306475e51059eb6047a877c34b1a9143ae0a581450865042609581090c6d366608e82de8ff306d41a987f89ac719646b14d8981e2048a0bfd3611b6e0a946fc4163882a430a0b0c16102fe058a096c63d10121ce4094c12d030204a26c2c18702b9135637b84d493db27b418082eb135127b64f682e913752da65b4830105d629725b4cb6905d22aa26bdc30914ed35de02f81f69ae312d43564d6d82960cca6aac06322951c5e32983168783017c6aa413ba6c2373a07acb9b0cea2f62067c5eb078101de3078cde80cf17ac37980b3098e06e431b880910061ce43be819525f61d34093812b081e033c03b866901e203d4033813b0e2d359e78d8c1b1e75359637985eb0c6d358e32985269abb1bf40de84d69a8700346a14d599d560aa47a04d5585a207da33ac1c30ce900be0178dc29aa303e40934d49a39644f43c546758e0a48fc3c544e78cea139a69fcb2d0bd62caa559c01f0155026e07c8ab2812f026c00180969a7746d426b426d84da16ba69bc5f30bde2d0a696c0e1052134a608792269a23005c1174d0389da13a4165935100320a5267dc1bd24ad33c60de913499df06cc89448238482208a40fc513103d2fce21b8bf2900f126440343af80e60eba672c0390731337e379936499ab126c9664cd3836e4ba226ac34109a930ce2998c32911f06dc4474bb783822eda665c50d23b9331628991049987127496f4cc186b6486265fc1c1234932de25091ec89a7130426945678a36159a10ec241043932d601f8d98995f0e0c8ba47f1839a1fc23e6c24d0f991e2e382878a993f13248754c9b8a1a1fda10ec0730abe0872645c5170735320e021810498eb189494c4c718a6614d43774c638a6e4d62630c60f058d317e1109366988b050c2484c398ae20f9a619c5690a3a141a614c05d0359307e60f8eef053e3ae260fc2b705423d9a60dc44308923cca60ccc19206a0af47784c19854e0a9479d4c158bae0a4a608c1bb024d300e0e8838d0a82453a447c49d23c92236446888f0a0d2fce2388cab09661ece3e487b297e306ec5524be797ce03ec0788a6e97cf288c07c8ad2977310542508f24976f02c487691d295c3160437a85b8957702cc2d18410953f01fc1184a7f8e0e196a4b8c1c5229125ae2d19378900f201c93684d08fc306dc0ae47c183824bb2347c1b702bd107637e92c881a71a3c069936f083a313c6b083f90a8a002c6b6939107d2353220ec3fd01a715143e084270d1e034c14c83a308391f063478ca5056e34223d7c5d30bf91e9e9b58aee8ecf1bf496e468f8a161a3a3a3c747191a0adc66c4747854a0a84649468f8d1e082410683cd17fd1a3e647820b079a301a318c2b7056233aa2e3c07f04c208aa14cccc70a8a18c42138c890532333415c8cba853306a4372850b19720b7c14c85c68c6318c46668cc72326194c65c8209191118c615d8cba8b4f0984198417580324d72069c1750996034a0bac1750b4d15b6165830e82eb0ef468183bd193605d4318856c82eb151415b81748c633304317c0590c57010403745f585960a4400c93508b8f439465b45a78416169a2e1c1710205169e2658c15234230022b6c4cb187115860ff820b180114ae06e8511808a0412285c6532325138e271829905563362271cceb053e335a213c00b1866109c2018c82884f002c619852b18ba0724288850b190e138c03884270a1e0e1c3a387930ac231b42b3c03f0731158600583fd1865142e28585118aba157c63a938b18c1142e2858c5d001630cc038851107fa31b2288c5110a570fbc63a4511880207242878427071200fc1cc878d0e96172c631879718fe11c41f0807918c208240ff820b18ca317c2398bfa89c7132c26485c10b8631dc6228c6289c3070487744cd839a1424990437585f2049c8f78374809b35642388d668017002c1f6804c875f08f40ac8098809b002c03883af099a13849c58c610a120fc46368039009a0e62270c071075e1334005938b18c231fc270855f0482142401c84e28a174dbc63b44e399ca207a266c3af02ea002c9c5807119160fac65484cd07d2325a266c55f048201cc28483830072107c6599371194210dc8ba916f0f1a1e543c783190f5e1c943f58c810132162464684a3269512be251843589522f4a026c55f048201cc01c804c883f0e0c2218511224a45d21e0c5ef17c10ebe657817580e205d41d78c83041607fc61490c919950ebe1e0800b271605d41d78071083e10d42138c7703fe317c2af80730a1e0724104820b18ca2fec02c84cd07d612ba266c3890f6a1d2c10e85cb04ae318c16581f0895f31fc2af80370a1e132439087e9095e4c3221ac41f0782002c038838f0996132421a8c63099a13861f48c6c899b109c01b850f07060e642af81c90f1a1ed43a5828522f912fe3ca87252649107e1e0800b271605d41d7803700e2143c20f814f097d107e1e0800b271605d41d7803700e2143c20f84bfa61a1c943ca820b03fe0e641f484be883f002c0ba83c12716022412a841e895f162425184a909562f4a20fc41f27160ebc36f86d709920fac3598d0d095e2cf424e8b36895f132425192d31665107e2af938b075e01c428780890dbe1b5c0d282550662)) (q (ReplayFast.packedGroup 6 0x2b445b5834717250d4e1a993bea7f31c0437b8bb2a7ef129c24c8ad4a7c7144c67248138932204a136c57304d942b628d90aca77715ec9dd521d8b524872907c67b241d36663128d989aab15046aa524f8976493a8bdd3e322f54a6694c9134a247448c8324e939d2608241018f4a9d273e940fd8fe6897f12fc1cc4e799d26397673c8249047e091472e4e79a7ee398411d8e78a7ef091c7e653f59fae3e2c0ff908ea7334e6488a53f381060c8c072814c8a6714cc2d74fd1a1063f440ff8f8486e32e64569849d172d04ae09591ef06e14fc602c93ec8f931f243c753e9a19610fc79d51ada35a4fa476051ad887a112475b4feda1223f640ff8f8c9f9f3f3c7bf81ff20ed3fae85781ff1fbd3b2675a8ec903fe3c6a754ce771cda07fc7544e7da1aa3ebc0ff8fec9c8339f47204f439b623d0c0ac820b1e913d0e9f391ad1ea2054c75e81fd1da137766ee8f43041607f47f5453b8a7607ca9f7cfd11c2a07f47c247578aca1d5c3f851e78e02479c2dc47fd8ffa0de298fc3f907a54806968846c84db14ec13651ed892e1aca7f7ce371bb607fc6e34fcd848209247ab4e7d9cfa3d641208e649c83402c75082391f4d36e66dc8fef1f6207f47204db99b7237340ff8de09b73082c6dc4b19837a47b21a7c34f16313f2e7f381fd1f491ff63fe92009f3701e498f4aaf86362aba6c9c2371b2538ce22184371c6537766ee8dc903fe38f27a8ce6903fa39d27a7c20703fa3f327a6c2011ea51c6e11e8dba80a7014c38d4d919b2207fc6ce4f499cd2081472d4f439f5608147a64ddf9f3e3aec2208fae9b973e6c1028f489b733d441028fb09b5f3d0c6d78dcb1b72080c6df4daf9b5e08240fd8dde9b5f36bc7034f439e86083410082071e9d3d0e7e58f43040a3de27e5c20b03fa3f2a856c5130a1a3ec2287c50f0a2a146c85653ed8a76452a9f5c53b04d2452a6d7c1ff1ba936b69f58dad1b5e10f46db53eba7d6112421f8e32a7d7389c2208e1ea7d310fc7d04f478f1a1e5c1f04deb9f2a3d1c1028dc29ba337ac0ff8dd0a7cf4f9c70c8dc103fe375a9f3d3e71f1208147a253e783fa082c7ea53e59f1e3ad42208f989f73380c7ba81fd1f913cfe7dc820504163cfa7dccf5d03fa3ee273ec23b1cf9177611b908481d3177407453e1807636b29ddc5130a312c6658c8ad6a00f4f8480353b58dba1b5435952998e024dda0bfc1b702fd2c665b78343163148fe17a9298a00f4eec9da4f259d22091c7c44e939d26401c11c8f8a9e333c9421e8f1886f31c0c1bc52018e0616e28efd1df0b6d2c3e91f91389597070c38284d7227a48021a7c34f15960cdc55b434f869e0ce45875395a36e4e548c553e3871a0e2c1e953e1a77606ec0da8a2c86a74f8419d835315954f865c2833916014f7e11092c0a7bb19a409a84a309011de6955877906414ee629087ae9a7714e42d749c18dfa34ec20e46eb9382281a374c6eb0dd215cc11993b9010206b2630cc61030e0c7a9edc5e9094a4a529ecc359140d019e180860d021e019a9ebc95525a14f5636e86d527a712ec97849c19382270c1a389eea7a30c049c953cf867e0d0456e4b4b816602c45a5474386b21d0a4e0c33b06a627029d9d17f276618029e6c49b15a94f2e77b9013054a3dba9e4c1c309ad4f1e2cc916681d303a421953c5a78a281418089aca78b0be417d89baa7870d341a589cea783066416f417f826605fa969c4a925a54ee604193b8a77f2b5c5b78347175d0b1608682c4a77b174c14853bb838606dc0de8a22a77315cc11953b389d24eca9dbcadd093a2ea2990d35926412b3e19a834b069a2b3a9daca7503622b5a9d9c4eb0b5d4ec61a5834d160901ee03e807b03594ebe02380aaa75b003400780bea75715cc11753a985024a2a9d3c0fb14594e6608e934905c1334e9cc87328e8719a425181350e85208624e813510411a3e254868f19a54e96087860d27470c049ae53a181e203e4560539fa3c6061c8dec0f3237936162538d8481ab1bdc06a539d8efa1e1a9cdc0dd261543be17d90eea73304d438f517f89ea13ec2d7474382ba1d0c8bf5299821a183c94c48db87220e3496888daa72f0b7416d811922954e560a4822ea7271bdc07884a91b094b7625592dca7230ee4234516b82660cfc8b540d5837a03e425280d4a71f47848f253878ad2166a9c1c1d103aa0b6a9bdd1b50c7136160d891e50fa61f4439a91511b0a049a9bac6dd0daa1aba9b5c5330aad4d9637985e90c6d4d8625380f309a24784092535d81f217bc94c535987220e34230534983aa0e442ee850690df21bc438850691c3237c4708506a6770aec7d4533985523d9a8f1c1bd01e6478c8d953318ce604e4240412d81f2153c37d85ef02594cae04d8a3d01f62872990c11b08cd18f62e886008c7318f435d8638a62712d424952f98be603ec227417f82fe13428bac46722ea1182974d18709294a9e95382c68fc304cc8a887e0a5bf19a409a92dd8d3e1d0c0ae52d3a4ee1a820b0c0f302c14b3e0a184b70925483e25c920ea59b4dd404c5299a66218da92bc6fd09ad486600f8019017d47b68f184d0a3bb0474170512181e203e4578409b81e2026a60cc30b0cb91a3e8a991e48c27306489086131f6505fe8a9868e827705fc09d476f8e02489a309c2a9057a3daa089c3630c261dbc08951cb8dee) (ReplayFast.packedGroup 6 0x45c20afc133068e057a8efd3d7223546fe38493049f9b13ac27d860295872b3c9e78ac29a23034ca124c618996491a547c5d7052928f6133914a8f9b4af419786810c05060e021943a819709849ad87cc818b03140c180ca944f503431d488586c6043439e47b7a3ca11443db87d08eb702cc8df8aba89074794936848281172a3454589b10116289c0d9875b147a22148af870104e648bc5274885910a2a3c385808b144e12a46308a908eb71d6c443c23504f11d6e4d8808b144e1d6c5488cc115151d6e5458885151e1c2c0458a2706ce221c4458d11092e127454484c90cf61d6c35685f90bee16ac377861928320f8c8b7475b8116289c4d880910af61d6a688c9b10116289c1aa91f699ab19f453ec6b107fe1aba442c9b1151a2a2c2a7888512d629f2442ca8d1362221451e808b144e2a2c6608a910e12024424b849d15121d6c33d9238910b2a34139888498c3125c24e8a890cf64bc2442c9b11516153ca378a4e8feb19f48b34773a7fe444a3afc4e909ea180a045c08b1519092e0f981f109e63442045c24b151e1fd41858a5901162a440e28a7d18c226c44428581147a09cc05492a1149e05e4532941b025e19ac1a082810ee61d7a442ca8b24ca0704044888498c3125c54589b101162a4437a81c123a648bc5278273147a22261ab86bc910b46040bc8a6502860d0466a8a888feb092c54787c58e1625c23add26514f91d668ef91d28497092c51e808b15220d5c2f586290bfe0e5e0eb8f8c849726c41258a8a85070d04630424b83820714546808b15221bcc1398a4f0a9e1694917937925da02a424b92611511023e385945a811726c40e28709151a51f40e2870929022a241398a3d03ae12ec3e28a65067a022c2bd86b50d6619e433b93bf1f9a39847c383ef1f0211c47c193010866039c0bb408b84e628f40e284bb0f8a299419e81d70e125204544837f1112221412580890116023c0bc817b027a0e9c0828f8b1b823e1c02483ed00d23dfc7c0839708e21e347c1870f01d20a0c7b1424b83ae0cf412587590eb61dc43fa929d0b6e29642a7830b151d52060a1920f097227941fb8178a8ff1c24a3ed24f04f151ee2f086b0a8f312ec35a5477897605eaa3ac305227151ce0f180b10b4a1ffc910d221019151c6185861b0cc54a2617e806d037203c49448ceea8df1694a36c70126ee4baa920c70124824baaa35c4f309f60a4c9cb546981d24b4293ac41525cd441609481bb24e939fe88281ac9cd739ac11b8e7ea8cf092472f5465a86240a41528f1ca4fb49f404b4d7b860a35eaa31c4f309d6155aa30c4f709de155aa04c4f909e2155a816c1d328113bb688a90e89b030bec1a685eb0581343630d82dc99f3498c0b94cc986d20dac1464ca9837606fc4db4c23840a034a14cc2991951014e0e580528533332461183cf053133266648d8105723432664c29903fa081c6648cf918ff14dc8a3429980e2082c0ff8c2301a60a646c082bd219231fa6b2cd651dea10f47764d65889210fc8164c6185d60a04307866b18c2200c6b24c618ed21dc4630545f895206dc94a513da5d644f41bc47c5a57a05048c0852b02ed1eee30c84608d731aec35c841508b212043e287ba99a7334c093545d86da16b437751fd836e47f2633cd0b19fe11146335285a50a1a7aa2dc30b12e151662e785d1188951560a591ff08625152a2bc14b28ab1a1c19750f9808643e2a29c67b092947fe0a591fe8d0719fc34185068f33003c3cc5451898e13045dd544f84c23552001c4c70986000aa26c4431ad5512e38a9318a89300e4a1f879d07311f1ea2087c70f65511e15c8cfea88b095c13c50f7848a43da895c2492255000e3cd87110f421e341ee8003073150fe26384c3287d510e22187b389861304a2145c1898613142e08439288a1ecc21154458986130434984390959510e34984aca883131c261855d07b54c6626384c5263150fe03a83dca87b130c26280d108491f1e3cb87c6a877037c0145439809e0eaa9fdc4bb27f550de2ae83e0a80702e4a014757839a1d5aa1ac36b0c361bba885c1b900da442aa18d431057a0a9c77554338c42119aa18ceb505523d92a17c5d7051d50b6a16897b0bde2682a16c5f30bd625e2a15c06d027517562ec85d50ddd50a630e86ef0bb211a27c7c4391f1d3e7e21e8f9ea84f14dc0fb54258b9e1734377542383660d6c048815ea84319a424f869aa83f0c0ca0ec70324054a4e37b84a50be619ac8dcd293099d33de05c91b899eb33dc67a81aca83716a40f187fe961f1c140e18b0ea833185c30a8506a82f0c0ca0b5203837e01b490180c8a82f01b496591ef2271504e2a99412a82b19ec33b86db08d629fc2fc91750766453a975c70125d54d0637e82fb26821072a09c555229d504638386aca81f1bec97587d30faa20143f38633281b1b242dd540b8bee29fa215c42b09294fa629e86eea19710dc22190caa3834fa48e08d66a8130744138413f82f204fc1f35233a4660b82a03c341069a2db2a02c1bf06ed500e2d492450ec20972a00c7930acd4cbe854843b213d439e290932f0b352c368738349066a2c32873d0e7162d4fa69f490aea7ff13a4279859a9f633ec47aecf5d047e3e229fec1a102ed4fee2cc86b4a77f2a7c9df82308ec31df43b040d381a601c29dfc08302f14df6380937c96d7)))) (q (q (q (ReplayFast.packedGroup 6 0x211c25d830100da232c09688bc91a70c4c6d64067908e1404277827311d218a42fe925b060218a48cc806711a60c4c03681d71b7d019e03685eb071a0e3c6158e2d1c52373c0e4806706ae3872033c38111ae236c2048066a4b70c040dc838d0722259c49080b325a2260c087806d24b523a6139884723324a2447489211342075c03682fd061636fa944c273108e46640369289114a234c04788e4a513075c1ab8dc0a4ff224c8ff887a9ea31f04282935924fd3d267a4820b1ea149fe0a78023002a02ac42384970a0213bc27e84f7233249fc47088971c624a2293fc1b324fe0d5404891f71b2e01b444d527f8a0213bc27e84f711ae238c43780b324fe474a9acc2730f8138c61c68391021a043c42bc91b25a225fa423c85f10c638c441d81b7092e1c048f287d122a209cc41e9359108e0d541c8838f23fe216c09a81b7092e215a9acc1b7092e04cc1a1885782ba215407988368d431604350484390864b4442b52e59aba20da718c4bb10d2218c27784fd04e620f42cd8b198b020d5c0eb8f8a8a0b1f04282885100460e2c00a838f10c6168c972885f1632210c1858837037a09cc20b883d0af6160443484071b5a02aa58cc85f10aa20dc718810d05e203e458c52e590ca218c2a7886310a2217c42a88650df6168c7189377099d38c6253849910764a3c42d45058f82141471851c1a3822654380899aa3831bec37e89929d9736e46ee869927cd14162828dad04e6007427b838d072225c438594611d9607dc968838b071a466423683d29d97053ca4b850109de17eca30928f23323b2a6d6c1c506fd14161398dad25ca0c2c28291c0a5cb140401384ef002a0414300949302f547060e2802309fa47040bd81770342050411882710dba100c8df51c1804e005408251a7a0c209c26d6d1a71b593b2e27784fd0b363b2c972898f09322662765cecb238216046dc51c19316264c24d8ddc9d97237424f8ddc9b5b13bc0a794970a02009c00a8603020a0e2c1c891891d9607f40ff8dad079e47028d3c14f292e0df494781c506da1404013801d09de13f41c584f7002a0e4413481f705a60c2c08285fb285a05dc8d381410d121bba718c7c100460054718827301554b961c58391233222840368e3ea4bb264c4cd89c1130122fe45692d1117d38c6718925d09de13f4139859a9c6349742bd850109de13f427b8599129a38c40d9935911ae238c46e85a325ca23829acc09106aa075c7304d939b2e364c6c74e31a4ba2534384857b072222e446588c3098e02cc2d19359115a0d8c8cc886d0372043403680c90e4e1ea438f920d08f211dc7185359a6b2452446381af082d4d661c6839125a222fc185886d119a442e37d89578a9e442a4a6c38f07224d7a4a4c5a3082d250e4a184ab095225d24a1c8bd094a231a49fc46b0c324d62440c24924cd213e07d85f325b91f0649f894d109e250c4ab88810f822522a4ec72d0189250e4278881128525162a7896a9287253449f80b3129242944a281c101921cac3ea91d30932250a852c38f072219ec25a848c916f12dc94747c181660704064872b0faa474c3e092ab092e251494788b6a117067c0cc81769103213c0368880a01b431421f8f32a0074304852843d219d1ade35b908b200608ec7c346b7a01a1adc7d6549b87160e4486090a5087e3cb2806c237048a4032a4cc0a9080d4a3e0a1928ea92f22f43c0c9750f0221540e0925d0af625dc3809229292b168c4ac525d87160e3c20347818f022154a4b894324ba5244445525d825e06fc0a0892706c252540a1896f0986022492e54978f025254044814312de130c0a0892706c204bca4b925d0372022aa4bd491011552560598958a927100c35a5491871a0e44086810f11b3244496889688f03009c00a948d0f0225ec013801511b20d344a181c5291d236646c8974a91f04140bb48d98f0225ec947896f093602a446c81d71f0d1e0628084ef0f02180435a8403291d505e15c8f668f034a3c4b78501004e0054a0b891105224af44938281111604141748177038a250c4ba83350f161e0489b548f804e0054a46c10502f5505e0478943071a0e4496889691116043c42a941712e94fae185861b06d60b7416d81a902324fac377548b8bb210b2a44c33b27b550c6a1882b91de950c6a188ec105463abaa18c2a105763db28b0c4a9036e4582042c08507cd4a2ea18928a8ad315a42b586eea90f043417a92caa7a30d649e8548587664e663129398a9071484a40c5d10c053bbe7988eb9054e3bbaa3ec2b30556421aa38c5970b22141a8c9d12101f628ba856caf117362f648c98be09f3b1c1c3314f919f223e7421f8eb89f2f045c9eb4f958dc61b54331450f8a1e42b47cb85091f2951962fb85f90a0d516e385947096e70d645b9543b8c321894189541b8e124d3a74cce99087a3a8a29ec53d0c320ed2a06c0df19054f5e30c8464a77f3af41508f6aa6b7095c6aa4a6f811629ba9aac7070d5e1b6c53f5305a4da133a972c49d23cd495e899856684a315bc1288a9ea2c7070492b45b5a2c616d28eec62523b94a2ea328f9888430a0494e92e525150e2602783890e221c3c21093069ddb3bb48d052f186f609f2932c5d50865491e2928602a4731c449aa5171854e0ae415e8ee89deb3bd415282b720493bd6789829f1de943c611f858921e2) (ReplayFast.packedGroup 6 0x2564263931c832b52440d8832100ce25643fc84c70f0e46c40ca4813868e0c840a7850109de084c2fd8027071600541c885e9020241fa109d0a50425201e1c5838f0b325262338c6db28f618da337c321071a0e44417421386420e341c891c1042625dc4c9898b102612644c092d1123e19bc26787d3100a19c403389030b52258a338c60f05de352431b83370672178447193fb119519be1c6839110262604968891f0c1e19cc26084990c5b0d844034213a3820c84316896f130e2574260840b06c20e341c885a31066455c3a686670cde19c410988c3036e04cc8d987db238e019c47d80b9112633c4442897c8427168c418868b04264f243ed87890faa1f9c0e1838106ee105c2dd83370a8e210e2a59118842712ec03387c111f64f1c05c821311b920ce3e792eb10b518b68e0836106420e341c884c30ce604e4316885712ea496c3ef87bf1066246c968897f082a4b9c44b48338986470492d832110ae1b3c42f942d112e06e4442462da38218b438e482f8c1a183c46c48078e9a1f3c267471d8ce6130c1b0832110aa204c421860f0e3a1d343e792e48e3b168c428462d827219cc26183610642070497587cf0c5a1834403871c8c5b4bac3e784c306420e341c8862d12d24b44488860f0e3b52543a6462da5d61f3c3e181c109861a2c24c84830902106438e882f0c5a183c3a685a312b518b697587d50fce1f3c0e0838110661d342dc93790c1615742a5862d223244f4920806711f11c7697587db0f9e07041c683910e3a20cc3a6860708d2042c39e80b3121d20ce2d1890e8e3b4bac3e781c10c1e1d342d185a511e2019c177913c8be3168c2d4890288170e341c8860d0c1e25f2190c995133647042058321120e17c4432468f8c224c1a190c979132a266c4238321131a102c3ea872b0fb61e24033896510ca070c24c837901664de410680c88be30704917440b932a25e4190898d093247042674321864222dc466432192f2265485289a1094a0e441c791ff126619ac237899b108e4704419838107160e340db91b3068e04cc3e787d1252a4b4c34787710f5245442f885e50afa0c848e288e100e6110422483cb213e425c84a896508161c72a52cdad0f814d060e19340a9471bf444754a1a3c2134aa4fc2e31b5a20023b3c6fd111e1f448a881b7093a04d43b382ad02b5227e1c683910c1a227a920c1c12481526e1a6949385f61e2aa30c38f07221d3497d866924b930460878c10a8a7140427784fd09ee0e341c8860d0c1e22349688876a28b07048a24857871a0e44306860f10ad1fe618387f8a85b02cc4b0527f871e0e4493f51c5868e4712487c38d0722243c968895a90870e341c88842a85704dc8c253c18dfa0e341c88637083a227e307889e91f30e341c888ed25a223e245fc38d0722183430788bea63b16a498e5377815205ea4bec97d25a2245a9acc67d0d614a261af836500ce23fa92ec98723fe24ba92dc5a312c146c60598854a33b12ec4635141837243b603694729f970a44a184f518b4a258a7a3c61b0cbd3c7e0d286ee9d33091c7c24e2b807e146c715494387160e444a1949b0876111484d4e2d9d323a5a4a1c38b071e0e4478b8f1f1e463cb42388437128538ae8ce8caa9c53186c16d4c2b80ce23d24a6c141065510a626284c30851250e4b7894d251e250c4bd4bf585720adc79848e1a3321b0246bcfcb041608147a5486389362fd2423c5a312c91fde28982410b0a44943fb47458db61b4432f46c1871a0e2c1e986c110c61d1403387c1120651848e6870b113601b46ed81e3123e0c2c30d883da78245223a2c6c113261c149e487db0f1244e4181889a8d8320f41c7839110be235c47086bf0d821c0c37a8067133223fc058889724d601b4718872b1c5e38ac3a2812f08f2211c4c348e1907a217c470885f12c202cca0f889691c30e341c583d30a8a019c47f85a5016216ec3fd872d24d6225a46bc1b9112d20f6380883d25d6135c0de8836907b0e341c583d30a8a30ac41e8701071a0e2c1e985450faa1f9c2dd85a30b4a1f6c3c4885111e20704033827322820de241ec50109de13f427b88e311c220f446b870125d6168c9bb4c2b846a09f413c836f00cd2516238931691d301e42b28f4691cb0dbc13e48db87160e4445cd1c9214e3cc421f90c2914b1b6c357489f92424b444c1486f86c60d944764847871e0e44a2946bd8382031a282c1c121da4792033c7c10a0a3d4403388470d7921b68b88ef4908f211c139850109760b0c0138291092e14042778603002a009c8cc886f020a50aa35ec847092e232c46391d30faa1cac35e886c825b1bec09646bd91720e5e059926a80cf3d443e080670a0904b605985a30a9e46c2033c84700ce04b435e8397114921c616981f6872f1404277827310e221dc18588a1113e17f41ab85eb072d229642384970a0213bc27e84f704e6166c4b8870b11b6229446b88e5128a238246dc38d0722267c4c9899b123e07042f582ff25a24972452c50109de17f446d83571149236e4b38999128a2682452c5811f16424c159904290df140427784fd09ee21bc450889b1112225a35ec2731196233c24b88a506ae1af4463412d80ce12ec4364067908e019c096919911b623a418584bb115923a600a80271b5a03fc03682fd1b5236fc15b8dfa91b712ec466412d80ce)) (q (ReplayFast.packedGroup 6 0x429425d892b0932134c3e98735100a0bd409380eb128611b4229908b05de11a430786d30ce10bd60c7801d06420b8c18394a485e70c8401186fd031e00740ca82f3124e46cc85287d312561ef418091e305ea49d41774301831e0654086810f05dd0bce00e867d07220e3c8ff832100461bf40c7838d06020c1c18d91e30216238423684690da60bca18dc321031e0c1c011896f093a0142180c01d0cfa0e441c791ff0642008c37e818f00ce1f04384805305e6102c4b7949111ea208405c895885e70c8401186fd031e00741c6839123661f4c40291e324aa042c03286c108da11a430386370bc229f2029c18f06120c82011c18f003a0c844ba92891c6242944c3885f037250b4011830100a5008e1798067032a24bc00e802309fa231c8ce880706350bce42f818f037238c4190885712ea1bfc183935c80a7130c029418f832a21ec44b801d031e12ec403802309fa4964117806705e6527c02842f3803a063c25d8781032a126493f418f803a42940c7825f12de22f424e897484bf097c24c84a71185097e46384a1130d063e00e90a50642063c12f88970dfa134c8d981c11075097e190896f117a528c4ba418f9116097c0c78195082a49fa12fc7d3100a0c8444b86fd0a0213bc27e84f7071a0e4412f418f8fa62014190850109de13f427b838d0722063c44b86fd04bf2234a2992d110ee097c179863684bf222c2f78320831f225c19086fd04be065400e90a50fa61ef4190860d08b220c44b7818f031a115c26287cf0f5220143458381131625742d1920d074a1d342b183df0a9e18ca1efc5e30bda139a12fc25f07be114c013838b002a0e44236810123910f7e3e787c30fa61ef4190860d08b2061c240866d08fe158c22b87d50e56201400e868b07020e2c1c8882d10aa22f41ef909d21360f2c1ff8977213e256483990a10a52220442143df905a0c8437e860d0702145c1ca878d0f2e1d2c29483a50c760f7c03a876684bf222c190860d0fa6201437e87bd08ae18cc29487cf0f8611640c384810cda1b1423f8563031a1f6c3c491570f720e04227844b007a14341cc878d0e96072c0e6825f0f1620a218ec3ff0d61014e0798cd2803b00744cc84790be20c842f486f3003a19bc263850109de17ec0ca838d071e0e44497928910ae47fc4c3849f2842014c408946108120c741ff90be88f300742f88195071e0e4423c849f24b911e623c85f1064217a4379801d0cde131c0ca838f072224bc944885723fe261c334869f102e2044402946126ca16a447f830500cd11e62f88321003a19bc263868d11c211e494487dd123511e61c683912401014e85a83ff216d007641783210be21c7425283770fa620140ca801d0c5a243200ec3210be21c7425283770fa620143168391071e47fc2f8871d094a245c00e806706de2004028401d8a0213bc2fd847b06421bf438e85f1094a0ddc3e887e3284219a43e787a90fa61ee43eb87db0cde131c00e838109ee0e341c8886f03f223b42d480b9248a48743ef83d907ae181c30686090c16244c2348877021606f439e8479026e112c2278fe30a2600f4029471d88f60c842f88391071e065449b91ff131e12641bb87d3100a4f0428084ef0bf60e34179892125a2260c20a846d218511ee19085f10bd20e441c78195126e47fc4c7849906ee1f3c3d487d30f7a1f6c44f86fd0cde131c1c68869133e070405985a3241a11ec49092d1130610543fc447b86c61d3423d8885114119be2f8819506420e3c1c88967124a25848ff84a506ee25743e987cf0f7a20143e1862d121e183420a8459030e4612316c60f05e64d922f8c95912ea0c844bd8391071e065449391ff12de126c1bb84c30de61f3c334866f08161d342d1897688170d7c1b28c2a863b0e2c1c78391213242e421e90bc863708bc92c42ef871a0e4449492d11219084e36d86b0832b084c0ca8321063a231c45e884700ce22a446592b91075084e177928f042620cc4ba421385de0654a4b8321063a1bcc335850109de084c2fd8319004e008c27e85e9094a211c4178067052a08cc818900f063646e2177c49706420c74379866b06c220bc205866f12ea244426082ee8817125c25b8813105e0c8418e86f306c20e341c888330982211c03385f10c0e183c205846911da04e40859453037a47943e7871f123e02c438e45f1892e17c426086f30cd618b22f8c84700ce17c47a888f0908f19ac0e1948890670c74190882f0cd60d844c3891b09861f764c988570de6496c3ee880526ca0bd444b42ef92b220cc3c387df0b5223d4033833b05dd20ce3eb84ce905f0e341c892d1102711b447047f9a5ce228218ec2131332084c0ca88cf063a0c8444f897b06c2130437e8813131e12643fc481386421bf42608213032a233c18e889f06c24a3c24b87f992ce133c3e787db0e9a1e242d4890b0f1751d403342ef85de1e2a1bbc6fd099d0c761c783910cce19cc9ab898e832b0654109881300ce242c1908999036e1bf44bd87f923ca1f3c3ed878906ee455c417831d04b6259a417c19504260c844bd8999026646f445048138642084c0ca8999036e1bf44bd87f923ca1f6c3c4833929250dde0db86fd0982227c1b0874d1026242c033833906ed204e2d489668ff3129c4cc41959026222c409866f06421bcc335813306c206c4a48819511ea) (ReplayFast.packedGroup 6 0x4c2a28835067206f427b857b04aa0224054883901fe04d4078838d250913de2da92a889df0bb405582c308fe1bdc0e9825f108a13bc27b84ff04aa15ec25b8839036e0d1c96944ff88fe097c422866b0dee20d419c81bd015220e44298133109d13de0e883391fa513be24b84a91072139e054840888ff00842d286f703a202c40e0922f23a64aac976849708fe022491b80c70af61cb476587fb09dd11fe01080b10b4a074c12a857b0b721fec396926b112221ac204c1c524c10d7e1858e28867307540e9834106b221144a6883885db265c17681d503a60d041ac892d129a2312176c85d00360744009833905da01bc6eb42ed90ba0ce400d801305da01bc6e0433980da2252176c0210036004c0f181fb03fa2464037810989e213e427e8dfb0616155a055d445004313c427f81d103a60424176895f06720d7c4a389910b4609cc42e88df0042265c2cd858115c239e47c58fd70ff602240fe949c8043006c009806f05da0d7c4a3810904e6237c42e80250042004c28188950156231407f80f11b190d7e1af823511c90d7e1af833905da257c263885d016606fc4c88703240e1e1c3bf87850e5a1df43f384e686730bb40848409125a13dc4a3833706760ce446f899708fe2312176c2ed0a01182e74991228be308047a5450180360744009806f09fa0f2c9f742ed89ee0bb4280870527921f6c3c481d503a244e43ec82e3060638a443a450182121024260884b1276248c0e080b306c2252c38092eb0b461f3c3ea92290f521cac3f3888109cd0bb628085f103861c1426b87db0f120bb489c45f1909624ec4a886fd22c61f543f391e91295158e2a785ba8a030744a0484f709fa0f347e8418f838201b40c744f7821213dc20485010ac6140e25d8109004a004c28184032919158e2b188d506aa22ba2b1c33d067e228a281c02503a2074c00981c50976459c36e82710342523a280c50106820d5c46a450191ce0cf449a428981660a22176c1d503a20b8c181830505da21d4714889c89fb07449f344f784e60422277c5450b75139e06481d503a2074c2d18abb25c2483490285bb070a15142848549040a3cfc7a087570b8a17243a6447f83a2074c25d93d50152469a23dc4a7128111e64258845067220e222ccfc903fe4192205c459130a102c462445988b2230424c88ba88b31274253896c881712844b94379837e0de2204c1d503a60cac19681a10dba40b21efcf491b22363a1c7c0b328390bc60d382708587006c009806e85130c0c901428783fe3a4210bc0f100da04a20f2d08d1f0e0a9c80f41d983aa074c4a6410984f62404084870111f9042608488a703ca21cc22c88eb021a23f48f188f282130764468847908b223ac0848409071e23bc28181d509e21a2c140860320490856054825483cb116447582f110e5076e0368dfa83b321cc22c88eb02120e3c477882b05e20b0c0ec81090815076608483df0212006c0e881d3002607647db81fd00de379a0ecc1d903b620ac1c788ef021211644758217042a11ec0ff847f05120a1c0f2447f83aa13c427c8557204111ee439810900360744009883f00de01b46eb42c383aa07440e98f6f20263fe41618fc488b321cc0e884590616042420485030036004c41f806f00da4f9c9378e1c88b307540e882db05b21b4c0ca44578dea160434e42c3842e0854144828703b607640f2410990e6240441f845905c610240ea81d1037201b416188eb23ba0c2c47b89050c1a043c37d810885870e3c477801b002601bc41f806d08b210240ea81d105860a041898df908ae374c32881ff1be911e648481c50e12493a22cc38f11de0cfc1a088a71b5a2422091c1b900da048a204c40905720a8c22bc83f03aa006c009887300de01b46de440b83ae0e3c47781d5061623ac1408f628813075400d81d1002610241538fbd03fa01bc6f84409907e006c009887300de01b46e043df920a2404a04854f1f110e9637a86a0871f07540e9894d114e140c27891b7065624240cb81a1034a0d641c783a50c06075477a8f8c874b0d9c009910687233f647c681fd1c390e3e453835903aa0094009887301fe03c41c6d1711d65097e0a5825e804f153c0e185a3004d0e2e13082768703190432586ee8667111421f905e86431b8c36a865a860f185c2a1430183364ff217ac033103d0bbe25084ab094e2faa0dac1b7036a06cc500425f83aa074c343833280cf0d341a58af4804f1c0c8f9401d8e06441200ac01505de097c4bf8975112e043c07c885f285a06e409387370e5649aa00ac8e105ea01941e58015003a009c08285010602019c3e091cd1b5e0c2c3298fcb27cd0bd6470830706de019c8e682f5079a0c6e1e58dae85eb007428080270616194c148919905e90c1e3e0830185de2c3a17ac027002a041409d42f3894e45aa177c2fd112e20dc44d92eb03821c043ea87e71106063c2d1928284bf24fc00e4195833245220c7c0b32561014e36e86b08047186c16f401d80a60e441c7819523fe0bcc0c78023037a0c8437e8027071600541c6801d020222f445f825f09a61f4c39a876b100a18ec31b91c908da4b4445692db040a521a00ec2f3003a0bbc25d949685df065400e92bd0a02009c2778015071a0e4430081050522480446d419585e6063c01181bd06421bf400e8195071a0e4449388b10602))) (q (q (ReplayFast.packedGroup 6 0x69435684c9065e013436b819d22920dc41f981e10dca06a416f83cf060a301c0fe8c8e860b0c145b244af907612ba1f9c3cf07921bb436f86d70a1630043ba9147180e0bf41f9450b879206ac0d4819d034a142c2b086ad8c9e0fcc17e8cf48ac3142c1e4851f009a1bb436f81a90dae1b942b092bb05ba1ab43ba810703ed1ab665c8207191115860d581a9033a06941e583f318f6048467a450b8792147c1fbc651099611b48d78cc687e70cbc0268a92869f07842b0820517fd0cde25784970dbe1b5c1fd86b2865f1b7c25786d7092e1acc1e4936f07e6214425783c926de0fcc68385990a42013436f86d7033a06942228c771ac2142c8a483f7066e0cbc86f92bb1082312a19bc4c9069e126425393f7156a0cdc56443f78dae067425783c926de0fcc2228c771ac2142c8a485991942341c2c6804d0dbe0694264801f01ba0cbc118834f19a21264253823715690fce1fd843b086e0fcc2578599009a13246808d1f08e2325c1fb840318810fde121815915690fce25785990792013436f81a527160fdc1f98331199e34046368c41190208f40ac8aaf19b90f2636b86df092e12bc1e486ac895f013442584af2719212e26482ef1096126424f8b00909713241778afb094a2be21e4c84b10ae214c9b88855088e0f2242acc87088a215242bc439086e21561fd8d3290a735a4221885187f63482425c04d092e1b7c36b84af0d624e32257c04d099212bc9b48aee895f132425743c998f6109c6438443079231b2423c65908d92106327800a8e33196418b404d892e06740d284c902f202a4420804d0e3220fc422cb2d09362c9241fc4a509322cda38cc1a5092e06740bc8177014a21040268719107e129424c86df034a132419e8845170520fe0d28497033a05e40bb80a51082013438c86df107e126c19e8b7d108b43ec197483f89920d5c5eb4719a6e2341c1fe83ef080634046828d15086e11c438c934b21f63362026c1a5092e06740bc80a909920134423884507fa0fbc680883f1a09211e26584c9165e2ccc20a8b26908b21040268357108901364208497033a06940bb937102f202a4683884707de100c0268699167a0914650484789922ccc1ab8bea908b132c2648be517d610545ee4843941a129450b4841892e06740d281790dbe1b5c9bf483f88e210dc5e9483b892e4e0241ccca51a4a33846b085011a9920de21985d10cee1ac241ac5f309561a7a0cac70b032a3432419c58d0b261b02418c00f21b520be0209126905b23a42b3461d8c3a045c231482ba23a47fa414c09120d90d7e09a835e9043477418845bb8e0216ea40bc65124dd0e360d9838c90274544a1148118a3e180a403c51d0b3501860308c28900315542a985068ff3052c34392f508620cba3efc0870af208ba3bac1e1231e14dc069476b84e6493a154cf8d05523d8a162c7750ed60b123eec1c50e12050c64f84b91fb51f660e093da8f831744875918a8f1707048aa461d88c231d430e82908f0b012492447818a724fa23b3c60d0932105496b84d2802b0054a32475d802a51c20c1c01503051a0e00a86828e7b005467c471f802a498a38ec01528251bfe00a94148d830054a0c46a1802a487a338c015186516ae00a85aa8cdf00548ae417d802a05f2336c015229d18ce00a9102822b005408a411b802a046a014c0150051141e00a85068c5b0d0494e46158d26161a2dac5f3094a1a7a2b2cf0103fe3ac2281cf3f1ba236ea095c1bb02550e960d18f1e85e706dc1794345868a0e92013c305004d140621b8e2a89ff1c2c9f544fda606344227cc1c3227913de33d93128857070c6544147828e10aa278c615281513be38293f888f703746644479802a095c01091d0881706c49b0438d89464b7a161c6fd273d07661ac93928227131408940ab8dfa4b62012c335279d006e11d8de8802700840098257004a0b0c0e2947e802707540e98025236e004c0ec801b002607540e98025236e24c419f88c8803702ac00981d503a600948db802108160954044801b176e211419f8838803702ac1c68025092e006c9e3440b89e202aa1c6c38d002622d40ea81d3004a46dc0558947129600842cc8255011211e423d8bb6871b004c1a5801303aa074c01291b7066a22ba0ecc92d067e2312009c0ab0026102c0ec82c3004a22ac277802110822474380922f23ca223c24b89150cf64f1a0ecc40b09de07540e98025236e00840e881d9108a24c4a3981e30eba082c7a241d983aa07441c681d889e3166401244ef838206dc41c440b8026246401081d503a600948db892d03a2078c0ecc2811f79004e00982c2803719ec20540138036004c0ec806f281213f223fc1b722bd0e360f1802086bf128c9564287850e398219cc56521e10bb601c930c804b0094161c02104bf095c13d41d983aa07441af402580420bb40128867133a04260e0870101ff48bc975402585860bb419c8861004a262412f893103aa226403682fd068237c40848281123900960e08021016213040ea84f103a213e41c68557113201b417e80251baa38a40f1891c804b226427c84f10aae00841b281d5004a004c8a3830b0276247407580ff021a1cec0ec813912610e360ea81d309fa0d041ac8931129a232219cc2c301560bb423f84ef10b20e3419c84fc871b126c33480210b4a1bdc0ea802503a6) (ReplayFast.packedGroup 6 0xc9c0728294828b0cc40a288610659242e8ef846c92131a1c974401f803e06aa481c5211205218e702906b04163dda3f2cb95173229bc5cf8863172d154628687e50aa1241e5448a8b09362a42482c1e319ed240e2b085fa92030bf417b82ff14f123fe087812a91fb0da40d548fb9eba09147ae823b200923ae4758dcc91f3126457d48eb91d637b247bcff91ede08ec82148f591ea36ec11f8dc091eb08ec1228de691e7073c86f48f1822a0c52477cdcb1b8908f673c8e6b047a090c7af485b9cca216c7474287850e39ba476c4e923b523ae11b8e1a8bbb177480548e99ffe08dc82148e78aee06b2472ce39040e3e9a42cd08510b23e9a471cd951b7e091c70448e184863a3246fc245048e3a12460c3690646230246ec36b023a18940d583290359236e7d2820d1b8d236698184af03e5189e08a84ca8a6b14d431348d583722722468c61f05b9233e30f82e08d0b020c11846818d0a1a04400463b8df618ea466c0f901f6287a465c5170a364eec7da48c99172022a463c6c10cb5231625493cc918715a42cd48c18356038443048bf8d0e35b245ec5690d1122ee2c9858d0c3d007e00b801e8e8703c43a148b7a242464c54647758e161dd245ac84103e122c69938290915f187c0d648ad895e07da455c2d30359187688e861c9153111440b48a7902e1124855456b8ad61a04283462198c2188428348579dde215c99c8fa8914713ec11847d983821f643618cde9143127c5d1489f893212945d448439086126424d8a12913b06f44d6489b81c6461a30fc6230c3e141a2bac57503592266321864d0359047e2b78506803f007c08f489789c6181244ad1212326022a449c6470cae06b2448d081088a3c3241dc83b2085223e360865c911b1ac436d85430cd921c629f88709117110c84842d7a606138c16b85690a0d20ee41d908e8243048455048858e0e1aba441c1f70e3e04540d548818db61b4432e416f82de05a40d5487b8caa46ba43bd045057a3bda43acf571f0e3e047b18f831f1a110c4a290f519550ad615a8f8c83f312bc0fc487381ba00a2437c525290121ae43580f901f6268a435c9b101e2271a434c6830919219e01b809490cb0af4843486189c60a421f3c57507cd122e24583a490bf0ca411844938d06124a42ec3290465216e122885984863a8242bceef057a0a9481748559ece0a6c75c41498292214e0a2802890a34d9c07442a990da0aa4759484b81f20be4382834b1b09211e23c82709083017c02d81aa9077083470d483980ae0154264482f8ca613a43004825803e041208bc465022e041240bc817104a3cac2218f14904b10dc21c8f1c902f3c6479b4781810606aa3bac61b18311d1e335834728bd1bbe0e291a88ddb14847e6859a88cf1864235866280c30ef41e684668017002c03046e58016449a36fc00b105d1b5e00587808703002c1c046ad801650ba2b4c00b0ad119be00592648c67002c73f463180162a3a2ebc00b28b9175600594288b87002c60a407b801601ea2d3c00b0ba9158600594248a63002ca1a450b801631c2271c00b0bad132e00592c281c7002c071426f801609ba264c00b104912be005918e884f002c8ad43f7801619ba1a7c00b221d0c1600586328533002c88341cf80163d6a0d6c00b0ddd06ae00581ac834b002c0e886a30d4e16348c78506833b14c43a540d394de2a4419d8a64816b098412a409389da155a038c23504f9013627a86008017067402680d300e207fc0e7800a809b067428f809300160f4432880b525763382005c19d012602d40268299034a30345ff8c05056e174c5fd80dd26162fe440b800a834b06940388c23033906960ce8093016a194428f81a5257632320d2c19d03fa147c1fb8092833b02d40d58cb319ce346415b8c8701ba320c61781ab1966346418282b7190e02d467380930dbe06940fe819d19990c1615b80b519ce321c06e804d0532002c9858c5a835706ac05a8cd919260af463480dd190606ac64980b519b2024c1a782cb06090d3e0d58c93057a31a405a8cd901ba4a6c14884f5069e07cc182434f8dbe06941988261060906ae05a804d05320ae415d8c8d18ba03740d5800b261630da0d5c2b90126132c4238ca4833b0b2c87e85a72535024e049819d19fa33ac15c8c8e8353007c118419d812602d466b81a90dca067406981e105be43941a7419d8a3e024c05a8cd7035606a40ce81a52576193c67a40b5812602d415182a1053e32cc6478455009a0a64213800b0b8630da05ac27f0e8e09fc25780b5192512be2578c69009a0a6400585c3187912be0498ceb08ab194419bc51f24de13d42ab4093895e024c038820301a5024e04983cb066d024e257851f05ee0bf4171804d05321bb436f81a90dae06740d286e508aa4e0c16e82df2292174c06e8c8101264aec3ba850726160cc43278c4f044e34246ba82491475033612080cc895f12bc65982af192512be15982ab1a31115617190e509c6323414b8c9287e747540fb43c984764d121a7c34f0c6231941558c68869f323c62e82ad19250cde65282b118f502d605a8d19053e339a197c261049a09e2182ccbb03fa3032026c32f07920f340268304865f0f2402680d308aa01c2182c0d3069e01c2026c3c90a3e12bc026865125760cdc1e4936f099611b41f68838809b0f240d581a9033a)) (q (ReplayFast.packedGroup 6 0x186c13e870b0cbe09e40f4826904c226144cc898e8037081c00d498f91ca23d410389419eb208fc7c2491b8aa615547dc8f75128243f4130891a928307447ba861b131e250451ac26904f12506324930307ee230c4a0498f8c36197c385838b123744c47fd44ff89fe2a3c27f85530aaa4c0c7dc81d121fa09a4408906889ff154c2aa93030c364e0c59b898f0e16197c5b78a3f09fd17c648d85f089ff4c0c2aa898f0bc2151417e8a47134a290c0e0946f146a28e41a784ff0ba616aa5b7c2fd14812cde30d93830aa615549818fb920d209e41348810947f17dc59b83f69473290c2a985550cce1a043418a39147e0d0424d915925d92d967a78f7c966f16ac13c4b2fa4260064a354b2585ce1c2c29882fd14ba29844d48cc10f8a2882408c6490c7e204257dd11521d21184231853f1aed2b5e0fe8fc490230fdc2b0881088af0d5c57086c508ad2ad617e82ff14892a464c7870b0a622a3e17e82e7146d17c62f88dc69513039419849a1840e38da4cfd47d1f0a0abc7d4487790ee3dba4c8c0e10525250688f8f74922f3a147b782472085243e17e82ff132123e672d81531d55215e17784a511f11bae033894081eb03d41b6827a81eb03d413e44f1854a406a07ac31701ea0ef4549830c81eb0ef41e68013079e03d4278830d0c3629fc2fc827b0b1f186c544412b869a2f7207ac6eb12d2320c1718065025603d49bb90ad1286268442b40f58b1e03d437a8857133e2a2a42bcb0f121e2e540878a6e82571bac13d812b10ae25a4641830d079a0f3c200864d0c3609541308ad70442257454746eb92d204ac42b9337079a25a464183c71f220c341e7806504f61bac48b82b71121245e78b8f23086e3cb2448c89120e91bae326861b05c6125c20086ea921f489c4d682bf14d923fe39690b08dd709541308ad7044225743758fd090af25a4641830d079a215c16583cd079e2ad47e88869a6763ae22cac90f10ad163e5488b9f11fe2f42095c3cd00260f3c13d812b0b1e1654496412b92d2320c186827b049e094c00982e30b2e0fb41ff817b122e1934a41934709ea174c8b9856110d209a4135923302160f341e78065151e307c0959080922f094c4b48c8307fe05ec186861b04f6093c1de83cd078e004c1e7832112ee265c3ae8917061a2bec21882a895f7177c33782cb151f00947e84a898b562a224b7c4fb12dd216e5b78341175d216642c8a8f10b52b5e110826504c2170c1704025804a2b3c5b64ac9a35a4f9255acfd1156a07fc86882bb1e5d2ad67f482bb1d992abe2cc827c8dd70d4c277805116d60afc3754aa1808605b40b386e482572a84177812b27ee2b5a549c46b18e92a3e1248e98847b397411e4a89932e0fda53eca7d05720a7c8144a7d9f320a8c7b242a9a8620aa252fc9651f11268638086f517b922be35386a3115d267e5e688ff173126765e8849b179525760cf895c927f3ae479882b91e1922a6a34846c81c3038449f4817839e0412337c66f102e111c454499b8c36196a4ccc5210ad21a8c2cd499783d60c1a245c48b01c526562de895493274ef42e988fd81ca038447e828e93230b9c52f498f85fa0bdc51d497f85fa0bdc1738a5692db359c4bf896c931b005425e49258e1224924c5c8c70c0615d68bf85608ae315c42ba4989a28e1c24351850a930f04a40de938e84df175c1e0826e930b14c4456492d89e216ac49649838aee15cc44c498185ee0bf4537497f9ace306c22290d492fb1c1c35848af86d622ba4bdce9f02a63cb214ac323266a0a524bcc141114d25de36d86d10cb525d699194572711024e27a809292e710dc861492d8e0e24b24b7c4ed0b3525b68578447215125a6008919492cf421c7868447210125964b282b7053e3bc24b2d021054a3c3a4b1cf651d6a0a847bf49618fe243cc98b495d833205ca41cc017107106962c981a4895712ac97c483586b220d22dac6f70b6924360de8d508e7b004c39e43c98a2a0f2237fc71d0dfd033601c80cc909f1c249ac47f78dfa46ca0cac30b032919fe2ed890c828f19fc0a347cd86b2213a272c55f0fed0e260a087cc86eb13941c441bb83760dd24adc6fb23d11d5ea428c74870f0e1c3ab495986824a4a4a8c2b705723c124a2c0bf03551d0e0d887429287250c1a6894492970ae41518f68928f0bdc17e8a7491a323440e882d8915310ec45490a2928b0d6456b494396020d2c5d74941973e0d6456946a1a7061a8249fc0e50355245e48b832c9277307c49bcf0d1f0a0a9480e493597ba2de419d8b988c6b1bcc2f58634926700945b9493182361192453c083046519be85588a72386205a071c0e30cdd24be30c8f9c8c4318840d6492d8d82231c35181ac925721048a541a38286068a494c6fd0bde4dec8d949279aaa36ba492c67b0359248e1818b0e91af2c1c09348bd91ae3fba0d1c1a3074a050445e42019246081c1008f44924737040fd8dd6924324844918f89040e3862491c209041a3702490d0411ede082c6fd4915922a3dbc7a282031f11245648a820903f63f52224c449088241ca48fcdab1d8e07f4759491d9eea41941058e029237081c0fd8dda895f4c0c2574919a3ba355496846f9893e2cca34ec6f90d3a48ac962491785160c3248acfc503fe4102489c2391bcd0dc69fb8370922340f47ba82431d11243e21888b8921b) (ReplayFast.packedGroup 6 0x4d9c44f8bed09f2285a338c4a5093231542ed8c45113e0cd45c1412984a64184186812d0026093c42888bd0f5a19c409448a18e0e25f492c86dd0b85216e4c585d890a3216c1a6833517091f9608182a88eaf1f944ce913923de304234ec123141d187e134827a8bb3421c22190748bab0074071812d061a07941658e351f4607f47f2412b82562e62196d36701d20cb419585d921d500762cc801c80cf153c2db401d8026165c49a801d01c6094c3ab861f26364c0c870806704f607ac134875d0d3a11b438683b90ba91a7600982e311261a0c587889f03c900762cb89350eae093c071825302f6187c98d894d260603ac033857b04f607ac134831700260b8c44986670d06214400e869d03c900765538bef143201b400e469d893e228454d85f30d39214642881e48ffb050c247461f84a61d5c83090e10b22165c03380e3025a004c127857b05c624d430f82e1075e1c649f38ddd04f61ff41388499094a1b7462288c68ffb09ec138859d0dba4f7c6228851085622843fe8bee926b038c18648c7961e2ea2450c33b093e2e02428c8a1175d1d66580849f15f11d5e033824f020619bc1d782a88cff4ca433f412984e209ea033c0e300ce0c5a069c67d0d59019e071830d025a093c12985990b2e09ec32c864705c604a49f38ddd01a600940cb8199033605ec170827101d6255c36e84910662019a094c36b00260b8c165826903d60aa40f2889301d61a0c4838b7900da04a439a87830fa61d5c5cd92eb17311d5e962913917b9034e9f38ddd004a05ec8c08179028603ac033c93501a62de4277806d19f50096012894300ce4d9c4628b9e8b2b3e6471381fd1fbd0ebe60d80e8872b05ec8c08c5481c716442cb859904e60df41bd812d049e094c071839506260df41bd8367075e1d648d7936b0eae165449f810323022f2a1d7c0130c3e0df41bd87590a8a024c8d7936b0eae2fe49f78359075e068c0bc4759917a35541e943958616004c46390fd0af60e54428893e872b004c4638545011624fc6158c2302f630a41ca8af1138e1d6457743959b6239cc07881fd1d75038e2cc827306fa0dec1b3812d049e094c1ca846d0626252c07191dc929711b4009824f12964b444548c1ba6ce25524a5c591076634ec271875c81c7355416592d10552037c081810502f2050c830800d27da038a1cac30b0cb20e5442882a9020605e409e8105001a07c460d41e5929607921cac367011630cc081918102f2050c94d813d020a00340f8839498670aa4615867f185f30a46ee467f83e622d433f84ae98574d9c9524c2982f62de40368db10f4d2146428866f1847040c8c0929a983737749f38c1518320a8c2218f649833373c7d982051ea5305614f82b9206a082c6fc4c01888610dc7d043959bba4f9c5bc839500da2bce6e782a31b790ebe1d7808a92af03a462f89548de73af415d8fb2875f2bcc5758af1138e2bd43798956872b0ae473e81dd03be3fac1ca87950e4a3aa41d78fbb03fe40424a5c94b1f5e0a7c818493f927e262e4c582a3282d262e817829f1f5124fe843901d054e3e1247ec6db0dc61b9c310489591fa0a42096c0f513160f341de8c7500ca0c2c1d382530b320ffc2ff817b127e21ac44a817b0b2a30040458af3025a2b7a4c5c98b01e9303621c909a90a32144988498b862609cc1be8367079e0f3400985990b2e16444c54c078dae141a602cf871d6605547304c019802219678688651f0930065fa8e6502b23e8a5ffc32110c20aa25fdcc1f1fa12fe65aa8a1317ba51bc5f04beb9b1e0834734448b823a189424592d0972b2e542c24bd3840e08347d5485f8106217a0d4c577064a06a43184ab3940e12a44e14829838220a23c0c0810f0100460088ab297a301ec9404bcb81ba170a0b9c177080205ca344c3250d1123ae47a88ea976f0ae48274ba3a7864f644e148e7a612239c54f4b95a24a0e625bcc843141d2dce03686fd057d2dbe6cc846c947f07040db89a291ef00cc01f8dbe91c3238451f88f6966f41346fe820b1ee12c96051809d0d411a262bb8688934312bc495499f81c20a424a0c99f20d124766ca8e8b0416397a245c48b03550b7e30f82de91b7247446d8209134117764a085dd048a08ec800494192823e9a548c5f11f710b5e0f582d6849709841254a3f847e09147aa49178a1a144c8374229845209e2474c5730aee0d3a3ccc799250123864748f7a91bf237c48b88e11ef528e61308278931f01b4096c1b90259237e48b88df28cd246e0d989b68037263c00d891b156a24724c7c01b12362ad433291af1f71246e00d898f12360bf417f8aa8931f006c48d82ff05fa2a94480898f1b5a0bfc5188355137647dc2538980931f006c48d82fd05fe2a9417e82ff155a0d5c4dd92971301246e0eb8f7491cb36b413e4855957602cc91a46638f8a040a27fc07f09fb09949d544c9892e213a00dc01b0cc23e548bc891d1b5e2a4400981e1099243a44bf83d30e16149433184fd04f21b0413086030b1a0ff472044c9a8b609f200dd3030aa613fc48d85f1131e509c87e8d77002e006402d826904c225fc3858861147218fc1a7899911ca390400d84c910a928e627f891b0be2263ca1390fd04d225fc385826103a215543a2865f0d8228e46d68d430b1a390251cc2fd12fe0b9c5928a5a931f13fc48d85f12606))))) (q (q (q (ReplayFast.packedGroup 6 0x9a456745d984f205ec2ec826727ce37744288acf105605422ecc99f0551175e7528d9b0416399a08cc11903b704a413e41198bb2076c07186a30252177c290827906fa004c31183130bae163445d88af04d24aec1d381188c4717640ed80e30252177c290827900260c4c2c688af04d24aec5fd45d78c46175a2efc36713121dca2ecc12900260ee413c80e30a420c4c873858d115e099413489568b2f10ec82345918ad2252a2b5c4c1098a131c5e04225802a1b042eb408186560894429401f8466229c040801e875f06b42a186828253304409443739b563c3c1058eb2860b0f346d742af90c62f4c71e82091b9104a609485990bfe30a2094c12904e60d9c2cb85910b32004c38586c1055e0c1432f42af879604a400985910b2e1c2c360827306ce1664182888e8253166409481db8bfe038a094c24f0b3204a412981db07fe09ec1b693470b9e174c8b982af069e09a4714897f06e605ec49993ca86e74d1c13d85cf06da0d3c13483a715210abe12781290b324d1c8b985d30ebe16442cb825303b60ffc13d8f95055e05ec4998936855f040c870906111a209c41fd83f283b709ec1b6864f0c964d1c8b9856104d20ffc0ed817b126624520edc3a71b5d04a600985910252198440085970d821664127886907fe19842a987450026040c1d3856b0bbe0a7415783af01ba0dcc24f85d9120e19c44c081da8bbf01243c285df020904a61e5827b049e0ffc43488810b32040c1d393df053a0abc1d780dd257e21dc094892090ef306c49042af97ea21dc15782ab1f5d15ae2b592c10a3a2202182c5690a421d7c182429581060a52439c5ad132d215e1b389248f4f0754439411f83a6047a3acc701245d189e0e8888284a3052c48441518f4e215c3ac40e382a2040c071886482a3308c1898c2904fa0dec1ff801316de15bc8ec8151014a027c313825096df308c1898c2904fa0dec1be827904ea0ffc0098c2b080605ec83090e1039e48cc5b7896f072930ae1bd837d04ce0b4c1688269035604f45b7896f03452dbe2c98b6f0d6245a43364b33967a2ccc2518ab69847038c6118c2987f6038c00e89409847006c1d38868976f13f40d4415182f6490c41281508ad715ac960488d8e1222324c3c6fd130d2a2672a8ea708823a6a38dc71b1b810b5e1aa83591659038e1ff846d176e0c4c544836701c60ee41f682d723ba09e41be837b04d2099c2454bb788062a2407183ff08da2edc0818868976f0d9c0bd9061248607146d68971104a05440e793ff12de09e436a8271020a0a4c006911b03ed2dbe1b38053109e1c242e14a8981c609f24cac71f02f121d643a88c692170a44544828e81c70fec07142d7932a11b2071c0e30206007414e82d704e6093c07189710baa1b449608b6f1aaa242a16bc0e3002609ec2cc870d049e00742cb829d020617545b7826905ad175606e85d4825319c40948e95176d306e15581290ce1175630288a10519038e00e8868804b04a407180250ba908b62b79395045906a60d481ac947f06f451f495185220a3c072918290ef3e1c159908c90d321dc15ac86912a20ad47594951855e0ab4760487790ee25447be82bb1d6123f636988fc924f249c1e94c15844231525fad019207d21a615882ab05663c4a432c86517ea21a2567cacf27cd30461fd801c90873cb486784412181127e421849e981b4b8c27a93508bbf03742ef4c019e0e0af483c4bf986d20a325f7cbef02f5255e4ab8312905720ac147405d80ba02fa21ece3b087a38ba50ac98f15c5265696889951151127e5078a19093e285231bc6fd0c6d2fbe08280db02f12fb6019803d1b452f6e04e80a300512ebe16582a896db2db419f8ad2928b21041688944904320842364ba9859a0b3c44583a503552e0e5c182b9170b390c0fe8ff097070ae45bcc20b03fe378a567cb79182a0a8c5798f41040a3daa280c50120f92b0e0ff8da492672b0c5678932970307c487e91d49297252c0d640538daa014a109c0e10c6104b63698212803b00745c086530c8619343288521025a16643af9483268e3f342e9857507a63bb408c830c8aeb0d9c139857482334e64170811922f52e0600e85990bfd2de69f38c1518312be6139830c828f051c1464a179ed63d041028dbc933b0dac13382d102da059c0d54973856e0ae478e4825801e20924abc46d129b47741d792d0929712bc2d749439bb207fc712401d87fe007249ac50b2225231e7bf901b054e41e2450c5db2581222e0d583271321216e33d948a8d3b054c75241298252300434e402584160092428cf431bb91eb62d3918c8a0341ec81090770a023e222ead0cb0ba91d5e2ec90028d3b3e3c7cc45d5a13e10e4857412b911641da071ce3f0252082c07141299f5e3e7c7c940e3a1aa42a421e90c4804b38cc70f84391c4d0076127825301c600742ea81290f5a0ebc012817b21c203ac06e885102560dcc171830d120e44543ab4373a22e3112095c27f05c62e645ec8bdd02560dcc3c187350eca36045ed93d7179a2a2c087869c90a3094c0bd847b01ba093c4508316804b093c3d681290baa0074071812d0b32009418682cb27dd1eb600e893e8ce3501c5cf833516f917662ec8443181917664b990a6825300742ea85d901c6093c171830d062e0dac42d83af059622e408180dd114204a424c84a50ce2) (q (ReplayFast.packedGroup 6 0x1d7c8eb491784ca14ca11cc4e3143900de01b82392649114e229843092134e144344753a39e0bca391c2572295162636d86d3095e242208cc6d3059e0462259cff303fa3ed222dc70b06163d1a1d8d1791f2a26120bcc1791f863db40fe81ff1bf20f3c81a41838ea208720bcc2a902f243246fc417982f240d41058f6c82f30f2c81740a384aa09e204ec3cb003502661e3802480e701cc3a987230fd645f404c83472689021e0d6838124e605f2015c0a90b32186c015822320de3dec25d820b02f60e9c704402b8152166412a861b0056088c183904d1b5a3dc40ff8fc704c209ea015c0a90c36088c2cc8917013a4fec11a868b029e00ac74580390fde416c55b8ffd097605ec672878d0f2a1e443c787110e4a1f2c3f58099012e162400384df0ab64e24111906b0d16053c2378c9f13ca5164258845b0de24a8c1d690528057166412a861b0446166448b809d046a1a2c0a781790b121fb43c98c9b00561fbc1e68d94805705e425d93fb0c3605ec0159301010e4e24051843720a900ae11a868b193e4924015881e82f3156c2ae84df0c36088c2cc8917013a4fec00982350d16053c25984bb02f6021c412932d086e246c9c4846f193e050c4f2945924be49240c181790de2116c229802b035e0e643c687950f221e3c38887250f961fac2588587226a1f5439583b11d0e4c1c6ca43b18ab2025c00380ad01924a8c1d8820b1ee5246e907930120a912ce2ae80a30976021e30d8223002605ec82c808727124cb464f8183055d028e30d82230b32245c183849702f6028c066d389080d028e345814f08de327c2598af3249102769fd861b0b320c1c11a868b029e419c824809d01523a243f784bb20ae05ec92f8c9f124a03349c48ffa813b088c3328013125e0274111892f0cca12ec92890e10c7a119204ec0a3013a49cc300817d0ba224c23f7c075198a1fbc91e49018772227230dc61b1b5a25fa30dcdad1202088c00987070c3619742fc894b0d4a19b44b981eb123525ce30d8b2521c2008a4a5c70727a51b668fc9164862b4c8c20343078b3202a4a3b93fb009202a425d90fb0a4a4f541e383c3076e4af418a82550db2494411180131f3a260c1fb8b0704c20c1a18ad2bd04aa4384928894b0446098413982e1062a236a4a5d273160d1af606386bd0cbd229636988a4844702a411149458026252a111c2230a3e4fea111c223066e4fea111c59928ee09541118dad04e619444128885283619e41194223a6060954009827b04460994360855307ed230e4b988c2916b251445a4b0782f609544128232908f211c13c445f88be06aa3e4c7c9073508ae118822b09e615cc1b683f695e71f2c015934c9573194c95d4ab7a61a1fbc9a24a7d9bee37c434a8df88a47148c0128a7c912b0dec44a4ab19fb23d141538fbc94fb148428e8a5f8cc2038a342c1a102821a1250ecba9112917d627684e90be9231e0bd88c712f926fe88e92f52549267e09a91ea93331ea440e49978a9e503a486c7d5031a47d2174c10d05d224324beca1d12fa2ada4c4c70123e2256a4becab9137e06f497587d50e5601b48588ab092f706f4a50812692ef0c2c07a49578ba6141a4a5c71d1109087e2af821e926f0bf4965492d846a006a492d05d20c5246e3e2827a92270f14012490985a607ca38dcd930e36090c4894907908221c2468d39108d9232e90e876104b5231637e88c4845f15dc11748c7918e394c4bd48c79e1a3a3c0aa9080918b1c0459f40d38e0e4dd40698884918730047bf48b189d213b445845398a724532457c2cb112906ee38181ba91370b3444d48aba3ba047444dc8610355124e27b93ff0925117e22f889a8d13138c34481ac8d0b1a1413846138cc23e74301413b8276184c10582051ab23062453d1dd25de0ed242ed1b50c750e9617b82e716ad020e04183a50aee2172451c6b30aee19f4453489f80ea50da44ed46922351466465851880c7074403180289107412c1998efe90ef09246e0404d89d2013224ac687092921d6009866d12f9125697a83eb0929218e13488aa90c3020c19188a31321214e47e846890a3213c6e046d98db249ea427caf3053e0ae46fc44f189e23dfa116c22d26e51dce4b293bf14bd1dbe36d86d113310a561248e6881c306ac070829488574b5459941a38856068a32fc42b0cbe06e450047458362246a338d12f059e515a32fc42b034629d2323c6f709ad19164ff8a010936281a311c8c5276d0bc627981eb25de08c4178461d9b72140c11f93e68bbf31d430e45d994fa231a1b3c49b113e2e5a0d1c1c1113904665fc8860804b046400980250c8a19540d1871d0caa194418e41a38a3a04a413a88c2804b00940d18119025209f432986430c9a148400983670ad224b413c424b8ad2301a0d1c1290232009413e86430c9a14841b388c2804b04640d18707004a25dc18e40258232068c094846b079a09f438392ff05c60c2c1ff884f12fa014c33d948b0d5a00940458acf04960fb42ec81d710ea075c19e8af300da27ca2ecc9d5164e2ca4583806d0edd068e094827d0232068c4bb812907fe0fb420193ff12de4bfc185870b07e6196c30c916f085a1d5c04585d912d20e9c5ff45d9a2f6003400c8105185d068e09483ff07da100c08c83cd04fa195c323830b06f609e44b792ff0bb2040c30281790346) (ReplayFast.packedGroup 6 0x4c0c3c04087a606021a45ad30311690ec698183b081a74c0c069489ba606226a11cd303047122ae98188aa8b234c0c2c84861a6062182479d30311e5218e981886284974c0c125492ba60624aa481d3031205038698180e0875f4c0c1d74983a6062eda0d4d3030351007e981801e926b4c0c49a47ada6061eb2245d3030915247e9818bfe84274c0c1094907a6062f2a0b7d30302dd23a698189a090234c0c40848d7a6062642456d30311d11dbe981876e91334c0c4c14571a60615c2310d3030c41224e98188ac90834c0c44c47afa606224a39cd3031081189e9818626834b4c0c0d2400ba606002a372d3030dc91b5e98186d687034c0c1c046ada6061ab2319d3030c65170e98185c280f74c0c03d45a7a606169a2b0d3030ac1142e981850a884f4c0c21343f7a6060fda1a7d303069d0a669818298839f4c0c0e741ada60606b20d5d3030355117e1698261010510d613493f085df4c0c22f415182a2330c177843517ad057e25481b72556454c0af4689888a2bca338c2b11e35195619f81f08bcf4c0c3c0823283f34c0c14793bd0cfa00640d685ab03f10a8e15082a307e108b6132822c8a6706c489444f389e6241c9818655084e2f2c33e930301ba046423d8bcb0ce21a22279d30301ba04642fe84f30e721ebc2f3809328c6315419285330359219e7368da103fa39da3d7c5fd09e61ce41be8093182a09ea39cd3031136518c8ec45fd86f60c5a2f3d303044209945e544f381261812271c10306aa133607881f086e71ce446b42858bea1eba0f8c1f1123e3c3a0f8c54506e602641e38f068133138c6d58ab700b202647888eb303e2091c11d8e4f01963b6a0f8c91f1e1e3acc2718dab156e00fc02c80991e22144c14284f307321e343ca878f04121e5c39287eb1dee07c41308831019608cc97e8e4f0596515c8b884cd27123c2a266c55d0dce331443380750b660f841c6923c83e3247c7878eb3160e3c2414282091dee02647888513007e0e643c687b509ea13a429484e31b562adc1c18edb0abe207c34584cd0bce0fc42fe862f1db6138c6d58ab700b202647888e4f04aa087412b81f0850b247c7878b071e1214a42718dab156e485412b82611db60264788855f007e247c78784e31b562adc02c851307060e643c682090f6a133477b821b26a20a147744b258a264ccc3f84b0789c60ef46d54ab79d8e3acc48f81ff1e1d247e27183cf1b55138e759806506e64c0c0328ab7160e09e413e837b06fa247c29b805b04d2451c15484e3115d2c1e1e58ab715f3019400d4af388860fc255bc065040e247c77b8537228e0aa41658af903e502665798dab1d662adc787820901323bda579ceb3156e082c7874ab7879e0fec55b8eb3003a3bdc1038daa956f0f3c1fd802501390a5e1558297055a3aba544c013049a029c0404a3d838a0c324cfc60f0c6d211e35286a9095d15962b28ec4846f211c12282371dc5211e75f823f1d5907c642381f08d3b03d41bd86e48673144c19c41578d3a055c0aa8e908d3b1a748444449889241fa48bc843088e10ec861419d870a067243bcd8f10ee373237dc5a504b9158e37d85628ad3141c33685690d65225e16593bc897312e4074447b88f6225a483c573122d1b9e289912c894312844cf46e18dce241a2edc6e10bb520e69818838932b129454441198dc6046202dc05b1479186e171861a8cbf068c32f4745836e1d123acc1c10eb1204628f88108b1f2cbc87e436b86d6163a1b4c513172905161b481449117004c4ca421785fa085a2edc5db11152a869818bd089cf12dc2734a89837a48c2486c90d258d28765448a1d07e210ec74e4a1d8872111c72849859bbe2614760843b1f41261621c84471d6d211e1858276905f194c154472f81921cbc2dd482b89ea20ba35ec24d23b118c60e092230d790fc676083f10c623cea1f8cec1041608240ff8db71e0a3b541f88baf25f90fc64c28f1d143a20ac79e8513108e39641cc878d0f6a0fc2423cec1108e18c61e786311b6d211e79d88471b6e3b040ff862f1da928764c28f1d007e3b02318c1fd040e3b543188f04905720ac6db88471e7628744898f04943b20ac6db82071d8126161e28985078e36da4c2cf3b108f082c76046318a6e18c45d781f28c6332141348631108e17d415448478a6e07442ab8681084d18c61348c850c62211a43dc12904a9211e4368ec08c630b2c9b18d03003221ec318482b9d820f3c79d82091e0a3b041e78f3b12d23c4c415800d053e07fc0bc8c0d1da920ae76083cf1e7601bc02c81ff1da90fc61308257043a3b920a3c4bd07e2447441591ff028d1c4e0278713260d20fe10682071f611b7e81f903b206e404c5f990388dab157c34c881e8bf71b4c36d86e3010d0b668cb8275808601bc16c8275107217ea16cc2d9025209540b5816506db4c0c36f42d9808609341e3883f21c2432441886d5108e0db487d82d8908f0934921827304650db613d824d049e0f1c41f83cf079a43241de801300860db413284072712492462286db0da245e41d782e50cc91b56126824f0af2101a2fdc043106225a4864883f0daa09f492185fb04611b5613e89710daa211a2fdc4fb09d636b43e285fa907f4c0c55046f9907e1be459e4973896e05ea088c0390221252e2ef84309263283c8dd89fa925f05042ea832a9237))) (q (q (ReplayFast.packedGroup 6 0x2dd434b84c1096a131c1a38bc883ab47fc0c985e10d8e062c0c286bf098a13045e68b7f05821eb425b81d4858347fc26084c516fe064c2f086c70316061435f935f0ffa2f940eac2c115ed06ee2638bc2832333a464882071815005626384c107d62f1417c856b076607545ad84c317860f8c4af80eb03262a04248801502062f240c88409171906460c8834d03750be626084c703aa2d6c2618bc307d60f8c1f2895f0ad603ac0aa83930326122417c85d11502124430c88012642010c1e944918982131c5e381930bc2061435f923e8913064c2f084c7030a1afc260846b150248fc5e341d58ad607543c88c7483ab15ac0ea91dd091209a429c4489898e13042618bc3032615ac0ea84630912446c5dd86cb030a064435f88410f45118e96883b922290be60c985e10986061435f84c108c21eec23186db033e12445f4923f15350b061a392dc83ab0fac0c990e519021b342e9918d26021e444a583bb023a46ac13f81d501d6178426386bf098251441f18a090f66516c00a8b8d17920d34a0287830eca2a0417c82c08f67130426386cb030a064435f87a3978e4e8c54047918d96131c0c281910d7e13042358bc715024e8ca2846cda5ea1a5e26384c309822f0a242d3870702439a0aac487090a055434b84c7098613044b98bc28d2f31ac26384c115c6054c67f4155890a0fe40bd81548a2f444498a4155890e0fe428b85c102aa054c68545c1898e130457145178a2e0fa4639943f0f3e1c5452783b718dd145e1e383c3183912162438517076e0ef4607848515e5145e28b8d1b078a0f1c6a08c130a37082c64c45178a2e146a2d3ca4f0b81145e28b85a70b830f3c60745a78a2e064c64a820703fa33b463f8cbc8a37145c28d8d2b192a07fc8648cbc8a37169c28bc3e9078a0f1c258879b0f4250fc6a98c1704163272258d319149e3092243c487187e0fec62b83e9076e0f146238c4318a62af4a2044298d1617fa06bc5cb01ae10a2243cc4d090e0f345fb4487989a0f2c6298c9b0f1a1c4452783b918850e6e3668cca8327121c1cd851703260fe46284193890e145c2588c310326315c1cd851b088e1f1c1f48c468963145c24384b11892064c62b839b0a360fe42e08c5089630e6c24381930a2e315c28d84c3098230d434b8bf707f20fa46288c470d2651043d190f90f96053c2584697890e145c1cd83c50416314a28bc3fd0737146c1cd8b2e895b510468e439b87362ccc28d8443194e0ae4685439b96662d345a480330f92064c1f7839b1afa2d146a7439b8a36145c1cd87910f96064c26184c10f6612b434b8d12969b2ccc24381930a3630fc6978d270f8e0fbc68e4b499692303c1e68d2296932ccc28d8b49088651341e68c2096932d345998193169e35f4653803f168a2d225a7cb4f19460f345fe4b4f8326146c01f87b3184e0f346b94b4d8a362ccc2438c5108861f2401f8c3496930fbc6a747b38a2e1eca3e4c51b0a2e121c0c98c5718a21ece3e487b2968b51043ce839c9667121c0c9840107d6315c623855d28821e5c3f48487186a121c0c98c570a3643dc61d4abda8961e7a3d6c4c3098a13045f284b517c5121e2438abd07861eb255ec48703262af469783c5078e360c613820b19592af6243851b098e131455e8af3165e0f141e38d41184a013c1d5879b0f424d4c1f48d52965f511c64a4af3876e0eec6954abd890e348c1e38c1d11af082c6514487957a121c28d8517289200e40c98af31aae351446b844307d635f2579c517289200e44f1878d0f221c443e593191a6a0faca218d3c957b121c01c8193157a0f2c1e68d411b0630944f19133149d2af628d851728922af4a2844878a36145ca2483b9090e146c55ed44d07d6352a243c51b0a2e512401c819319161e446b98d4b0f961ecc1f58d6a8327146c1fd819315790bbe24382ee8327145c2bd84c709820fb41ff81932892353c2218bba957b348c3d6c3cb079a169e6958c0f090b082c64a445d8b4e1eb48cd845d090a06b246bcc8b0d9b44cc98c41938d9a131c0c281930d7e1304504910d1789146e65888d71b16100c1fd83ed18b234c46ad851b2891235e46b8cb093c7144c1cc48d791ae278c6988abd1a8e495c5274abd91ae082c1dd8d86949f131c262943893c7278c1e28d8693c7082c46bcc2d11ae0f1c69848d791ae316428a89e31afe0faca248d5a93c7235c62c8d170986130434c815909621f2c3c8856691af235c1fe8d3091af235c1f78d5a91af131c261855d07b61e5c3c685668c77147c32785568adb132c46b449d8ada09a421340878a421bb4353808686f30de49ce8aba85132d3c1448b450c762af45a48b5113c6125c254849d16aa2d3433d93c704f1278e4f180b3169e293c036878a8c772d3c1448b45165e09e40e2863b0e16493c2738af2965f278c52781b9169e2cbc8f287d50e5601b48588b48965f1c045a84289969e2d2438289e30512293a583c3fd07a52bce5aa849b169918ee5a88b53149e0c245a789e325d61f543f387d3100a2d4c2a785630d9218ea48bca8b01e22bba067c0cf17bd15a62c091e68a8749442a18568863f44dc18f813315d9210e48b884307e210e47914ab7956e07ec1048e74956f39a41018e5a9343392472381ff1cad264637a87cc8ad34c0c2b4469da6061a722fdd3030bf5205e98188168f03) (ReplayFast.packedGroup 6 0xba1cdd121020607c21cac28d11420a42116c22d219a111c7944003800621a21a9c37d0e190c1615b82b907e10b9637c8845164d08ee0e0872e82ab082c7be409d813a05541fc8ef882ab02740aa83ff1e05055604e8155080239320aac1551b520f3c0aa8da91d623bdc12480390a2602742b3878f0aca21a40398ed904c20b9490a4155813a05541f58efa82ab3bdc124851300ea15742ac835905e9027604e8f0302520d4c6d481551d6102761a98da91d6208ec1058305013a3c02182ceb10af6004c10581fd10d23c04762851f235e3bdc12a88ad06090d4e1e68efc868f511410e423b9dfe0ff477c84031e060d1c758803f06a60f3c2b283ef1df609e419782571db208ec592435387fa3be477f84031e063ac41a38da902ab05541058f00868f08d41268eb11dee3b6401f86d484a7094c00d430583fa0ae414f8ec507e23b9c29b895682ab36a477b82b903fa0fc4762851f02aa006a17cc6a703590b260e2928c839f078c3ff86c9059100ce01c8033007e363a031c045039e018a178c10f2349093e25d81d380521ad20c8c2e30c3623920a9c90108d904b692881910259047e35286a90359021e08f81530b26074c127827904c2099413e83cb07720ffc446876f010d054e127856f100e047c13c82610609047e127827d0ade148c2cd870900360dfc0cb88310462462c13e867d063a100c8a48199064619f42b781d30d5614842e983ed034a047c249815305be142c07490e510a609e4112846d118e3a4c48841018202038a172c8470ebd0b8659c8acb16350b063dd85d122e90abe0a882ae84eb367c6c782451b2d092e01893e0845b10e421d83f0845703a43e041ed8dfa01b418492c7031a4aca0eac0f1069607c20ddd1250791064e1a58b1682bb12bc8a541558c9e46ba05bc155016e05740aa80b700520c5a05bc5d3052604f464081c5016d05560aa81bb21ca49640c984eb0052174c2fe82cd09961af425d8394837719f492c819309d600a40aa83170626459c37782cd0d7a05ba0c9c029257505ee35186a7032206b4290859904f200842e885d3193e1a8c3538191035a14842cc822d257a1aac201817b20c24384014868b029e09a491988251872064c0e283132291064e18882e507f6234436f8925161906461fd86ab0806004c2e686a302a605ec45d80290a42163447e846d0a6a009413a83d2805300a400986a30e0e064441981ac832300a42fb85f90042062e2cc8278830b002c29e402184ae00842d540298e0e00a425d924a82bb00ac13e40298052055601588e48053194c32886430e0e004c2fb85f902aa05740c285ab035a0fdc47386a503da09f40e2809f014a01bc38f802902ee073c13388bc830b055413c415d82aa09e43298643002617dc2fc87070b5606b41fb86a502f64184640932d104a08ac1788271147a43245f780491029055632180130bee17e438380a902ba16ac13981ad07ee0c3435281eb02a905760548159104a095444c823282b302a4a3b415582f6438464082e082031a8c35389348003000487f40d780021cea00ac00125f5001e00086ce800b00043a6400384720aa2000c0010776000a000c00100060f2c69c4003800200146a0851b0005001600183b911ae35ba001c001000630741dc8c1280070ef400083cd1a71000600080050962001c06b801507de000a002c101002a010406b80051abe492463c4101800e000406b80151ade0e6c222815c800f00040c88d2b02b24c62000c191000205543cf87150315000600a83ef01ae0004001cd4b0f361e8426384c30006136c1ed4001802a0fbc26384c3098a293c1d583a9000e000426c83990f1a1e5c1ee83cf182d035e0c880d70202303c52781598f361e840aac01508060fbc2568d2e8203035c0c8801508060fbc6978d1d28821e7c38a931907a234aa06bc1590f361c443d0878d0ace055465694410ace32741f78014800b00541fe80050202035c6354101820250f43d88715000a062a080c00501ae040421d8d270802005206bc0051a46061406b87b10e2a293c1e68c0e830b03ac66d80dd030906461fe801483174c642d38d2a830b00542888101802a0ff46354005802a001421b810102bb10046b54101800a10dc08080d70f621c540ac41018202293c388878d1936005420081931af2338c28f864f257504061e6801508023082002c0050f1a1c440804005898613140ae84250846001426e415d8f621c54080ca4f263204040acc3cd079612c20aac4030029040660e83cf1add005626184c10376005425a81010d8e131c0c581850d7e13042e08bbb0f9a2f220a9c5210d4e163436b8506802b121c0aa8101002a0e4c26384c115c65144633815302b231f2080c4c30982131c5e18973002b05740c98101002a05541c984c709822f240c89483080d064626084c717761a5c363818b030a1afc25b87cd15c505760c981010ba2463434b801501d605541c984c7098219ec27b84b5033e43ac2038c810a421a9c2c681a5002623f428382e1049650cc2448b5a820303ac00a869703aa47fc0aa8393032613040ae935f091a123c3fe84070db61b4436e8197033e036c48184650ca604048a4804306a606420aec697002a47fc25b85c10d2e12d424b80eb0326178436384c70316061435f84c1058205743a0881b0d3e2f22160c4c70982)) (q (ReplayFast.packedGroup 6 0x27c8c042e98fa21f8c2da401789520ffa006c00d002e07a435042e18b461c04951428b89f60a2c11942df890e18e2161c57710bd07d642c8a9f0bb907661e790d903b23fcc0ff8fb483b33ed486483f1056e424a093cbeb0412081c6ce411b81ba4afa077cb291672046c37e8a43037a03bc9d28b30823703bc5988a431672043c59f81f50e160b0c4be81d91682049c58882df092e12d45948b35026a1ae48d987d30f9e1ef43e1811a85bf19f44be8a4301de2cc435885f71652026c08187f9085a2ee459a4127967e0b0c4be80ef1662290c59c81bd021e03c416f873505fa049a16fcb3f058625f459c873f05e62ca20eccb3f058625f459c8a4305fa0762161ca4316720b7c5a082fd05850b7e16f81f50e1603bc5988191097600a46d687dd26b20c2c59a8b1108422c2216fc1f50e1603bc5988a43167206f43e2808f05c62c2416f8b41097600a49ac805316221ab49d494310eda03ac1b942df85c62ce4161c0ef1662290c08780d5165107d65218b3912462c6a077ca4313ba03bc59f81ed167103be07783cf01de2774036846b0036194448983bb128a177c5a0884f10a229f41538e1c81df2ca407787070e162d0458d834d05c103be59c846b0c3206f407784670cb60b8c0148b0f16822c6c24991e10c8d03be59c8b2912fa03bc5a089950fa61cd43dc93d105d212ac59f8b09082611ac88a40ef92fa2ce4594884b163603bc312861916d20b7a077c2fd12fa2ce4594884b1636040c07880ef03ea0c2c584810d0a66478c399839b0d761da416382a3053e194c75c41f592fa2ce4594884b16361c24253810301e206c459f88c5125217bc3fb897b05861d4c92a87d302b6042c58887b9011219f422781ad0826082c102846903ea23e216fcb3901e206c4312861916122cfc462810d247e0b7c4bd85e109922c42249c2e9011e2c22205cb8518311026466828882ef07140a18409013e05da178c37d01e906161f5945482d7102c0c6878a82cb0634205411b89421b0c1784115854a37c206cc5ff02f1027e08d816b02ca0db424980d907fa027c009804521f60f4c00583132492045477688a681b3046c0b5816506da124c583811b02ca05ac022800b21f6144492480d91f2e0ed4776818525de0c34385865b00521d7a249c4930236194402290fb127d124e08d851101ba0cdc49f449189e6175208dc491023611b2248c0a9008a0f34329865921f601140b58279102e099c567411b80260114248809f023512460548165008a12440b581ab01be11e413c4491877250ec234448d84ce355221ec43d1c4112269648487a36a134a00ec01d04a9117676482b71f9d0eb638489e48387070c0e08a0486930d2c1a4897c84df1b8413741d183a23c921afc3ad24e504ce19f813283970d641af41a58d4e06920cec1cb033902de0bd80b6849700fc12544598a4a18f2213c1a1084d111e081934302f6194c236943b0e2e0c4c08e870913ca4c0446843bf914a4dd435a845d08da11a41df86af0a4e300a21dc99b123d08fe1c2871280e708fc039443982961252137c26f11d1084e46082128103004c0404427832e2182212c09d084a08241018eaa884b3af40fd8ed08847108c7998f1b086e3c9a211d32f088a40321ffc8292556062440987d0830f0714384876a82b71f4c3e8873522a2049c0c3815a87ef12948dd427586b606dc25485810ad21b148b0424384ea21dc12382431c350fb62928ab887cb095c90a409985620aac04c43e38806100435943dd87462aec54243db8ae615dc21343d1844209521d9cf2d219e0af47d14033806632d46e1802d1cc50eb608180291f990eae27484f50c2e184a007c00f002e209439e431d88d60c5a17cc4f509da452c46742df81e204343078281254e14ca099c13325210ace69b8d3e852b0f1c0128914844b07c49e582b105363d8a0e8c2450529062e2fa91ae8203062c38480130a3a04a413c858d07fe04042a9871d044a21d20c5c59303160dfc0cc80130b3209e42c682df0e120744351822505661b8c01085d1121e234401842b38e1209e42c681d10d46004c112862108da182a0e8c013111e038a0c5c1d1031609a438485370a7e0acc1fd80250cba038a0e8c1d10b2619b4384818b04d20c740d2c56103490ace35182f88403080410382e312420eac1598e1c875714dc31d8e1485eb080456b8dfa84db09cc119887a84a71ebc236413782062f9c04e40efa656040c04e40c38da61b6c37192c10b8500c6061903d1eea00c470180ef233e1162077cf750062380c02182b70139030e01883cf1c0500c606180ef20ce2be411a824d1ff6157c09b9049207a3dd401880c3103e0a7c15b8699202a02749cd9062826f0ecc1e2906481df030c032825281872be409483b320ca0f148338f7500ca412454881fd00263a2401689e30f1e1fac3ca87250f1a1c443da83b320ca14dc7ba8515075607243328cf30aae0eec828804f018603bc1d684df0a5e14b417a85850dea0004346903c81df14dca01821d1ff609b4408894081871e5c1c1802d0aba01d404a86e7198a4d4c98a83e10e1e030c2d187a506b203bc09b84a3250e1fea1d9c54500ca236a1d5c06512590cce44183330b2d0b561e7801a80bf017c9098269075214dc0fb82d50b160a721d4c53703a2204419b403b807e2fb2017c03d0076) (ReplayFast.packedGroup 6 0x104213832f1229109e3b984270d3904ae84790890726424409586931f1200fc0dd9005065e4f9c250c3cd210506ee0dd839c893f2424112429784d21642112c225052e027415b82a11ec112560128086892310042de448588920a8c6b2928a889311240f8446183f6378a1afc52502060d7c41283890465116e01c84be886724cc0f843a9859a264a1cdcb0f06e50dd6468846486e7040c04e8365849e245a1b1d27d19350cf60f182588583186416042ef85de10ca19bc0b70bfd04060128101155d09de2379300809f157429483850a121d2c02783850f2e1c3c1ba942b286d08be03f824d09fe09dc117837d03590cce165837b06fa19fa181c81d0f56474a02fc05f05b5055683881551c150b763b785210909049e093891c846f088445f422987960ccc11b8229032a43f41e78a90846f0ccc1398236845308a411182dd078a0c0c988845b08d610c2114c333044615542a9870b2292065c16e83c500261a0419883032692089c114430387960c0a199c3c504460b7432c830b05524474181c8b901350b7633181030616124432c8223127d0b5e7a68b64858b027c86f41a984ca06a211dc23b058a0fc415c8da2858b0adc15d8dce847707c41c882bd1b81088e1118336846f0f2c16a4223879e08dc11d90fd04450a06553806d1431093e07c93a6847708dc31f84552706154c9cb85d3100209ec31f84550c9220f431f864908aa0f2c90a858f003645240cb9278846f0f3c11182690751088e1e585f1021b115408640cd880e15e42f392f50199074e11b81f0839f0ccc04e402f805e3ad2091c0b30c6104361e5803080bf017c16e40d7941e2eec059809b141e2e64067941f1515026e111836f14de074c067809b01ae0434575810f25d61f4c39a806d126d04360e9836f14de12ac11180d7019e043497587d50e561c049178cef051209cc995410d819e0dbc53792eb0fa61f5439a872b01ff49ac0c6806d0249035e081836f01ae29ba04dc1d30206088c1b78a6f0136035e57780f1049e03c4171830b16c2043409181f10e660d548ab8769164e073c1b2409b8c32088c1b78a6f03a612ac3858013019e026c036846b01ae0a2456f85a3016642c41b9878b0e4e151424b87a908ce196c55d840f004a0e8c1ea846101fe21bc1e9840704e6440207fc6ff0d65035e38580d701621694036823b0a8a119a06bc30b21da2b0204dc09b0512088c067870106de29bc0e984ab01fd026e06b8223019e1c040e9836f14de004c139806d05020b8c0128cfb0136024427086ff24590a061b78a6f0446074c08180d704e601b40678013049e026c04884e1092e1bfc0809166849f260404e40d783a6040c111836f14de12ac067824f06ca1c0406b922f2555035e081836f14de0d8c036898128e6035c04e424f849e33041b182d703e1093e2568b2c8447074c1118a13020621ac18181f08447088c33e81d3138e1c2c081886b03e20d544ea8273051226042508025061622144f588d90ca6078c766422383a6271c4f9810310d619520e9c70b019e074c5078701049e09cc3e2808f0512260401289eb0b4a0a041118029269e221423589f30cce45dc505428183a6283c067836f14de071412782730512023c4f581e30b4a26040de87011426139c054849f141a0a044f991a9125e08448fd825885030a04162862c849f074c06789d503ae1f14012824f14260d5c2c0839a83a70dbc53780cf037212c424a806d0f8a023c17180250982130c24b82f302ee074c5968b6716fa2f5c19e929d177e23fc3bb44c380da1c0426144c1819e0dbc53784b1092a1f14171806d0e021304261c78b031a489a260c68b0f8a125c0bb82e50b020d5c0eb839a892b004c1398129051202c43e282e3011e1c040dc806d228248bc694878b16ba125c24a817716ce4bb45af44b186de29bc06784b104e6023c144914116c112c625880291b5a0094a3c44b1964e033c0eb8bdd0b020d5c3e2839b804a3e2a1b2c27305110d8e0788af486070d644e340d786162b042568b66819f13040678a1106062bc40d98a8d1302130c036830b16c604346c487370e5612c2067c0d709820c0c5088bdf05fe2a3406788b7098601b433d802522ce125c4c38bd881af0d8c5ef82ff09821324384830315e22f5409a8a1103662a3445b84c300da009418984c507360cfc5bd867d283609cc939822b05120d9405880d7021e2f3ca1d92d11a7606b21b1c30315e22f5409a84c1142206cc54688b71302130c036830b16c604341b180d701620a24139839b06aa03ba264c30315e22f841ac839b15191316077830315e20d5408188b703e1033e18180cf0bfe040c45b83f086072a345ec8303177a28440dc806d21621cac3ea8d5d17be1ca439a8937057e0434262830b16c513062608b9a86070c0c5cd44c78fea00941bf44c58e0a1bdc5cd8dad17c1130e08188b7013913065468303860628440df806d17b244e43c3872d096328448588bbc87f7027c3cc43538cae0d4a0e3c37b038d00961fd8024895f0dec0d5417b813e040a029c17b00a512b61ac84cc89571d1451f88d4844700a41119354894726141238a1c8943040c435809c892b1bfc01494108927082c0ff8dd2890f0d5c5804469867e2c4a210ca25134607044c44245a7ce09146dc43ff86f608e21b9c0b30b4608ea179c1c50592)))) (q (q (q (ReplayFast.packedGroup 6 0x14c9da4385810e51e216ec087237d0a5e043916684bb021c89f41d983b23912088c087022107e612684fe8363021c1d6410182020efa0adc1b102b5004e27d8012834b1d648e940fd81de2b3404889f481c710544fe4087834a04a4080825d12de0b54012808701c60f2c1e6888101fa242c3ba81f884bb1dbc29082d5270e0e049dc4081810224ca0d2c385071604a43b7852105aa0b7412e86a7052e06921c2c2d5079a0e121c5c02505390e16012831b05ab04a41c2802505a90e161c1802514bd0e0e09481010dd907e613e81f903d707ac13d436ba28a4baa1b2c6410c96040c1c1838506ca0dac7e6875f097a10cc2d7912e870b0e0c32983b9079611ac1c285f907150e1608183eb097a0d94a2a84328707192c32983b907960e1413d838b0c0615841348382871717dc120897f073604da1c2c1030ca60f0c1e5846b09da17e41b281f108661bac3fc842d039d0d961b28be710d622dc56582ad09f10e0e32985e1079a01d21b5c6410bf217dc08f8369804209ea147c7070d650a361dd83b9077a468445e41cfa312073c104842282eb0a340ba828e84ef0bfc2a785630d9218d2125d3b504ed00ee4318892805f00ec125802e85f32f9c5b681f085af0a7c7754295805249ca009c01305f10a160098bda84ef004c2a141498026052212ec0130bf5090e00983ae8483004c1b5423380262632117c01311e10806009868083f3004c3ae41cd80261a0a0e4c0130e3d067600986fe8307004c360417d802605f208ac0130cd9039654f857311cd02668718970812b3df4105907080eb36bc11180751c1611846e740759e9e0b5a01ec4b31c89001e0038e0d1b82073449081151c29002603a9315029e15743c6878f0f2e1fac1f08cc508de4642003cdc1007a001c12184950e35001e1c9803d1b2e073449093e7004a386c0048e17000e07246f3840704c207341c9803d1b2e009470d81c91bce00e4000850d07321e3c3f5861506d2161c70e84df0d16154431488ed03e60b2c4ba4007839a24840128e1b27ce00f46cb8001000e379c130827b066637c415382a51c3a07c42238e14801300f46cb81cd1242009470d93e70072000428680090b66001c6f3839904c21e343ca878f04f61e5c39287eb066637c41f582a7054a384403a9315012a33141c6943680130094004403d8806386c6e08183039a02641268de708020ff470b8e0d007e039470e803d03e208042228dfb03760a949f3868b050a37c201ecdc10806386c04c824d1bce100470b83fd1c1a039470e83ef1c22067421b803d1c2506766e084031c3602641268de70802385c1fe8e0d01ca387401f8183085206ea072c03f0d26110c0dd40999b820ff4706819d013207c46fd82bd054a38746f881f901ca0044978817283f3073444b93e6833b37040e6800107f608246fd41838306009470d81cd002637049f3832f033a07746f3822f03e20af41528e1d1be2193432185d3059617d40fc8602845f009470d855f07de384420083fd1c2e3834416881f08de11c43498e13260238720c1c1831b8107361e58e14830708046fd40078a1202242af857b039a08442a4800703a23834051825710460e141db8e0e800f16c4604822f0b9216cc2e280070ec6172c70982411b8207fc152818303e21e14706422f8b7e1514044857b042237c449093e7014609541658267112a09f20e8c38322764f8a0e4c55f1c1a00e41b441838a1216c49f1845b0ffe060a0cec025048608bc47a4115878e067470e844707da04540f8419d878e0af415381f1023637c2098c06d0261055e880801a826324346ae412ba4e617fc8c5823282234af405b86b481fb00946d740cd82a212f46ee404f809e1c82037c3c31f090026000800909ca082c7ab82610002326c105878f0fd614241f582791f0208d489640098072022412183690aba0fac70840018002022414a9041004a423c0e880092112033483b93e30f1a1e543c787970e4a1fac07e806f0072144c03a9437262a02548968cc50cd206cc09a899081fb033483b8001052a4104012908f27c61e3c3f587950e4a1e343cb808903a23e242508e190392002401c838301fa41ec03a933d26a64c5404a8cc50b4606cc03487a50e1e1fec3a0813081fb00241f59088801300240f884a127ce03f4802944f02560444848412b852a41042508f8927ce03f48028261054e4084199827a8223033414a9041088e0f4a07ec00903e2000414a9041004a423c0669077083e424422390828013125c14a9041004a423c00080cd20ee00e4289808902ae111465787950e621c940e88111101a002407e806d09423862066c3c32105000674883ef00020ff483b4001852a410400080cd03e2109c1c540cd813e468a000d005080200040f88f8921120e4c14a9041004a41ec09583fb019a4f9c1fa8501007b09dc4164001a112401414a9041004a423c83d8d0f007a11141ce878d0f1e1e5c3f58f9b262e11dc23a88fb0f6a01e4289855d267a331410f87f10b461a4405c87a500021fec3f9877d22ae1dc490e825d25e617140ce44b18f2a4f8a14ad08305c60f34490406f87d641ea021c043107201ba066c49700860e4c864806f122a0a5400c805701ea0b14a06837b04e6033412a40cb8e72032a117c2610b1208ba1c5c0eb049a1dcc9f3826106660e2a213c0eb049a) (ReplayFast.packedGroup 6 0x714950937717de0124139831504a901a603480ae851b4394190847a849f069c1d4412f975a04bc5da828d15b6093c26a8b70849f0a3c0978bb5140a2eb41468adb002e093a147cbb1168e28145d6828d15b64adc5ce428d828604bc5da8a0517622eb404384b7173a12948e987d30faa1ee43f38b910b460c0c57083d5163a123c0548413080e0e4c226827181d64dda097cbad140a2ec40978adb051a483a097cbad140a2ec413884b514f204bc5d88bad0e02070c50280870d6a17845ce84a701e6203c3db80890726101c146c3d505c22e42138c4f707aa2e4418184a71739093e62f8b1c84970ad408642478ea24f8a09fc13f04f902162b88084827f07140d883eb052e19e41f7813e848303bc5228a410a9e0704069422d815209f2113c3db28c508764de85811371085e059921b12b5085655580f9019d08360a884bd076505d6165817483df0a7c0bc41e798322de420540c992ee23b2057c0af019100ee01d827083b7001c105800083ab17bc1518178837f0fbc24841bb90824cfa031c26700c506be13d827d04c208520d2c22904f5067601b810d879a00c201bcdbf006e37f4003819d013a046c14f8dee806f00dc0438e08806f0e4c01b81a51c0a36fc47b80070d3204340dd8de505720cbc03a41a588020e4c01bc0311b7e00dc18d410d821a111421b809d1c020114924419d856e001a086c4011c0900de6ca80370219064e10e87550f6a1e4c3f481e70be60f22058c255045209f201bc24703c237f401c851307321e343ca87b50e4a1dec01b8de504c209ec003836f05720a7c15b8e0b1bde027406e93850632101498a835d1bfe1a641f58e04806f091c10e803705da02c437d81b3244104362bd8d9511c637f46df80390a26001c0c985870b0a44ac34584df1c16043470385510c5217fa0c9cdfd28021fb20c1c1f1232e001a09bc84f000d04ce1058fdc822b008433040d3a8da44d4364885c818f00843838d7080bf128c1168f35218e110486b40298042021c1c688a514fe0f0c0108087110a0e340148775033a216c069809b090a0e140814029810e0084452838d14fe2214440827b061a19dc1dc83c307160902010c2230052008402f83830fea516c98781151275017e06380210ca60e0408a805f08d6216c1e181ce818f1b740148021052d00a60148087018e00842fb85f90e0e1acc0ce828d04962c1c070c27d016a09ea014c02906c9031e1e682d500424ed41e380290446031c08188410e0e25dc33e86ad0042017c60f8890818f0b5401085f70bf249443094021818e1a94355849700be17dc2fc802901c20f2c1c0865306ca0f34000802102060dfc0f8883b035e21ac8c988cd049e16cc92640e1818e17dc2fc80e1004204cc1e793f11fa104ce2fb85f901c20084063813308aa09eca2d853b27cd04ce1118f9481c303843528707035a185c1a78531018e0fe41f993e681c3031c35287070a6206b4420834f0c2e0f1c1f98914818f031c0148103026604dc02f80f90bee17e401082fd013a194c185837b01c224ea0a2d26b244a085a071c0e313fd031e2fb85f9026600842ce849700be00a42f0868b018e21ac4d189a7135e26e419f80b9136e1d142688701082e1f3c3db91570f52096c19c840e818f17dc2fc81330042125c01480c7145a28bc0d28a1e818f17dc2fc81330042031c5408a4d02122a0a063c1b3067e017c07d834b0bee17e40998029020600842ce86ab092e178434580b3018e29dc5298aa3045213443e987cf0faa1ee48ab87a90e56114412d8cf7081e032419c82051e71031e05981b300be03ec1a585f70bf204cc01481030042167424b8145018e294438082bf0a0a4de40448182818f125c2fb85f9026600841a581b3067e051405986a500be4adc53380c728e6032452d87270616455c1bf9165032e49c2063c05f092e04cc2ce85f70bf24adc010834b03660cfc0a28a67016603ec2f0868b0326031c39487270e5a1ee48ab87a90ff611448b28cf7081e0ce410285b6832708a401481030bee17e4010805f011212d454d822b03063cbc793846b082a2a520c1c205041a0274329830b0a7639c20a2ca75135a292c380924c826f17dc2fc8369026503864a882911a5a4864070401f8ae6007a099c6a510820e04018802902061a941c082ad05563ae208ac0290205017e2fc80290e0e026c02f8115026e05145698b6d06aa04cc0c941378306125c02f8707022a026c420853100520e9409b8d4906e5060e04d805f03b60a3a0a2c39d02660d2208ac08700be1c1c8f6809b0bee17e401080cf051200a408a8145200e035c4988701245e11fa0a2c115013600a44e38ad3197e2bba08ac5f70bf2033c0108289013600a408a89c715a606fc381924d15dd045604d85f70bf200840678289069627ec08a80d6826714c40d68145044e060a08ac75908fd017e33e809b0052017c1ce8b6c80bf026c014900700be1dc43bf87770fae19ec06780d7240e27ec1b891d280bf026c01481d50cfa00a402f810305f1017e01485f9022a19ec33e86670db61c1c1ce805f05c619d202fc10303e207bc18f813300be4e8452c41ef94ca03c4563405f84fe0b6c02f81ef06ca0ec20eacb9915de040c0ea8a8a873b0cd41a58ac6826704cc94e8aec87371bf4244438d810e25121c5c0251ac50a5614a8fcc80a7)) (q (ReplayFast.packedGroup 6 0x33a055c05d1556033c2528aa280ef05dc4b8405d9546033c014805180a22aa2013c9b7004e26d44d88077137a19a44dc86f500ba268c09a8a3f0f9901de02e89a3137200a44db8745137626244d74027804e01744d189b700ee26944dc8275137901de4db89b9004e26f437a8077134e169402e89a325561f4c3e787d5100a455c3f380ab09aa26ac0a586870662084405c8277228609644d482051376080c14740b99372269c2d2833c815701744d19217135901de03b89bd004f19ec25a8297135a26e404380c7137626dc01389ae80ef26dc02e89a3242e09cc4d6405d81b200a44de805d00ee26c202ec0ab09ce0172055c0d900ba00a44de89b7010e269410e81d71362129425b8fac80bb036402e8029137901764da8669136e26c4055865f00ba0ba497640ab936a02ac345821d134a19a406c89b9136e1c0438582730f8a08a404789a705c626a42d281e3022626cc30c846b0cb60b041d189af120a02e43b08410815726d405585f3136102ae4db849b0cd226e4380869b10321f9c05540d9936e26ec02889b081574b844d7407780ba26b41fb89b680bb26b44dc86f506a20cec4d289ab010e26dc32f84a500ba26bc8f287cf22ae0954108822104b6269a02ec9ad06a202a44d240518bde18a402e805100ee03ac209843101b203ec0558a9725d61f4c4028162815717bc028807701d6104c314805d0862036405540fb815626ca06cc29b03220362075c0770dfa03ec07581c102a64bac8f28c9f09322a72075c0510bde26cc0759341135903ae02889b301f601dc314846d00ba03ac37e85ef05fe4b2440487bf0ece26d415a85ff096e210a07dc0770c52014402e85ef0fa6201408480fb1366107417181112789042602885ef152e0bfc20e40fb80ee18a4028846d00ba03ac16d817114e2183408485ff01f622e20b8c07700a201742f7862902e2044623680eb1b5a17fc46480fb87f2210a03bc05101f617bc51f8a2905fe2702028c0fb0bde014403b89a3145e4bac3e987cf100a1ea41488a2125a20e8c55d8a2480ef18a402e80eb00ee0144084860706ea067c0cc81728213064437e85ef0c6e20243eb81b70932133a028c0770212014408884b92579014603b8109082617bc0c08051132e075423781b680a3064453b8051093206da0c0c1b103aa07040c08a9d14d21264998926d09a5075637e89ab136a04e424c8673260a12020c0c1910dfa17bca0792eb0a96151c3e987cf0faa1ee440287c30fce18dc15a86c30d92182424c848108fa16e422593310312157443c81d10a09042603b805d01f617bc4d18a2f25d60b6c3e98be7100a0a44510810912aa446c0b8c2e302c7153c31c4109810e1fd4a0d84b5045501de02e80fb0bde06040a987d10faa1f6c3f187e70f1201dc5198a2f2936115c5f3897d04e6042450f407782e20754074895500ba03ac03b84b7059101de31485ef00ba17fc0b8818102a61f4c402829100ee075407489550d0e18943dc84130e1a44bc2ce8249089612940b18214849303ac37e8689096e4b3c1ea92a3150609241dc90ce84930e4c63a83cb0a9e25b20eac5ef0302054c3e988050c5217fc02e80eb02f2075414d87d90c72153c10a418180ba03ac07d89bd134606043ed8789293626b44ac89ab03470b2420086ee830326f4252837682e31bf42f7846300ee0bac4cf88090fae054c4de84a5099d054e0e092eb23962aaa03bc9a914ba298416d84a514ae2224151405d8bde054c16f805d0346134c3e987cf0fb61ee440287a90f12113c148841300ee05c44de949b135905c60b8949b14ae29dc96883a3157629b20b8caab05da29820b1c2db14f501de314815300ba11b42f785ff07e2040c16f81a309a61f4c3dc844f08261bf43db83930eae421c04390d302e23a8c12480fb060501762f7862902a617fc1f88103010e0be44dc89bd00ba11b44d990d30b02269427389b526da058a02ec15305f226f416f85ef0c5217fc1f881030dfa01744d489ed0506183c4cf80771356200c0c08769058e09fc189809880bb26e408181c5104a047426789590fa61f443ea89ab0f721f8c3f384cb089e115c20989a525a209cc02e42f98bde0b7c0e084d30fa6201414882fb14ba1ee4227841308c60bec0e082df0bde0be454b42a3946e042415142fb85be0bec0e084d30fa61f543f3880504ed0c0e1c9808721a638b401c83eb217612c4392931485f717bc16f81c109a61f4c3dc844f0826201414887cf0f52054c53082ed15320be617f839a85db0f7496842df8bde054c25289bd132e2aaa16dc2fb09f1054e07d85ef02a612640db8a2f132e268a0dbc1b7056b06c44da8997153906de0c88b0f135a29dc5399163241e1f3c1ea899914d9054e31485ef01f61bf426787d50fa61ee42278413100a0a443f38153032218dc96480510d9206dc4698a56836f118c2b18a9682a7104c0818a2108c611b45148f2d082a12d451540fb894e1fdc3e891510bde1f4c40282910faa1cac37e80fb21de054c0db89a914ba295c4138a37249a0a8e1398a4882a718a42f7814f020603ec1f885ff094e06dc11182a305be3ccc79782e3096a054a151c7f70faa1cac3e891510f9e455c07d84a721de1bf42a789b9150629dc41380ef04e6294c2d487ff040a0afa148c2eb133d0a3e185819c81db03b496640af8152) (ReplayFast.packedGroup 6 0x21344248a0313a6281c62f89ef06c219ac04b89f90e42135c2d189490e221e5c3e79299000a15fc2be889f0f5215243a5868f081903160a7802d08de13bc0368a7714da07042d192a31292145c44f401580fe13bc00a82bf171e01fc0628015019613bc15f81c100e24bac1b587d3031a1cd425b8b1514da09c409240cb89de0afc5684015818a01fc2778a07138609ec03889d31406212403f8067010e317c4f780a9096e197c4fc84d70b4625243e79299002a15fc2be85450a92032c1e6846b019e27ec4fe84a50c22366c0e883e91c45032e03f80cb1c6a12944fd40cb810e03d40d7860a818b01fc0658a0725561f543f3807113a6280c0da827b13f2168c4a485bb00fb27ec5018549140e15fc12b884d00fa1de43a380c502bd032e03f84ef057e2e4c03f84ef0195036662f8b6a81970afc5c784a9171205ac53640c58bca208a055c02900cd01fe0338a0114ea01b44a3819d061a28040dc8bab171a42c43ad872907461cd454992111741019e0338bad019602aa033c0ab0e02019c0de91350fa61f5440287e700fe153c1848a2680ff02ac03381bd226a1f5439587d30e6a01c4097894f12a628145ce8069174e01b49358499018a0634056816b00fe0492033c0ab00e229e4013887d10fe29bc975854f0faa51b4a0787e70b3e16842f185e90bda446403340cb940229d44c78b8c81572ec45d58a03038235ec0988a7680ff03dc076407d98be27ba02fc6d925d5002e00583b480a708d4001827c80470df41ff400380fa11b4029802900fa000c01181850979008e0118053013608d401d807d0006040c02f84310fc9017e043805e8047014c014870b00fa000c05283cd0ca619048a48199004601fc0558103044902ae25e823521ca02ac0d4827880ff08d49b3945728aa06a43ef405380a600a406c405380fe01f4001823508da28fc04d80532396129437b87d122a21f8c079801701d6272c57280cb057d03ae11a835b01d503ce2c08345129227c46608ac480a728fc0798701226a1f5439580fb00a60d0c5358cef13ed03ee4e78a33031e2ba2079cb0514362e1c2538091068605fa029c701094e46cc8fb80530fa227dc07987e081d7058407991c501f901fe03f80a5079a0d541e593e681b301f423640cb802e01b44e5407f800628b400189c915fa01f457b83cd00da442c57f80070052121a03ec00308d601f403f80cb15fa272450a8afe8197000c235807d00fe12ac0658b0315ca2dcc4e540cb81962b9c0f689c4819744d43ea872b13120e5c4e6407f846a005c5168421146101f6235874500fa009c045809100fe2a9411a8017004e085c540407f86aa014a03ec00309c5014e25380d88007000c043823d110e099413181c500a608d403e837d04724d0c154932d00fe023c23587af058618ca03fc003010e08f44438263038a01f4065846c80fb000c043823d110e098c0e280a5046a237c3e2890f115611b2001c0eb110e08d401d8045038a014c03e80fb04c6099403f8231000615dc0dd40fb879a021c05283cb0c3903ae11a837d00f9014e11a827d046a04fc04380a5038a36b413c84bb01d60b74029809f0cf21a140b940f1827e03ae25d80ce81b308d400b91f7004d033e1e184068197029411a88ab062502e615881f0814b029405c80870479031e1338992817308d451c40a5818e02e431783fd0446029487483130ca60f4a052c2350172031c13e837b04f2099c134830b03d20b44169807b0356032c05281c8819708d401d8011029a215c2ff40c7846a01c401d85c7017218bc111808711c220fc47540b9846a09f413c804504d2099c04cc86906fa0dec001407d9b5a01143e280b8808b0fec3cc87c51b5a144406e85ff053900ee01d8799008a027c87d809880a32b2418284488077068c028803b079606fc200805d079a0aba028c03b00ba06fc2008279010e00441fe808906f60df403e8151018e11ac02886b701b2099446e8312818f10bc236866f013501f601d805d2685014617180510482009a01dc0c7028201f4957801b032e067c550814b00760ca49f980cb09fa210415440cb818e052c0a0803b27e6017403e92af0036065c0cf8aa1275e350c0d082a906260df427e845511da23748bd403b818e05040cb819f1542017401d8327127500ee063807d032e032c13c81a10282350c957801b007616b4371819f15424ebc067822301d5033e8bd832d08c9032e063814100fa4abc1be801a818f031c00d80cb038a0db2065c157018f031c02e85ff01960364067819b034e2a8402e80eba6ce0832065c0cf01964424295832a8197033c02e80eb06f606ac06582cd1275032e22a910100224ef4a2b832b01960332075c0c705520c4c16684ae81b3098c13c40cf88020bca063c0c707f6033c0e28172819f031c1fd830b0e160044067827906f607e413182131275033e185870b04520cac9de843a818f1c2c4b88156817317fc43440ab810e074c35b88e1024223aa02ec67d0e120f8a028c2e312fa10ac02e805080ef2d0c0f68b3c80bb03bc07884ad02b6474c59e405193b227843a189de802f017455580ef00a228bc013801715450146055805d155603bc551805114ee0d448dd405180ba2aac028870b017219a454e84b700ed02e6067805d155603bc1ab8aa30dee009c0e080ab24ee16d2028caa300a2))) (q (q (ReplayFast.packedGroup 6 0xd04662407184e6007202ec70b00b20f341d84039846a00e4029808704fa00ec02e822928c607d202ec235007209f401d805300e2017404880a5010e06cc2008b0707464f9c765834316ee21545c34071812201fc1e780a500e101fe11a814f220101c61aa828680bb01c402e8053010e08d438486af0cf2506c0fa405d829e00e4200807f00e2029411a8223010e4944384805d01ca187203fc235220100e6043805310b1007613d8087003a00e42f0822300fe022c1e680751aaa02342ff804d08da07cc44e91df011f12d43fa408d8bc20f3403a82250ba6088c13d82890e1600a43e2846b12363f3492384312296073c00c83eb0466094424f408b8062182c46d82fd05fe48541d58a5480ff0b6400988da807325040098868803b09ec13c808700a200e4111807f003a0f2c432401d84460f140818013015200749f784f3131501fe909932d00f900e613d8279010e014401c8d5500fa040c009931f015d01f61998d5506fa0dec043893b0552194c4159343062611b4495805b1232039c24585d105de4ed2028c969074e0f34432893b277a4e1408c830b0bfe1fd49d9811e807309ec1bd8279010e22f40098039030e02a4377895d253e4d0c05186e9013100e645e8013010e36e41718289081200e401486530616033409d8051028e26fa01cc8bd002600e4035cebd1da207f46d9403980d600e45618da280d716cc2a789e9157e29540a2806d19f62d2a02fc1ff1d850146154911d00a100e64f3806d14a500ce58782808057088c1e58940803f0af41c840138772040c0198039002609cc01583530e32027c2238129079a095405a82650442241c56740138066027c13d81c5104a00e409480a3002611ac047932d003e050405f8632803f48ec00f8252802700e40198313013e09ec412837d0252028c996846d023a4b4402f91dd002605748cd86872475017e13d803909ce03a2019c02b020600e4035827b0f8a17fc09483c30a3225c4378814f079a08d41e589210152095401981270422017c01b8b3702aa0ae47bd8f731ef20e6434a881f0fde0d8c3c682810ab64a8c91c405f85fa0bfc0138a551552017c552406b80720f3408183cb00d500361268285072a030c006406b80ce02a443d402b807201ac015810280d700e42238103060e09740148317062611b41be88a9023a04048ee403980d600941fd810301e24d0c081932d00d6009402983cd07960e141a983c30772149c01c807d05ca07940b68167159e09e4130826f133a24bc8b681f680fb12dc0bb827c8073040c412806b0796037408c8039059601f423688a9129a13f4121407d811e09f2035c27d020636b40298663056617fc1e683cb156a0552034ca4113b60bf403680368073260c2ea40098f2a1c9401c800880cf09846d7404f860a1bca01ac03504e600140e18bf0806b2cec0e089de805b03bc0458b2b1646442c4ea401585ee0016055802d00fe13bc00a9007000a188c8f287d50e56013c56e8b9f006a29ea027c015000a01fc27790070c4647943ea872b005a013c56a8b97006a29ca027c02d00fe13bc00a9007000a188c8f287d50fce1cac3e787c30f5201c40278ad91166019c5689267057e4b844b58abb07b201ac06040678cd2120c0c4926b1445013e03f84ef002a401c002862323ca1f448a8804f039629ba027c07f09de005480380050c4647943e787c324164f7401687d50e561ea465b841b006a29dc43e8a6d24ce0afc4b58abb07b2023411f403580da0594934402d80fe13bc00a9007000a188c8f287d10fc6281c4ff89c30cd220d44fd4015829e001403f84ef00e201f401a884d1092274c50389ff0c8a133c3e987cf0faa1ee43d487c30fce0054054806913f2168c1ec83d70b7216ec2a2854904f6095c033802d13f6013c3a483870e4a025c73d8e9704c20f341ef404f88321794225402d87860fe41e383b71d3e38d48598097005a013a033c03500e2274c054808700ce01fc277814f00fa281c00289ff0c8a133c3e787a90f8601a44fd89f907b21f543f380150ab2168c2dd8545015a4614209843f01c611ac9eb8afb004e042c55b92f6815b04e41e889ee80d348240c4920d13f100d601a807d00fe2e4c97587d50e5602cc9358a7a806b001403f836700fa01fc002803500d202cc5c54069a5d61f54395926b14e500d603e807f09de01fc03881c125d61f5439580690f9e1f0c0a780c50312063405680b3230a24f449c8a6d25d61f4c39a81c100da0494270803501a24b32062d2eb0faa1cac3e787c30f5207040a7836b0a0a49ac035887d14da0b844a4896b15760f64060c04f262901f6002807f14062ecc5d281c125da1f543958b8f016649a453b40158a9a15fc2db4005802a01fc038800500fa030406289d31386197c5018065096e02a44fc85a3253215144fd84a50bad031600a806d00fe0014277812314d90306060801480fb005403e80c1940e01b453d407d84f601fc002807d256a12a4038814f09de2c5406c8505031247f203ec14f00fa09ea002c27b000a401c12b801508de01fc277807109ae1f3c3d4807d00da03045118a7b14ee28ec536920d0952252455d83d512c2227c4b587790f3e298c38a823723fe114c983407da00e01fc0388a0313a6270c55989f90b46252403e937c800b0054237807f09de01c40a780c50cbe) (ReplayFast.packedGroup 6 0x267c28007810e002401f8007003e006c0098224803f001c13e801f008a0024436802108aa010200fc03f004a32d4003827904ae00240ef802d08aa007c2ec81371d020e640fe878d15621ed41308035054e40241a39092806b00240bc902303263fd2016c1df004a001c13e8279001200fc03c801f053e00d4329819507a600b48748492806b01e414f800703ae03bc0ef8279007e017c009802d0416153c1e989df006a0e8c3ad8b20805b00fc65a8009204e37d47419033073207f43c78fc100e609847fb4025800e09f413c83c500f20df41bd801f07420e7c01280290c0615841358269102e01aa012c3c500f2007c1be92530bfe173c2b082dd04d2040c0354007804a001c004807f000e02a401e83fd005a00a4044803f07a601e41d1806504e600145d19007069a0d2c9d8885515d100f600380a9001200fc01e8455003e04dc15481fd0bfa2ac429b805b11e500f602a8007014e02841268009007e00f402f85fd088e0f4c0328273061e018c117808c80cb00fc6aa88bc80ab0ff4003c009000e0b8c004803f00aa020c12a8029005a022c13980b5044200140488455003e019409b4091807e01e41e98335069a0e8c5bb89f706f22e1a045c055005a095404181dd03be002401f827b034a065403c83d317020a7c1d1808b1b720f7c1cc879d0121020e02a8009078a0e7c12a802900f2007c32686030b9e1584132827b032a0d7c46c806a80ab002401f825500aa1154113801f026e0aa40fe85fd156214dc05a8c63125625e4083405584aa020c0ee81df007e017c03c8013053e0f4c1d1944f011636e41ef83990f1a1e5c02a80918422002401f801d12ea232c9a9902b1f7e08146f9408da46602f44534083878a01e400f9253062e0df42ba407f88aa05ec15440258012001e01f829d000e088c490807f040e009203fc03f0412082c01b406583fa2ac202fc00912ca082c010405584e60c5a020c20b12c900f600f8078805b002432980130551001e01f8007055600da012c29f202d0086004803f000e0adc14f8da6803f002415c81ee801b0ccc13388ae801300242e9800c8013002408d8009078a0c1403c400d8012491c01092528013075c00680250012062c0154009801a0094049822300aa010400f80dd09e6181462a82cd26ce010400f85fd0026021c0ee81df007e0c5c16282732836017c17984cb2582466c05d83e7222a0acc0168595007a219c21e8399001207f47f0405f8206007a012c00d00aa08a402f8025001a08a413e8055025202d4111886901ba02a486f405f801a08a413e81290446010400f84f30a5602c200fc03f003d010601f82f5057201d2012c17504021272006c00d010e029401f8244801b015401f800d00ca09f41bd837d00f2009402090e508f609a45c14041856e0c140638040804b01e415b82b9001a019413e837b004a015412b803f0596017c6dc808b0082079c28183fb1902157c1ef8319048e086a032c00d00aa09cc0324079807e076a032c02500aa00fc18682cb27ce0adc5c1804101ba320416283d0808300fc032400d807e003400d80130081003602a82730082037400982d500f232041108255001a437a03cc005007e0bdc01b89210572025202fc2631135015602a802500f2037402f84f3058a028a02fc05500f2004c13d833306fa01fc02f8083066e040a045c08b03fa04ca045c03f1285020e01f8b8280ff516c146407980aa09ec199803f00f2088c00fc305003e07c203cc05504f60ccc035c03f00be0adc032c06b04162b0a02fc03f27cd016695d8029150d015602c80130056015202cc8690446010202ac03f124d010601f8041013a0adc490404388b200844374041855602e201fc03f00820f1c1d388c280830f1c1d38223007e0194020819d041219c2020c223007e25a422e889700820adc278404185ae07c201fc1d703ba077c0438969007e019402082ab056e0a7c0ce80f505e20dec1d383050446010c4d080550232093c9c2831900ae028c12b83cd07321e343da82191dbd015e1928323035a06ac13293ad0dc9015602f896480870bc41c983cd010e25a4418843500b221c444b81ad1c963bcc9f1878f00e63b5c130808324762e0490a918b019101061d3839300ca01040f882b1057a0a940ce8043000207fc02a80f5079a0dec178883100ae3ef421a82611702117c45a4057879a25a444b8fd080ab0aa42398fec80870f341118864808307c4020803f00ca0ac40ce80f50dde0f344b4806110c901060eb803f008221ec995404180ca060a01fc0650082022c0ce83cd004a010c11a824d00ae088c07a862b0c5e0dec02a80a908020ff428783ef011a00fc1cc82991fa21e3c3f582b700fe01e404881ff0d323b3a03fc07f03fe3ce2048c3c9198a3b72046c08b00ca06740218057044603d4315862f07fa02a402a837b00820a6422e40799dc201e479040578c5601540458065033a03d41bd8043079a0104054829910c9010e0458065033a440402083cd00861a740b4896904fa00ec1be81d700ae01869c2893a80af010c1e7862b00ae09e4020896908f209f41e68099060a259c21d86e300c200b2045c3cf03f608241e6862f1fcd01fe0ce802500fe18bc00382b7053e0ae46da8df707ea076203fc0251bc24fd44b482b7058a3b4a03cc0790f1a1e3c3da87eb043e)) (q (ReplayFast.packedGroup 6 0xbfc2a789290059001e0028001005200aa000c005007e000400e82ff0a9e17ac1e6863910161d3c01081e100e90006017800500020094385822908ce275c013809b021e0bf406a4005805e021c009800d00460b8c1be800b0a8a088c0498033000a00fc0e08865127e034c62a8cd5003d00160068007007e00144c78014806b2194483893e8067021c0248023807600360178013010e08a4005800d00360454a2d810d05ce008a006c02f0452021c0058013007e0f3404d804503824bac3e987d50e6a1cac00680f901fd0036014800c8027021c0098033006a00260058223001100d600d8035021900ce04380490076004e01780870452002c3e2803d06b200cc009803703e100ee01a819d00da010a019d45b003600cc086401180762162007c00328c60102004c00f00121a5400840498796002a023c229005d00060009444808b000403440438002090200bc001002d00ee000803a808300040fa403f800203ba01ec00112f900de000932a806b000455a403380022a3a00dc001003500be000827c805b00044ea402b80022782012c00113b5008e0008b0a803f00045a1401d8002277a00cc00113a100560008b1e801b0004523400780022cea002ca41000300140158000800b00140bd80050026000422a812904aa13cc49f400580020f2c000845510c900060008005079a001c08690c91d2500160008013000e236a000c007000a00043e28dad0bfe0052000c00700320434002800d00ba0002006c005001a001c00c824b021a04a44b4801d000310941568000803b0f9447688470fea127a00cc0071b5e0014038935b003a0f4c00a8007025208942e9803509d200b43918019093e007c014809b15264cdc21c84bd039d007e11285ff011e22a200ec015000e149402c8224802b001c434400d80e20012003c12900150016094800b003a0012000c0010406007a002c129001624840028007005200541a680330339001e00a8007015204a400640078252002c003801d802a0432003c129001608d4002825f002a248400e8335006e0094003834b069a008c284855f04361ed43f485830a9e27340368a30803b019c00e402d84ae22c2003c0071ef100960038f7a8047001c7aa4021800e083a00fc0071e8900460038fa8801f001c7d3400d801609ec086806710f5002e00583cd074e0034007837b12d2004400f836d0282018200fc6ef00c1004600583a7079a2192006c00b001e003441892af04e60142006c00f06fa0dec00583a7079a004400f800d074e0f3449d401f92d220c41be837b055210ec08c8313059a015c14985c304ca0a2a008c007047a09549958eb8801f03d4005400d92d2093c9de82cf00ae4e12005c00b00260044006803d268602dc00f400d8016004c006802106fa0dec00880230552194c415934300b60f040d881ab02de04f4096883711a10036005801300420044007800d0059003e0098023055200360179342801700841bd80110016027c012800f007e0044010800b013e003400f403f8ba6093c2b6400f88020c02005c8bd0022002c1e9802106f6003c1be91d521d21504246862710e20b440d5804b0286059c0428406804b008445e8023127d002e010801106f6003c1be8025052a010c292817d00b20e24136803509ea158451a803f265a4afc02481171116036c005931e807f016400f40358c0200a4301402586f6003c012802d265a01243d38ace804b0dec01182a90092041440b826724310086010822d0021008600380250042004c00882e3077200d40179343007e11ac09d84311592035c5878004807f004c188882112e622a201ac0070772004c171861f063a001413d830d0e2e0c5c3d78b0f10e6149c0e6948b1592035a017c15901e100961e18021802208b407088bc80230044010801300a600d41fe802f004a0dec01e8653268649cc345846d000e0c4c6dc8deb103e157c28186bd049a22aa01ec013005900d6012802100a6004c00890dd006a00f4329934324e611b4003868b06f60c4c8ee82cd1b7237ac40f855d0abe23bc28183eb22ce131c5ac85da807b00840098011005900d61e18020805b001c9f3804f0476079c10282bb1d550096002801105c60c5c01493e7069a0d2c9d893c314660e3c574401f800e4f9c3b98a170542007a010c8bd002300440108013004a008c154802306fa071c32985ff009a1a9402d802d10c611b48a5891900321744177402d8ca60c4a010c103001a4c6c49d40118042004c01680230552194c0108013005a008c3b9837d06f60f0c01a807d06f60c4c168807b06fa0294133827310c606ac077897d007600442a78b13029a29144ef8b3b09aa19ec03b403586260b4400982a9009600d413087810bfe228c0954035800e0b4405280a304aa099c0f480ef12fa06ac2a78c05067e052458940238666099c1348022805b0084012c013061a0b2c4178316804300940168021061643a45834021805a00940818007065e029418982cb0ee60ff41e9802f12c635541f7825704e600d4077897d00760082016c025065e029413e827b04ae0c5c014830d059607ac0f4802d007a437c06f8f9722f500f6003802d005e258c1f78035151224ca01ac0071f163d5c5928f80805b001c023808100dd00960708103001b0dec432893b0ba60032010c54f08d1007e6d182051d55) (ReplayFast.packedGroup 3 0x5e00040438003002200bc0028001010e002c114800e800b00bc00080030062001417e8026800b00bc0008003000a003400d4005805e000401c80050006006c08682e705fa001c5568dad1461001e01780050002000c023945b022a2982002c02f000a0004001801700360bf408640058002021c58c4001805e021c002800106fa002c1118007001200ac9ba941b006900260038001010e0022003c0870092000600280010036001c00e800d85fe0432003c02f003608a4086945b05ce0062000c02f000a009401f8001005636b401e8007003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28075 : (runProg 6 (evenMask 217) (s28075,get4 s28075 0) p28075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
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
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h44 h76 h82 h84 h88 h94 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R (R Z7439 u44 44) u94 94),(R u1 Z3 1)⟩,⟨(R u20 Z978 20),(R (R Z4855 u72 72) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5968,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6823,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4080 u76 76),(R (R Z7723 u44 44) u94 94),(R u65 Z232 65)⟩,⟨(R u26 Z1236 26),(R (R (R Z5032 u76 76) u103 103) u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2318,Z6160,Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R Z6960 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4358 u120 120),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 Z1410 26),(R Z5189 u112 112),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2537 113),(R Z6496 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),Z7115,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4684 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,(R Z5698 u112 112),Z1659,Z1659⟩,⟨Z2768,Z6700,Z2768,Z2768⟩,⟨Z3615,(R (R Z7240 u82 82) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7585 u94 94),(R u65 Z29 65)⟩,⟨Z1051,(R Z4908 u76 76),Z1051,Z1051⟩,⟨Z2099,Z6015,Z2099,Z2099⟩,⟨(R u127 Z3061 127),(R Z6843 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4120 u76 76),Z7757,(R u102 Z283 102)⟩,⟨(R u26 Z1294 26),(R Z5050 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2355,(R Z6212 u82 82),Z2355,Z2355⟩,⟨Z3201,(R Z7029 u44 44),Z3201,Z3201⟩⟩,⟨⟨Z579,Z4468,Z579,Z579⟩,⟨Z1471,(R Z5395 u103 103),Z1471,Z1471⟩,⟨(R u113 Z2572 113),Z6548,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,Z7149,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z748 79),Z4732,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5739 u112 112),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u63 Z2811 63),Z6730,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3665,(R Z7282 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3998 u72 72),(R Z7640 u94 94),(R u65 Z62 65)⟩,⟨Z1086,(R (R Z4948 u76 76) u112 112),Z1086,Z1086⟩,⟨Z2146,Z6064,Z2146,Z2146⟩,⟨Z3100,Z6881,Z3100,Z3100⟩⟩,⟨⟨Z354,Z4170,(R Z7833 u44 44),Z354⟩,⟨(R u26 Z1311 26),(R Z5120 u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6260,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3236 63),(R Z7052 u82 82),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4526 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1507 26),(R Z5416 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2636 113),Z6591,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R Z7175 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z767 15),(R Z4756 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1853 100),(R (R Z5824 u103 103) u112 112),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2920 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3724,Z7329,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4038 u72 72) u120 120),Z7677,(R u65 Z129 65)⟩,⟨(R u88 Z1156 88),(R Z4990 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2236,Z6112,Z2236,Z2236⟩,⟨Z3121,(R (R Z6906 u82 82) u94 94),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z446 65),(R Z4300 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z5166 u103 103),Z1393,Z1393⟩,⟨(R u49 Z2518 49),(R Z6432 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),Z7079,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z696,(R (R Z4636 u103 103) u112 112),Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5634 u106 106) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2712 49),(R Z6656 u44 44),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3542,(R Z7215 u82 82),Z3542,Z3542⟩⟩,⟨⟨Z917,(R Z4798 u72 72),Z917,Z917⟩,⟨(R Z1896 u38 38),(R (R Z5851 u106 106) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2965,Z6777,Z2965,Z2965⟩,⟨Z3773,(R Z7372 u44 44),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R Z7443 u94 94),(R u1 Z12 1)⟩,⟨(R u20 Z985 20),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1989,(R Z5985 u94 94),Z1989,Z1989⟩,⟨(R u63 Z3019 63),Z6827,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z247,(R (R Z4095 u76 76) u106 106),(R Z7727 u94 94),Z247⟩,⟨Z1248,(R (R Z5037 u76 76) u106 106),Z1248,Z1248⟩,⟨Z2338,(R Z6172 u82 82),Z2338,Z2338⟩,⟨Z3175,(R Z6977 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4366,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u20 Z1414 20),(R Z5349 u120 120),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2542 49),(R (R Z6516 u44 44) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3294 127),(R Z7119 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4698 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5725 u103 103) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2778 u38 38),Z6708,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3619,(R (R Z7245 u82 82) u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3914,Z7596,(R u65 Z34 65)⟩,⟨Z1064,(R Z4915 u76 76),Z1064,Z1064⟩,⟨Z2109,Z6024,Z2109,Z2109⟩,⟨Z3071,Z6855,Z3071,Z3071⟩⟩,⟨⟨(R u102 Z293 102),Z4132,Z7763,(R u102 Z293 102)⟩,⟨(R u26 Z1298 26),(R (R Z5054 u76 76) u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2364,(R Z6220 u82 82),Z2364,Z2364⟩,⟨Z3215,Z7035,Z3215,Z3215⟩⟩,⟨⟨(R Z589 u44 44),Z4492,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1493,(R (R Z5400 u106 106) u120 120),Z1493,Z1493⟩,⟨(R u49 Z2597 49),Z6556,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,Z7161,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4738 u72 72) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),Z5746,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2826 63),Z6736,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3680,(R (R Z7286 u44 44) u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4005 u72 72),(R Z7647 u44 44),(R u65 Z70 65)⟩,⟨Z1096,(R Z4953 u76 76),Z1096,Z1096⟩,⟨Z2156,Z6079,Z2156,Z2156⟩,⟨Z3108,Z6885,Z3108,Z3108⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4178 u120 120),Z7839,(R (R Z378 u24 24) u40 40)⟩,⟨Z1366,Z5133,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6280,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z7058,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4540 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1511 26),(R (R Z5481 u103 103) u106 106),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u20 Z2654 20),Z6608,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3464,(R Z7180 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4764 u72 72) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1858 100),(R (R Z5834 u103 103) u112 112),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2930 49),(R Z6760 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3745,(R Z7338 u44 44),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4048 u72 72),(R Z7681 u44 44),(R u20 Z147 20)⟩,⟨(R u88 Z1162 88),(R (R Z4999 u76 76) u120 120),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2241,(R Z6128 u94 94),Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z6914 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4312,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1397 26),(R Z5171 u103 103),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2525 113),(R Z6451 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),(R Z7096 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z706,(R Z4652 u106 106),Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5650 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2727 113),Z6672,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,(R Z7223 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z960,(R Z4811 u72 72),Z960,Z960⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5864 u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2977,(R Z6788 u44 44),Z2977,Z2977⟩,⟨Z3810,(R Z7391 u44 44),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,Z7487,(R u65 Z21 65)⟩,⟨Z1023,(R (R (R Z4886 u72 72) u106 106) u120 120),Z1023,Z1023⟩,⟨(R Z2002 u40 40),Z5992,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3030 63),(R Z6831 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z261,(R Z4102 u76 76),(R Z7731 u94 94),Z261⟩,⟨(R Z1285 u90 90),(R (R Z5041 u76 76) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2344,(R (R Z6191 u82 82) u94 94),Z2344,Z2344⟩,⟨Z3191,(R Z6989 u94 94),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z525 15),(R Z4444 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5360 u120 120),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2546 49),(R Z6524 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z7126 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4710 u112 112) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5730 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2789 102),Z6715,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3637,(R (R Z7252 u44 44) u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3954,Z7629,(R u1 Z38 1)⟩,⟨Z1074,(R Z4919 u76 76),Z1074,Z1074⟩,⟨(R Z2133 u106 106),Z6031,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3086,Z6870,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),Z4144,Z7768,(R u15 Z308 15)⟩,⟨(R u26 Z1302 26),(R Z5080 u103 103),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2372 u38 38),(R Z6231 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3226 u94 94),(R Z7041 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4502 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1497 u94 94),(R Z5405 u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2610 49),Z6567,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,(R Z7166 u44 44),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1791,(R Z5750 u120 120),Z1791,Z1791⟩,⟨Z2860,Z6744,Z2860,Z2860⟩,⟨Z3699,(R Z7290 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4020 u72 72) u103 103),(R Z7655 u44 44),(R u1 Z103 1)⟩,⟨Z1112,(R (R Z4962 u76 76) u112 112),Z1112,Z1112⟩,⟨(R Z2162 u44 44),Z6087,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3112,Z6895,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z415 1),Z4254,(R Z7847 u44 44),(R u1 Z415 1)⟩,⟨Z1375,(R Z5140 u103 103),Z1375,Z1375⟩,⟨(R (R Z2476 u40 40) u44 44),Z6328,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),Z7065,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z686,Z4546,Z686,Z686⟩,⟨Z1515,(R (R Z5491 u106 106) u120 120),Z1515,Z1515⟩,⟨(R Z2668 u36 36),Z6616,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3517,(R Z7186 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4786 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1864 100),(R Z5842 u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2946 113),Z6764,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3759,(R (R Z7348 u44 44) u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z194,(R Z4060 u76 76),Z7686,Z194⟩,⟨Z1181,(R Z5006 u76 76),Z1181,Z1181⟩,⟨Z2300,Z6136,Z2300,Z2300⟩,⟨(R u63 Z3139 63),(R Z6927 u44 44),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4340 u103 103),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u20 Z1402 20),(R (R Z5175 u106 106) u120 120),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2529 113),Z6464,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,Z7104,Z3264,Z3264⟩⟩,⟨⟨Z715,(R (R Z4657 u106 106) u112 112),Z715,Z715⟩,⟨(R Z1627 u24 24),Z5661,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2738 113),(R Z6680 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,(R Z7228 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4841 u72 72) u103 103),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1955 102),Z5882,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2982,(R Z6807 u94 94),Z2982,Z2982⟩,⟨Z3823,Z7396,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,Z7577,(R u65 Z25 65)⟩,⟨Z1044,(R (R Z4900 u72 72) u112 112),Z1044,Z1044⟩,⟨Z2089,Z6000,Z2089,Z2089⟩,⟨(R u127 Z3050 127),(R Z6836 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4110 u76 76) u120 120),Z7744,(R Z272 u38 38)⟩,⟨(R u26 Z1290 26),(R Z5046 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2349,(R Z6199 u82 82),Z2349,Z2349⟩,⟨Z3197,(R Z7022 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z555 79),(R Z4454 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R Z5369 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2550 49),(R Z6532 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z7133,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),(R Z4720 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5734 u106 106) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 Z2799 102),Z6721,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3644,(R Z7256 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3978 u72 72),(R Z7635 u94 94),(R u1 Z42 1)⟩,⟨Z1082,(R Z4940 u76 76),Z1082,Z1082⟩,⟨Z2142,Z6040,Z2142,Z2142⟩,⟨(R Z3095 u44 44),(R Z6876 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4160 u103 103),Z7804,(R u15 Z320 15)⟩,⟨(R u26 Z1306 26),(R Z5085 u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2384,Z6248,Z2384,Z2384⟩,⟨(R u63 Z3232 63),(R (R Z7048 u44 44) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4521 u103 103),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,(R (R Z5412 u112 112) u120 120),Z1503,Z1503⟩,⟨(R u113 Z2632 113),(R Z6583 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,Z7170,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z5818 u103 103) u106 106),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6748 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3710,Z7304,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4030 u72 72),Z7663,(R u65 Z117 65)⟩,⟨(R Z1151 u24 24),(R (R Z4984 u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2212 u44 44),Z6099,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3117,Z6900,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z434 65),(R Z4288 u106 106),Z7852,(R u65 Z434 65)⟩,⟨Z1388,(R Z5145 u120 120),Z1388,Z1388⟩,⟨(R u49 Z2509 49),(R Z6408 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z7070,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z691,(R (R Z4624 u103 103) u106 106),Z691,Z691⟩,⟨(R u26 Z1519 26),Z5606,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2700,Z6624,Z2700,Z2700⟩,⟨Z3527,(R (R Z7197 u44 44) u82 82),Z3527,Z3527⟩⟩,⟨⟨(R u20 Z876 20),(R Z4794 u72 72),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1886,(R (R (R Z5847 u106 106) u112 112) u120 120),Z1886,Z1886⟩,⟨(R u113 Z2955 113),Z6769,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3763,(R Z7352 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4073 u76 76),(R Z7696 u94 94),(R u1 Z213 1)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R Z5010 u76 76),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨Z2313,(R Z6151 u44 44),Z2313,Z2313⟩,⟨(R u127 Z3152 127),(R Z6935 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4348,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1406 26),(R Z5183 u112 112),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2533 113),Z6480,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),Z7108,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4668 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1631 u24 24),(R (R Z5689 u106 106) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2745 113),Z6691,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3596,(R Z7235 u82 82),Z3596,Z3596⟩⟩,⟨⟨Z969,(R (R Z4851 u72 72) u103 103),Z969,Z969⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5956,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3002,Z6817,Z3002,Z3002⟩,⟨Z3830,(R Z7423 u94 94),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R Z7440 u94 94),(R u1 Z4 1)⟩,⟨(R u20 Z979 20),(R (R Z4856 u72 72) u120 120),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5972,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6824 u44 44),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4092 u76 76) u103 103),(R (R Z7724 u44 44) u94 94),(R u65 Z237 65)⟩,⟨(R u26 Z1241 26),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2319,Z6164,Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z6968,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4360 u120 120),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u20 Z1411 20),(R Z5190 u120 120),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2538 113),(R Z6500 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),Z7116,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4692,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5701,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2775,Z6703,Z2775,Z2775⟩,⟨Z3616,(R (R Z7242 u82 82) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R Z7586 u94 94),(R u65 Z30 65)⟩,⟨Z1053,(R Z4910 u76 76),Z1053,Z1053⟩,⟨Z2104,Z6016,Z2104,Z2104⟩,⟨(R u127 Z3062 127),Z6844,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z290,Z4126,Z7758,Z290⟩,⟨(R u26 Z1295 26),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2358,(R (R Z6215 u44 44) u82 82),Z2358,Z2358⟩,⟨Z3208,(R Z7030 u44 44),Z3208,Z3208⟩⟩,⟨⟨Z586,Z4470,Z586,Z586⟩,⟨Z1490,(R Z5397 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2573 113),(R Z6551 u44 44),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,(R Z7158 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4733 u72 72) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R Z5743 u112 112),Z1765,Z1765⟩,⟨(R u63 Z2814 63),(R Z6731 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3666,(R (R Z7283 u44 44) u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4000 u72 72),(R Z7641 u94 94),(R u65 Z63 65)⟩,⟨Z1093,(R (R Z4949 u76 76) u120 120),Z1093,Z1093⟩,⟨Z2153,Z6067,Z2153,Z2153⟩,⟨Z3101,Z6882,Z3101,Z3101⟩⟩,⟨⟨Z364,Z4172,(R Z7836 u44 44),Z364⟩,⟨Z1341,Z5127,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6264,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),Z7055,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4528 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,Z5417,Z1508,Z1508⟩,⟨Z2645,Z6592,Z2645,Z2645⟩,⟨Z3458,(R Z7176 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z768 15),(R Z4757 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5828 u103 103) u112 112),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u49 Z2921 49),(R Z6754 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3733,Z7331,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4040 u72 72) u120 120),(R Z7678 u44 44),(R u65 Z130 65)⟩,⟨(R u88 Z1158 88),(R Z4991 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2237,Z6120,Z2237,Z2237⟩,⟨Z3122,(R Z6907 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u65 Z447 65),(R Z4304 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z5168 u103 103) u112 112),Z1394,Z1394⟩,⟨(R u49 Z2520 49),Z6435,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3257 127),Z7080,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z697,(R (R Z4640 u103 103) u120 120),Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5635 u106 106) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2717 49),Z6660,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3543,(R (R Z7216 u82 82) u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z4806 u72 72) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1905 102),(R Z5853 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2968,Z6778,Z2968,Z2968⟩,⟨Z3774,Z7387,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R Z7481 u44 44),(R u1 Z18 1)⟩,⟨(R u20 Z986 20),(R (R Z4883 u72 72) u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1990,(R Z5987 u94 94),Z1990,Z1990⟩,⟨(R u63 Z3023 63),Z6828,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z250,(R (R Z4096 u76 76) u106 106),(R Z7728 u94 94),Z250⟩,⟨Z1274,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1274,Z1274⟩,⟨Z2340,(R Z6176 u82 82),Z2340,Z2340⟩,⟨Z3177,Z6979,Z3177,Z3177⟩⟩,⟨⟨Z512,Z4368,Z512,Z512⟩,⟨Z1427,Z5351,Z1427,Z1427⟩,⟨(R u49 Z2543 49),(R Z6519 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),(R Z7120 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4700 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5727 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2779 u38 38),Z6711,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3620,(R (R Z7246 u82 82) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3915,Z7609,Z35⟩,⟨Z1070,(R Z4916 u76 76),Z1070,Z1070⟩,⟨Z2128,Z6025,Z2128,Z2128⟩,⟨Z3073,(R Z6858 u44 44),Z3073,Z3073⟩⟩,⟨⟨(R Z294 u72 72),Z4138,Z7765,(R Z294 u72 72)⟩,⟨(R u26 Z1299 26),(R (R Z5055 u76 76) u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2367,(R Z6224 u82 82),Z2367,Z2367⟩,⟨Z3220,(R Z7037 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R Z590 u44 44),Z4496,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1494 u94 94),(R Z5401 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2598 49),Z6559,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,Z7162,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4739 u72 72) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),(R (R Z5747 u112 112) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2847 127),(R Z6737 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3684,(R Z7287 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4006 u72 72),Z7648,(R Z87 u82 82)⟩,⟨(R Z1102 u24 24),(R Z4955 u76 76),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2157 u44 44),Z6080,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3109,Z6888,Z3109,Z3109⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4180 u120 120),Z7841,(R (R Z379 u24 24) u40 40)⟩,⟨Z1369,(R Z5134 u112 112),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6288,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),Z7062,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4542 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1512 26),(R (R Z5484 u103 103) u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2658,(R Z6611 u44 44),Z2658,Z2658⟩,⟨Z3465,(R (R Z7183 u44 44) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4765 u72 72) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5838 u106 106),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u49 Z2932 49),(R Z6761 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3746,Z7340,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4050 u76 76),Z7682,(R u20 Z153 20)⟩,⟨(R u88 Z1165 88),(R Z5001 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u100 Z2276 100),Z6131,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3128 63),(R Z6915 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,Z4318,Z459,Z459⟩,⟨(R u26 Z1398 26),(R Z5172 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2526 113),(R Z6452 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),Z7097,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z708,(R Z4653 u106 106),Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5655 u103 103),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2731 113),(R Z6675 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,(R Z7224 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z961,(R (R Z4831 u72 72) u106 106),Z961,Z961⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5865 u112 112),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u26 Z2978 26),Z6790,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3813,Z7392,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R Z7567 u94 94),(R u65 Z22 65)⟩,⟨Z1025,(R (R Z4888 u72 72) u106 106),Z1025,Z1025⟩,⟨Z2083,Z5995,Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z6833 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4104 u76 76),(R Z7732 u94 94),(R Z269 u38 38)⟩,⟨(R Z1286 u90 90),(R Z5042 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2345,(R (R Z6192 u82 82) u94 94),Z2345,Z2345⟩,⟨Z3194,(R Z6990 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),Z4448,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5361,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2547 49),(R Z6527 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,(R Z7127 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4712 u112 112) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1712,(R Z5731 u103 103),Z1712,Z1712⟩,⟨(R u102 Z2796 102),Z6716,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3639,(R Z7253 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3966,Z7630,(R u1 Z39 1)⟩,⟨Z1075,(R Z4920 u76 76),Z1075,Z1075⟩,⟨(R Z2134 u106 106),Z6032,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3092 u44 44),Z6873,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4145,(R Z7787 u44 44),(R u15 Z309 15)⟩,⟨(R u26 Z1303 26),(R Z5081 u106 106),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2373 u38 38),(R Z6232 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3227 u94 94),(R (R Z7042 u82 82) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z621 15),Z4508,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R Z5408 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2621 113),Z6568,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3432,Z7167,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4745 u72 72) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1799 100),(R Z5751 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2870,Z6745,Z2870,Z2870⟩,⟨Z3701,(R Z7291 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4022 u72 72) u106 106),Z7657,(R u1 Z104 1)⟩,⟨(R u88 Z1118 88),(R (R Z4963 u76 76) u120 120),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2189,Z6091,Z2189,Z2189⟩,⟨Z3113,(R Z6896 u44 44),Z3113,Z3113⟩⟩,⟨⟨(R u1 Z423 1),Z4264,(R Z7848 u44 44),(R u1 Z423 1)⟩,⟨Z1376,(R Z5141 u106 106),Z1376,Z1376⟩,⟨(R Z2477 u44 44),Z6340,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),Z7066,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,Z4547,Z688,Z688⟩,⟨Z1516,(R Z5492 u106 106),Z1516,Z1516⟩,⟨(R u100 Z2681 100),Z6619,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3521,(R Z7187 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4788 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1868 100),(R (R Z5843 u106 106) u112 112),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2947 113),Z6766,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3760,(R Z7349 u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4062 u76 76),(R Z7691 u94 94),(R u1 Z200 1)⟩,⟨(R u88 Z1210 88),(R Z5007 u76 76),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2301,Z6139,Z2301,Z2301⟩,⟨(R u63 Z3140 63),Z6928,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,(R Z4342 u106 106),Z472,Z472⟩,⟨(R u20 Z1403 20),(R Z5176 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2530 113),(R Z6473 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z7105,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4658 u106 106) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1628 u24 24),Z5662,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2739 113),(R Z6683 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,(R Z7229 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4842 u72 72) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1956 102),(R Z5934 u44 44),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u26 Z2984 26),Z6810,(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3826,Z7397,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R Z7578 u94 94),(R u65 Z26 65)⟩,⟨Z1045,(R (R Z4902 u72 72) u120 120),Z1045,Z1045⟩,⟨Z2090,Z6008,Z2090,Z2090⟩,⟨(R u127 Z3051 127),(R Z6837 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4112 u76 76) u120 120),(R Z7754 u44 44),(R Z273 u38 38)⟩,⟨(R u26 Z1291 26),(R (R Z5047 u76 76) u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2351,(R Z6200 u82 82),Z2351,Z2351⟩,⟨Z3198,Z7023,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z556 79),(R Z4456 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,(R Z5370 u120 120),Z1452,Z1452⟩,⟨(R u49 Z2551 49),Z6535,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,Z7134,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),(R Z4724 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1736 u36 36),(R (R Z5735 u106 106) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2801 u120 120),Z6727,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3645,(R Z7269 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3980 u72 72),(R Z7637 u94 94),(R u1 Z43 1)⟩,⟨Z1083,(R Z4941 u76 76),Z1083,Z1083⟩,⟨Z2143,(R Z6059 u94 94),Z2143,Z2143⟩,⟨(R Z3096 u44 44),(R Z6877 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4162 u106 106),(R Z7811 u44 44),(R u79 Z340 79)⟩,⟨(R u26 Z1307 26),Z5087,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u102 Z2394 102),(R Z6252 u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3233 63),(R Z7049 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z643,(R Z4522 u103 103),Z643,Z643⟩,⟨Z1504,(R Z5413 u112 112),Z1504,Z1504⟩,⟨(R u113 Z2633 113),(R Z6584 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3445,Z7171,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4749 u72 72) u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R (R Z5819 u103 103) u106 106) u112 112),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6749 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3718,Z7306,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4032 u72 72),Z7664,(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R (R Z4987 u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2217,Z6100,Z2217,Z2217⟩,⟨Z3118,(R Z6901 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z437 65),Z4292,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,Z5146,Z1389,Z1389⟩,⟨(R u49 Z2510 49),Z6411,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R Z7071 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z693,(R Z4628 u103 103),Z693,Z693⟩,⟨Z1520,(R (R Z5628 u103 103) u112 112),Z1520,Z1520⟩,⟨(R u49 Z2701 49),Z6627,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3528,(R Z7198 u82 82),Z3528,Z3528⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4795 u72 72) u112 112),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1892 u38 38),(R (R Z5848 u106 106) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2956 113),(R Z6774 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3764,Z7356,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4076 u76 76),(R Z7709 u94 94),(R u65 Z221 65)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R Z5011 u76 76),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨Z2315,(R Z6152 u44 44),Z2315,Z2315⟩,⟨(R u127 Z3153 127),Z6936,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4352,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1407 26),Z5186,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2534 113),Z6484,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),Z7110,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4672 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u88 Z1649 88),(R (R Z5690 u106 106) u120 120),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2753,Z6692,Z2753,Z2753⟩,⟨Z3604,(R Z7236 u82 82),Z3604,Z3604⟩⟩,⟨⟨(R u20 Z972 20),(R (R Z4852 u72 72) u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5960,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z3012 u106 106),(R Z6818 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3831,(R Z7429 u44 44),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R Z7441 u94 94),(R u1 Z5 1)⟩,⟨(R u20 Z980 20),(R Z4857 u72 72),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u102 Z1970 102),Z5980,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6825,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4093 u76 76) u106 106),(R (R Z7725 u44 44) u94 94),(R u65 Z238 65)⟩,⟨(R u26 Z1242 26),(R (R Z5035 u76 76) u103 103),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2327,Z6166,Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R Z6971 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4362,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u20 Z1412 20),(R Z5191 u120 120),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2539 113),(R Z6504 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3274 63),Z7117,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4694 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5704 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2776 u38 38),Z6704,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3617,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7587 u94 94),(R u65 Z31 65)⟩,⟨Z1057,(R (R Z4913 u76 76) u103 103),Z1057,Z1057⟩,⟨Z2105,Z6019,Z2105,Z2105⟩,⟨(R u127 Z3063 127),Z6845,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4128,(R Z7759 u44 44),(R u102 Z291 102)⟩,⟨(R u26 Z1296 26),(R (R Z5052 u76 76) u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2360,(R (R Z6216 u44 44) u82 82),Z2360,Z2360⟩,⟨Z3209,Z7031,Z3209,Z3209⟩⟩,⟨⟨(R Z587 u44 44),(R Z4484 u103 103),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1491,(R Z5398 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2575 113),(R Z6552 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,Z7159,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4735 u72 72) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1782,(R Z5744 u120 120),Z1782,Z1782⟩,⟨(R u63 Z2815 63),Z6732,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3668,(R (R Z7284 u44 44) u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4002 u72 72),(R Z7642 u94 94),(R u65 Z66 65)⟩,⟨Z1094,(R Z4950 u76 76),Z1094,Z1094⟩,⟨Z2154,Z6068,Z2154,Z2154⟩,⟨Z3106,Z6883,Z3106,Z3106⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4174 u112 112),Z7837,(R (R Z376 u24 24) u40 40)⟩,⟨Z1362,(R Z5130 u103 103),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6272,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),Z7056,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4536,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1509,(R Z5457 u106 106),Z1509,Z1509⟩,⟨Z2647,Z6595,Z2647,Z2647⟩,⟨Z3460,(R (R Z7177 u82 82) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4760 u72 72) u103 103),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2927 49),(R Z6756 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3735,(R Z7332 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R Z4044 u72 72),(R Z7679 u44 44),Z141⟩,⟨(R u88 Z1159 88),(R (R Z4995 u76 76) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2238,Z6124,Z2238,Z2238⟩,⟨Z3123,(R (R Z6912 u44 44) u82 82),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z449 65),Z4308,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1395 26),(R (R Z5169 u103 103) u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2522 49),Z6440,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3258 127),Z7081,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z702,(R Z4644 u103 103),Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5636 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),Z6664,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,(R Z7217 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u20 Z925 20),(R Z4807 u72 72),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u102 Z1906 102),(R Z5859 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2971,Z6781,Z2971,Z2971⟩,⟨Z3799,(R Z7388 u44 44),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7484,(R u65 Z19 65)⟩,⟨(R u20 Z990 20),(R (R Z4884 u72 72) u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1998 u40 40),(R Z5988 u94 94),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3024 63),(R Z6829 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z258,(R Z4098 u76 76),(R Z7729 u94 94),Z258⟩,⟨(R Z1282 u90 90),(R (R (R Z5039 u76 76) u106 106) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2342,(R Z6184 u82 82),Z2342,Z2342⟩,⟨Z3186,Z6980,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z518 15),Z4424,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5356 u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2544 49),(R Z6520 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z7123 u44 44) u94 94),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z735 15),Z4704,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5728 u103 103) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2787 102),Z6713,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3632,(R (R Z7247 u82 82) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3946 u106 106),Z7622,(R u1 Z36 1)⟩,⟨Z1071,(R (R Z4917 u76 76) u112 112),Z1071,Z1071⟩,⟨(R Z2130 u106 106),Z6027,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3080,Z6862,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z302 15),Z4140,Z7766,(R u15 Z302 15)⟩,⟨(R u26 Z1300 26),(R Z5056 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2369 u38 38),(R Z6227 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3224,(R Z7038 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R Z591 u44 44),(R Z4498 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1495 u94 94),(R Z5402 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2606 49),Z6560,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3397,(R Z7163 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4740 u72 72) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),(R Z5748 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2850 127),Z6738,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3686,(R Z7288 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4007 u72 72),Z7649,(R u1 Z91 1)⟩,⟨(R u88 Z1105 88),(R (R Z4958 u76 76) u103 103),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2158 u44 44),(R Z6083 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3110,Z6889,Z3110,Z3110⟩⟩,⟨⟨Z406,Z4184,Z7842,Z406⟩,⟨Z1370,(R Z5135 u120 120),Z1370,Z1370⟩,⟨Z2470,Z6292,Z2470,Z2470⟩,⟨(R u63 Z3244 63),(R Z7063 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z669,(R Z4544 u120 120),Z669,Z669⟩,⟨(R u26 Z1513 26),(R Z5489 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u20 Z2660 20),(R Z6612 u44 44),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3467,(R Z7184 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4766 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5839 u106 106) u112 112),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2940 113),(R Z6762 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3756,Z7342,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4052 u76 76),Z7684,(R u20 Z158 20)⟩,⟨Z1168,(R (R Z5004 u76 76) u103 103),Z1168,Z1168⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6132,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3136 63),(R Z6916 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z463,Z4320,Z463,Z463⟩,⟨(R u20 Z1399 20),(R Z5173 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2527 113),Z6455,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3262 127),Z7101,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z710,(R Z4654 u106 106),Z710,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5656 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2732 113),(R Z6676 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3578,(R Z7226 u82 82),Z3578,Z3578⟩⟩,⟨⟨Z962,(R Z4836 u72 72),Z962,Z962⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5867 u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2979,Z6791,Z2979,Z2979⟩,⟨Z3816,Z7394,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7573 u44 44),(R u65 Z23 65)⟩,⟨Z1031,(R (R Z4894 u72 72) u112 112),Z1031,Z1031⟩,⟨Z2084,Z5996,Z2084,Z2084⟩,⟨(R u127 Z3045 127),(R (R Z6834 u44 44) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4106 u76 76) u112 112),Z7735,(R Z270 u38 38)⟩,⟨Z1287,(R (R Z5043 u76 76) u112 112),Z1287,Z1287⟩,⟨Z2347,(R Z6195 u82 82),Z2347,Z2347⟩,⟨Z3195,(R Z6991 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z550 79),Z4450,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5365 u103 103),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2548 49),(R Z6528 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,Z7131,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),(R Z4716 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5732 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2797,Z6719,Z2797,Z2797⟩,⟨Z3641,(R Z7254 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3974 u72 72) u76 76),Z7631,(R u1 Z40 1)⟩,⟨Z1076,(R Z4937 u76 76),Z1076,Z1076⟩,⟨Z2135,(R Z6035 u82 82),Z2135,Z2135⟩,⟨Z3093,(R Z6874 u44 44),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z315 15),Z4146,Z7793,(R u15 Z315 15)⟩,⟨(R u26 Z1304 26),Z5083,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u102 Z2382 102),Z6236,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3228 u94 94),(R Z7043 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4510,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1501 26),(R Z5409 u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2622 113),Z6571,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,Z7168,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4746 u72 72) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1817 u103 103),Z5752,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2881 u24 24),Z6746,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3703,(R Z7292 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4024 u72 72) u106 106),Z7661,(R u65 Z115 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4964 u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2203,Z6092,Z2203,Z2203⟩,⟨Z3115,Z6897,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z424 1),Z4266,Z7850,(R u1 Z424 1)⟩,⟨Z1381,Z5143,Z1381,Z1381⟩,⟨(R Z2478 u40 40),Z6344,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3250 127),Z7067,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,Z4548,Z689,Z689⟩,⟨(R u26 Z1517 26),(R Z5493 u106 106),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u100 Z2687 100),Z6620,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3524,(R Z7190 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4792 u72 72) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R (R Z5844 u106 106) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2952 113),Z6767,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3761,(R Z7350 u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4070 u76 76),(R (R Z7692 u44 44) u94 94),(R u1 Z201 1)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R (R Z5008 u76 76) u112 112),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2303,Z6140,Z2303,Z2303⟩,⟨Z3149,Z6929,Z3149,Z3149⟩⟩,⟨⟨(R u26 Z473 26),(R Z4344 u106 106),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1404,(R Z5177 u106 106),Z1404,Z1404⟩,⟨(R u113 Z2531 113),(R Z6474 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),Z7106,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z719,(R (R Z4660 u106 106) u112 112),Z719,Z719⟩,⟨Z1629,(R (R Z5683 u103 103) u112 112),Z1629,Z1629⟩,⟨(R u113 Z2743 113),(R Z6684 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,(R (R Z7233 u44 44) u82 82),Z3593,Z3593⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4846 u72 72) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1958 102),Z5942,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2986,Z6815,Z2986,Z2986⟩,⟨Z3827,(R Z7412 u94 94),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R (R Z7583 u44 44) u94 94),(R u65 Z27 65)⟩,⟨Z1046,(R Z4905 u76 76),Z1046,Z1046⟩,⟨Z2095,(R Z6011 u44 44),Z2095,Z2095⟩,⟨(R u127 Z3056 127),(R Z6838 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z281,(R Z4114 u76 76),Z7755,Z281⟩,⟨(R u26 Z1292 26),(R (R Z5048 u76 76) u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2352,(R Z6203 u82 82),Z2352,Z2352⟩,⟨Z3199,Z7026,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z557 79),(R Z4458 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1456,Z5371,Z1456,Z1456⟩,⟨(R u113 Z2568 113),Z6539,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3326,Z7136,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z746 79),(R Z4726 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1737 u38 38),(R Z5736 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2806,Z6728,Z2806,Z2806⟩,⟨Z3661,(R (R Z7278 u44 44) u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3988 u72 72),(R (R Z7638 u44 44) u94 94),(R u1 Z44 1)⟩,⟨Z1084,(R (R Z4945 u76 76) u106 106),Z1084,Z1084⟩,⟨Z2144,(R Z6060 u94 94),Z2144,Z2144⟩,⟨(R Z3097 u44 44),Z6878,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4164 u106 106),Z7814,(R u79 Z343 79)⟩,⟨(R u26 Z1308 26),(R Z5095 u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6255,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3234 63),(R Z7050 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4523 u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1505 26),(R Z5414 u112 112),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2634 113),Z6587,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,Z7172,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4750 u72 72) u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6751 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3719,(R Z7321 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4034 u72 72) u112 112),(R Z7673 u44 44),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R (R Z4988 u76 76) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2218,(R Z6104 u82 82),Z2218,Z2218⟩,⟨Z3119,(R Z6902 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z440 65),Z4296,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z5147,Z1390,Z1390⟩,⟨(R u49 Z2511 49),Z6412,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),Z7074,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,(R Z4632 u103 103),Z694,Z694⟩,⟨Z1524,(R Z5632 u106 106),Z1524,Z1524⟩,⟨(R u49 Z2706 49),Z6628,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R Z7199 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R (R Z4796 u72 72) u120 120),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R Z1893 u38 38),(R (R Z5849 u106 106) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2958 113),Z6775,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3765,Z7359,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4077 u76 76),(R Z7720 u94 94),(R u65 Z225 65)⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R (R Z5029 u76 76) u103 103) u106 106),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨Z2316,Z6155,Z2316,Z2316⟩,⟨(R u127 Z3154 127),(R Z6941 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z481,(R Z4354 u112 112),Z481,Z481⟩,⟨(R u26 (R u20 Z1408 20) 26),(R (R Z5187 u112 112) u120 120),(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨(R u113 Z2535 113),Z6492,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3270 63),(R Z7113 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4676,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u88 Z1650 88),(R Z5692 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2755,Z6695,Z2755,Z2755⟩,⟨Z3613,(R Z7237 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u20 Z973 20),(R Z4853 u72 72),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5963 u82 82),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z3013 u90 90),Z6819,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3832,Z7431,Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R Z7442 u94 94),(R u1 Z8 1)⟩,⟨(R u20 Z984 20),(R Z4858 u72 72),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u102 Z1975 102),Z5984,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3018,Z6826,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4094 u76 76) u106 106),(R (R Z7726 u44 44) u94 94),(R u65 Z239 65)⟩,⟨Z1247,(R (R Z5036 u76 76) u106 106),Z1247,Z1247⟩,⟨Z2328,Z6168,Z2328,Z2328⟩,⟨(R u127 Z3166 127),Z6973,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4364,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1413,Z5346,Z1413,Z1413⟩,⟨(R u113 Z2540 113),(R Z6512 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3291 127),(R Z7118 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4696 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5706 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2777 u38 38),Z6707,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3618,(R (R Z7244 u82 82) u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,Z7594,(R u65 Z32 65)⟩,⟨Z1058,(R (R Z4914 u76 76) u106 106),Z1058,Z1058⟩,⟨Z2108,Z6023,Z2108,Z2108⟩,⟨Z3068,Z6847,Z3068,Z3068⟩⟩,⟨⟨(R u102 Z292 102),Z4130,(R Z7762 u44 44),(R u102 Z292 102)⟩,⟨(R u26 Z1297 26),(R (R Z5053 u76 76) u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2361,(R Z6219 u82 82),Z2361,Z2361⟩,⟨Z3214,Z7033,Z3214,Z3214⟩⟩,⟨⟨(R Z588 u44 44),(R Z4488 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1492,(R (R Z5399 u106 106) u112 112),Z1492,Z1492⟩,⟨(R Z2593 u82 82),Z6555,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3392,Z7160,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4736 u72 72) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1783,Z5745,Z1783,Z1783⟩,⟨(R u63 Z2820 63),Z6735,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3670,(R (R Z7285 u44 44) u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4004 u72 72),Z7646,(R u65 Z68 65)⟩,⟨Z1095,(R Z4951 u76 76),Z1095,Z1095⟩,⟨Z2155,Z6071,Z2155,Z2155⟩,⟨Z3107,(R Z6884 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4176 u112 112),Z7838,(R (R Z377 u24 24) u40 40)⟩,⟨Z1364,(R Z5131 u106 106),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6276 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7057 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4538 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z5462,Z1510,Z1510⟩,⟨Z2652,Z6599,Z2652,Z2652⟩,⟨Z3463,(R Z7178 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z4761 u72 72) u106 106),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5833 u103 103) u112 112),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u49 Z2929 49),(R (R Z6759 u44 44) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3742,Z7333,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z146,(R Z4046 u72 72),(R Z7680 u44 44),Z146⟩,⟨(R u88 Z1161 88),(R (R Z4998 u76 76) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2240,(R Z6127 u94 94),Z2240,Z2240⟩,⟨Z3124,(R Z6913 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),Z4310,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 (R u20 Z1396 20) 26),(R Z5170 u103 103),(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨(R u49 Z2524 49),Z6448,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z7095,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z704,(R Z4648 u103 103),Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5637 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2724,Z6668,Z2724,Z2724⟩,⟨Z3569,(R (R Z7222 u44 44) u82 82),Z3569,Z3569⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4810 u72 72) u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1923 u103 103),(R (R Z5863 u112 112) u120 120),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u26 Z2972 26),(R Z6782 u94 94),(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3808,(R Z7389 u44 44),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3869,Z7485,(R u65 Z20 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R (R Z4885 u72 72) u106 106) u112 112),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R Z2001 u40 40),Z5991,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3025 63),(R Z6830 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z259,(R Z4100 u76 76),(R Z7730 u94 94),Z259⟩,⟨(R Z1283 u90 90),(R (R Z5040 u76 76) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2343,(R Z6188 u82 82),Z2343,Z2343⟩,⟨Z3189,(R (R Z6987 u44 44) u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z519 15),(R Z4440 u103 103),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5359 u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2545 49),(R Z6521 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,(R Z7125 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z736 15),Z4708,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5729 u103 103) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2788,(R Z6714 u82 82),Z2788,Z2788⟩,⟨Z3635,(R Z7251 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3950,(R Z7626 u44 44),(R u1 Z37 1)⟩,⟨Z1072,(R (R Z4918 u76 76) u120 120),Z1072,Z1072⟩,⟨(R Z2131 u106 106),Z6028,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3082,(R Z6869 u44 44),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z305 15),Z4142,Z7767,(R u15 Z305 15)⟩,⟨(R u26 Z1301 26),Z5076,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2370 u38 38),(R Z6228 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3225 u94 94),(R Z7040 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z618,(R Z4500 u112 112),Z618,Z618⟩,⟨(R Z1496 u94 94),(R Z5404 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2608 49),Z6563,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3399,(R Z7164 u44 44),Z3399,Z3399⟩⟩,⟨⟨Z758,(R (R (R Z4743 u72 72) u76 76) u103 103),Z758,Z758⟩,⟨(R Z1789 u36 36),(R Z5749 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6742,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3697,(R Z7289 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4008 u72 72),Z7651,(R u1 Z92 1)⟩,⟨(R u88 Z1106 88),(R (R Z4959 u76 76) u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2159 u44 44),(R Z6084 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3111,(R Z6890 u94 94),Z3111,Z3111⟩⟩,⟨⟨(R u1 Z411 1),Z4188,(R Z7845 u44 44),(R u1 Z411 1)⟩,⟨Z1371,Z5137,Z1371,Z1371⟩,⟨(R (R Z2475 u40 40) u44 44),Z6312,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),Z7064,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,Z4545,Z671,Z671⟩,⟨Z1514,(R (R Z5490 u106 106) u112 112),Z1514,Z1514⟩,⟨(R u20 Z2665 20),Z6615,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3515,(R Z7185 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4767 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5840 u106 106) u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2943 113),(R Z6763 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3758,(R Z7343 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4058 u76 76),Z7685,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1174,(R (R Z5005 u76 76) u106 106),Z1174,Z1174⟩,⟨Z2295,Z6135,Z2295,Z2295⟩,⟨(R u63 Z3137 63),(R Z6921 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u26 Z465 26),Z4322,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1401,(R (R Z5174 u106 106) u112 112),Z1401,Z1401⟩,⟨(R u113 Z2528 113),Z6456,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),(R Z7102 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z712,(R Z4656 u106 106),Z712,Z712⟩,⟨Z1606,(R Z5659 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2733 113),(R Z6679 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3579,(R (R Z7227 u82 82) u94 94),Z3579,Z3579⟩⟩,⟨⟨Z963,(R Z4838 u72 72),Z963,Z963⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5870 u112 112) u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u26 Z2981 26),Z6806,(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3817,Z7395,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,Z7575,(R u65 Z24 65)⟩,⟨Z1032,(R Z4897 u72 72),Z1032,Z1032⟩,⟨Z2087,Z5999,Z2087,Z2087⟩,⟨(R u127 Z3049 127),(R Z6835 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4108 u76 76) u112 112),Z7742,(R Z271 u38 38)⟩,⟨(R u26 Z1289 26),(R (R Z5044 u76 76) u120 120),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2348,(R Z6196 u82 82),Z2348,Z2348⟩,⟨Z3196,(R Z6996 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z551 79),Z4452,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5366 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2549 49),(R Z6531 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,(R Z7132 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z742 79),(R Z4718 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5733 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u102 Z2798 102),(R Z6720 u94 94),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3642,(R Z7255 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3976 u72 72) u76 76),(R Z7633 u94 94),(R u1 Z41 1)⟩,⟨Z1081,(R Z4939 u76 76),Z1081,Z1081⟩,⟨Z2141,(R Z6036 u82 82),Z2141,Z2141⟩,⟨(R Z3094 u44 44),(R Z6875 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z318 15),Z4148,Z7796,(R u15 Z318 15)⟩,⟨(R u26 Z1305 26),(R Z5084 u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u102 Z2383 102),Z6244,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3229 u94 94),(R Z7047 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z631 15),Z4512,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1502,Z5411,Z1502,Z1502⟩,⟨(R u113 Z2624 113),Z6572,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3436,Z7169,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5817 u103 103) u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6747,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3708,(R Z7296 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4028 u72 72),(R Z7662 u44 44),(R u65 Z116 65)⟩,⟨Z1129,(R Z4980 u76 76),Z1129,Z1129⟩,⟨(R Z2210 u44 44),Z6095,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3116,Z6898,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z426 1),(R Z4284 u103 103),Z7851,(R u1 Z426 1)⟩,⟨Z1382,(R Z5144 u112 112),Z1382,Z1382⟩,⟨(R (R Z2479 u40 40) u44 44),Z6404,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),Z7069,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,Z4552,Z690,Z690⟩,⟨(R u26 Z1518 26),(R Z5601 u106 106),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6623,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3525,(R (R Z7191 u82 82) u94 94),Z3525,Z3525⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z4793 u72 72),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1885,(R Z5846 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2953 113),(R Z6768 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3762,(R Z7351 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4072 u76 76),(R Z7694 u94 94),(R u1 Z212 1)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R Z5009 u76 76) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2304,Z6148,Z2304,Z2304⟩,⟨(R u127 Z3151 127),Z6931,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z474,Z4346,Z474,Z474⟩,⟨(R u26 (R u20 Z1405 20) 26),(R Z5179 u112 112),(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨(R u113 Z2532 113),(R Z6476 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),(R Z7107 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4664 u106 106) u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1630 u24 24),(R Z5686 u103 103),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2744 113),(R Z6688 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3595,(R Z7234 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R Z967 u84 84),(R Z4848 u72 72),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1960 102),Z5955,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2992,Z6816,Z2992,Z2992⟩,⟨Z3829,Z7420,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7584 u94 94),(R u65 Z28 65)⟩,⟨Z1048,(R Z4906 u76 76),Z1048,Z1048⟩,⟨Z2096,(R Z6012 u44 44),Z2096,Z2096⟩,⟨(R u127 Z3057 127),Z6842,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4116 u76 76),Z7756,(R u102 Z282 102)⟩,⟨(R u26 Z1293 26),(R Z5049 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2354,(R Z6204 u82 82),Z2354,Z2354⟩,⟨Z3200,(R Z7027 u44 44),Z3200,Z3200⟩⟩,⟨⟨(R Z562 u76 76),(R Z4460 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1470,(R (R Z5393 u103 103) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2569 113),Z6540,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,(R Z7147 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z747 79),(R Z4728 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5737 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u63 Z2808 63),Z6729,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3663,(R Z7279 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3990 u72 72),(R Z7639 u94 94),(R u1 Z45 1)⟩,⟨Z1085,(R Z4947 u76 76),Z1085,Z1085⟩,⟨Z2145,Z6063,Z2145,Z2145⟩,⟨Z3099,Z6880,Z3099,Z3099⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4168,Z7817,(R (R Z349 u72 72) u103 103)⟩,⟨(R u26 Z1309 26),Z5100,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2401,Z6256,Z2401,Z2401⟩,⟨(R u63 Z3235 63),(R Z7051 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4524 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1506 26),(R Z5415 u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2635 113),Z6588,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,(R Z7173 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z766 15),(R Z4752 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1852 100),(R (R Z5822 u103 103) u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2912,(R Z6752 u82 82),Z2912,Z2912⟩,⟨Z3722,Z7324,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4036 u72 72) u112 112),Z7674,(R u65 Z128 65)⟩,⟨Z1155,(R Z4989 u76 76),Z1155,Z1155⟩,⟨Z2219,Z6108,Z2219,Z2219⟩,⟨Z3120,(R Z6905 u82 82),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z441 65),(R Z4298 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R (R Z5165 u103 103) u106 106),Z1392,Z1392⟩,⟨(R u49 Z2514 49),Z6420,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z7077 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z695,(R (R Z4634 u103 103) u112 112),Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5633 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2707 49),(R Z6655 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,(R Z7200 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z4797 u72 72),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1894 u38 38),(R (R Z5850 u106 106) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2961,Z6776,Z2961,Z2961⟩,⟨Z3769,Z7361,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4079 u76 76),(R Z7722 u94 94),(R u65 Z226 65)⟩,⟨Z1235,(R (R Z5030 u76 76) u103 103),Z1235,Z1235⟩,⟨Z2317,Z6156,Z2317,Z2317⟩,⟨(R u127 Z3162 127),Z6944,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4356 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 (R u20 Z1409 20) 26),(R Z5188 u112 112),(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨(R u113 Z2536 113),(R Z6495 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),Z7114,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4680 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1655 u94 94),(R Z5694 u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2764,Z6699,Z2764,Z2764⟩,⟨Z3614,(R (R Z7238 u82 82) u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u20 Z974 20),(R Z4854 u72 72),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5964 u82 82),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6821,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3847,Z7432,Z3847,Z3847⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28075 ok28075)
