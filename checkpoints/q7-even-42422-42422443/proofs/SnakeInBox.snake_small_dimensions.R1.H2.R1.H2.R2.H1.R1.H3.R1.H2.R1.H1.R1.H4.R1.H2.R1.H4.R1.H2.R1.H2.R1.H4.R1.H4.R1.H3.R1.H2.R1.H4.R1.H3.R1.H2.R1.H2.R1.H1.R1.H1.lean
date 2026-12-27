import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s36091 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445859000902036996286) (lf 129755928952906) (lf 57349)) (node (lf 10805813393) (lf 1116982328255512604) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489772093634) (lf 8043744272225569259548) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911047) (lf 1062942977796333610) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960357789828) (lf 3424553) (lf 990895278289256508) (lf 109960357789828)) (node (lf 11745452199) (lf 1135030264486920288) (lf 11745452199) (lf 11745452199)) (node (lf 12322920488879339913230) (lf 8264979113515059462196) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211051) (lf 7305541231908302716936) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187983) (lf 3211609) (lf 1187983) (lf 1187983)) (node (lf 1098981675319574676) (lf 131951865233436) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116164807) (lf 8265123239698251857992) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 8707529812508821061644) (lf 16980549875) (lf 16980549875))) (node (node (lf 8043618171440365453450) (lf 100066497421366) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 117661569302606) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 1004400583371014164) (lf 778327) (lf 778327)) (node (lf 16846315739) (lf 107763280150566) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1204359) (lf 17249018081) (lf 828753596807315494) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 837768497676632116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101532535098123534404) (lf 98960341893160) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136905372803303) (lf 1062952873400983612) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624500363) (lf 3424565) (lf 8707908145663846449220) (lf 13624500363)) (node (lf 63225475784723) (lf 136349106503696) (lf 63225475784723) (lf 63225475784723)) (node (lf 1974473) (lf 7600959378354602573878) (lf 1974473) (lf 1974473)) (node (lf 70926084186217) (lf 115457848393736) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161191059) (lf 3473761) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 11677466670) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 8855419057754612645974) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147447) (lf 6936741460621285212172) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386186389) (lf 1008895936393117712) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091037) (lf 138553498501216) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 1062972117538930708) (lf 843877) (lf 843877)) (node (lf 68726792364093) (lf 127554758180906) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 7231970454783723536440) (lf 10000343173)) (node (lf 1333122668064743462) (lf 1080966176089964602) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 50033081278475) (lf 136347495432232) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742763) (lf 122608834773062) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940485) (lf 3178821) (lf 1062977062656868440) (lf 9731940485)) (node (lf 8929061901273753084066) (lf 8264952072126085890064) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14698602707) (lf 8265123232001670463546) (lf 14698602707) (lf 14698602707)) (node (lf 1990771) (lf 7231970428395444469768) (lf 1990771) (lf 1990771))) (node (node (lf 10537312403) (lf 3342701) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023605) (lf 131953475846196) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029609626) (lf 12818907144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926621122649) (lf 8707754992490189996044) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 8117414157133615939724) (lf 548928) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 9297942725255005323292) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 14966882372) (lf 1892547) (lf 1892547)) (node (lf 139104664527037) (lf 111063023042616) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355835527) (lf 3293461) (lf 1044936275599753272) (lf 13355835527)) (node (lf 1548459) (lf 981897981551394894) (lf 1548459) (lf 1548459)) (node (lf 15906611403) (lf 1135026961187029032) (lf 15906611403) (lf 15906611403)) (node (lf 1639371844329750628) (lf 1062964968028889170) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5301985295) (lf 3244363) (lf 5301985295) (lf 5301985295)) (node (lf 11363716799950966136882) (lf 8265105194513416765456) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443285653) (lf 1135024762163740736) (lf 16443285653) (lf 16443285653)) (node (lf 16846315699) (lf 9002902895471056437256) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 138550948364346) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353243) (lf 666609717040283660) (lf 16980353243) (lf 16980353243)) (node (lf 1153058410315284712) (lf 127553281785876) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1269903) (lf 16912769148) (lf 1269903) (lf 1269903)) (node (lf 1613957) (lf 981870486714056732) (lf 1613957) (lf 1613957)) (node (lf 15638241477) (lf 15570821224) (lf 15638241477) (lf 15638241477)) (node (lf 115457138689183988937637950) (lf 108864805060676) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 548869) (lf 8658067553) (lf 14764703832) (lf 548869)) (node (lf 1335331) (lf 4295295011) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 8855446047466539712540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 1004411580500721714) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3260715) (lf 8560280145480326545468) (lf 1006739467)) (node (lf 16040452263) (lf 9664004112) (lf 16040452263) (lf 16040452263)) (node (lf 13893165199) (lf 981883680853590068) (lf 13893165199) (lf 13893165199)) (node (lf 7449927727) (lf 8707493781512778776584) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187977) (lf 3359067) (lf 1187977) (lf 1187977)) (node (lf 30239992635415) (lf 12080021544) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 9150593976835685220424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980582645) (lf 103363488743436) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888187405) (lf 13087408144) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221977629) (lf 136353267253326) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827031) (lf 891794096455729172) (lf 1827031) (lf 1827031)) (node (lf 16846119099) (lf 11140792358) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335435) (lf 3219847) (lf 1044926379995103270) (lf 1335435)) (node (lf 127005338427527) (lf 1135006073083625524) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490512069) (lf 900819985864507432) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 1004418178778546244) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 15944059559941) (lf 3359035) (lf 1044943972181147718) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 6862891436130552741904) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1974417) (lf 8855446061760190873654) (lf 1974417) (lf 1974417)) (node (lf 1657395039200723048) (lf 129751499767816) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161240211) (lf 3162467) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 123156980039726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 9298167937122211463254) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130803) (lf 7453313345080875483148) (lf 16712130803) (lf 16712130803))) (node (node (lf 88521223348365) (lf 13087506460) (lf 88521223348365) (lf 88521223348365)) (node (lf 516151) (lf 810733698323644444) (lf 516151) (lf 516151)) (node (lf 876647) (lf 12819185706) (lf 876647) (lf 876647)) (node (lf 114852675792886373586534460) (lf 103366038880306) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 882786900221427845) (lf 3244301) (lf 8117414170323392626744) (lf 882786900221427845)) (node (lf 1400875) (lf 109962102112320) (lf 1400875) (lf 1400875)) (node (lf 12175328519691862294538) (lf 981894675969933352) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726059) (lf 1062958370959122502) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537246853) (lf 3293509) (lf 9003056064037875679324) (lf 10537246853)) (node (lf 1482805) (lf 9297996761853464100880) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 927851479636181056) (lf 14698569875) (lf 14698569875)) (node (lf 7986896979) (lf 8560136001704948105224) (lf 7986896979) (lf 7986896979))) (node (node (lf 12147990677) (lf 3441009) (lf 12147990677) (lf 12147990677)) (node (lf 12416630964) (lf 12214337590) (lf 12416630964) (lf 12416630964)) (node (lf 53332555816989) (lf 882780300131205128) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926621024345) (lf 8707854071681992327180) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 270351) (lf 13423370312) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 7896017197248293535772) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 13557555274) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345000124) (lf 127555697705016) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7305658333200028598407) (lf 3473693) (lf 8707908139066776682552) (lf 7305658333200028598407)) (node (lf 15906349227) (lf 1135020368882270286) (lf 15906349227) (lf 15906349227)) (node (lf 1613965) (lf 7379535394676855488558) (lf 1613965) (lf 1613965)) (node (lf 139104396091627) (lf 122610311200856) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892706443) (lf 3359055) (lf 13892706443) (lf 13892706443)) (node (lf 101716973740181) (lf 9150593946049359642640) (lf 101716973740181) (lf 101716973740181)) (node (lf 134154513055892) (lf 1080987063388209216) (lf 134154513055892) (lf 134154513055892)) (node (lf 68727329415221) (lf 990866690986934280) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 6107144219) (lf 3375485) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 14630469696) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980386013) (lf 882782499154460684) (lf 16980386013) (lf 16980386013)) (node (lf 1153058410315186360) (lf 6936804515414115024916) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1564823) (lf 819744752848519196) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 1134992876326354972) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 15838576735) (lf 1892455) (lf 1892455)) (node (lf 2105567) (lf 120959433146436) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 286739) (lf 8658034753) (lf 127558113624156) (lf 286739)) (node (lf 1368227) (lf 113260637044776) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 9298239962830412316700) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227497) (lf 1004423675128807474) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5033517067) (lf 3457327) (lf 8707755023276515573828) (lf 5033517067)) (node (lf 1974447) (lf 102264245534736) (lf 1974447) (lf 1974447)) (node (lf 1843407) (lf 8043681235024925491252) (lf 1843407) (lf 1843407)) (node (lf 16040943823) (lf 8707529810309797806088) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 3539291) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 13422362664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 8265105228598277226574) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114357) (lf 9395961868) (lf 16712114357) (lf 16712114357))) (node (node (lf 51131384569869) (lf 819744752043212816) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685107381) (lf 136353804124246) (lf 12685107381) (lf 12685107381)) (node (lf 53332555800609) (lf 945837291984273428) (lf 53332555800609) (lf 53332555800609)) (node (lf 68727732084829) (lf 134151559610406) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1089541) (lf 3293443) (lf 828755795830571050) (lf 1089541)) (node (lf 1035923583015338118) (lf 981884785264377910) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512009) (lf 927843783054671912) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664621465828) (lf 990899676537126980) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1206980094371930122) (lf 3350935) (lf 9003002008747719229510) (lf 1206980094371930122)) (node (lf 100617462112403) (lf 9150287701274697891856) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728595) (lf 1080966172667019322) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 8117333079141820743688) (lf 16175194345) (lf 16175194345))) (node (node (lf 29139004465171) (lf 3309923) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 100067638165556) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 9150666047623862812768) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880279) (lf 7453331359479384997900) (lf 16577880279) (lf 16577880279))) (node (node (lf 121508719763613) (lf 12080930868) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 927827290380107804) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 14966734898) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067049149) (lf 11946098738) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4764803079) (lf 3375377) (lf 882806687940509752) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 131952334995520) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893197963) (lf 1135017065582231592) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 990902975072010314) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3227975) (lf 1171471) (lf 1171471)) (node (lf 33538661834773) (lf 981863889644290064) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443482323) (lf 1080973869248479296) (lf 16443482323) (lf 16443482323)) (node (lf 7718199347) (lf 8117450172732132589576) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838659603) (lf 3539313) (lf 5838659603) (lf 5838659603)) (node (lf 16644513972) (lf 123157516910646) (lf 16644513972) (lf 16644513972)) (node (lf 1567305453124927516) (lf 909801897895477256) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 113643749955258445145505848) (lf 97866467393556) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 778255) (lf 14362894422) (lf 778255) (lf 778255)) (node (lf 1459205866317692932) (lf 7379535384781250838556) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7315726437) (lf 14093639762) (lf 7315726437) (lf 7315726437)) (node (lf 1056891) (lf 108864268189756) (lf 1056891) (lf 1056891)))) (node (node (node (lf 40134925950981) (lf 3408159) (lf 8117450201319434911804) (lf 40134925950981)) (node (lf 15906349197) (lf 1008926176385433690) (lf 15906349197) (lf 15906349197)) (node (lf 15906611397) (lf 7600959373956556062766) (lf 15906611397) (lf 15906611397)) (node (lf 1941739) (lf 134155384815704) (lf 1941739) (lf 1941739))) (node (node (lf 7600842263877932630150) (lf 3539279) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322573461) (lf 98966515908636) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106587207) (lf 1135043453861691456) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250681444) (lf 8560280116893024223240) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537361547) (lf 3539325) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 16912449600) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218653) (lf 122604942458892) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615723) (lf 8707754996888236507156) (lf 8389615723) (lf 8389615723))) (node (node (lf 8191210140627507527822) (lf 927831143905607708) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 8265042150715703230492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 16376389748) (lf 7047274535) (lf 7047274535)) (node (lf 2056415) (lf 13288276038) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1204357) (lf 17249050873) (lf 134155988795496) (lf 1204357)) (node (lf 30239724216359) (lf 138549404860456) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745221) (lf 900815587817930792) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 101161445818424) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 3277107) (lf 990899676335767620) (lf 11476787339)) (node (lf 1466419) (lf 117657408552976) (lf 1466419) (lf 1466419)) (node (lf 13893181585) (lf 8265123228703135580212) (lf 13893181585) (lf 13893181585)) (node (lf 16040714415) (lf 101164197019656) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570453523) (lf 3318163) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 15033172008) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549291054346977352) (lf 8855446074954330406990) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16443547829) (lf 134149814779916) (lf 16443547829) (lf 16443547829))) (node (node (lf 85837127663781805736280076) (lf 79169334018064) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 136354072559706) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450695200) (lf 990873288258060308) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889492573) (lf 107763548586026) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 8117450191423830261802) (lf 1409392645)) (node (lf 57728185999399) (lf 102265520652346) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012041) (lf 109955995140136) (lf 15638012041) (lf 15638012041)) (node (lf 1117024664621449416) (lf 1099000917779185732) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9731940491) (lf 3473729) (lf 8560280153176907939914) (lf 9731940491)) (node (lf 102816619585683) (lf 1008885487810969616) (lf 102816619585683) (lf 102816619585683)) (node (lf 12470512453668972421186) (lf 8855337977568157040698) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 17248952553) (lf 7305739390291907379208) (lf 17248952553) (lf 17248952553))) (node (node (lf 1243022085866012676) (lf 3178861) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 35737953558569) (lf 113261777895476) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407790235) (lf 122609640030271) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577650871) (lf 882782498684698636) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719730829) (lf 12483584058) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664705601568) (lf 1080949679992406044) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876163) (lf 12617244732) (lf 1876163) (lf 1876163)) (node (lf 141304224653533) (lf 134152364916786) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10134560903) (lf 3522833) (lf 8560181064089500958776) (lf 10134560903)) (node (lf 12550758539) (lf 1080973872671359048) (lf 12550758539) (lf 12550758539)) (node (lf 1663173) (lf 1008923970718318632) (lf 1663173) (lf 1663173)) (node (lf 68727060930667) (lf 122609640079442) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301739535) (lf 3424585) (lf 5301739535) (lf 5301739535)) (node (lf 64325524332597) (lf 1134986279256588304) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443400341) (lf 981897974504865856) (lf 16443400341) (lf 16443400341)) (node (lf 16443662515) (lf 891787498916200456) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 3277173) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 12482773050) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977949) (lf 122604674023432) (lf 123709890977949) (lf 123709890977949)) (node (lf 141303956283625) (lf 108861583835156) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1319055) (lf 16107462768) (lf 1319055) (lf 1319055)) (node (lf 1646789) (lf 9297996768450533867548) (lf 1646789) (lf 1646789)) (node (lf 7315693637) (lf 1826904) (lf 7315693637) (lf 7315693637)) (node (lf 1007679) (lf 120958896275516) (lf 1007679) (lf 1007679)))) (node (node (node (lf 9740205152082650513412) (lf 3162407) (lf 909830484728037436) (lf 9740205152082650513412)) (node (lf 61026049810471) (lf 1080987066810892384) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556295) (lf 8855446057362144362542) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484325) (lf 5460866824533992112136) (lf 16980484325) (lf 16980484325))) (node (node (lf 1224988445433233416) (lf 3277139) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702859460757) (lf 109961632350236) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426781003847) (lf 8043744296414825070664) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936103172250566708) (lf 9003056017858387312648) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14698111123) (lf 3473791) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 123158724870216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353181) (lf 9932890132) (lf 16980353181) (lf 16980353181)) (node (lf 16980599027) (lf 93469628776486) (lf 16980599027) (lf 16980599027))) (node (node (lf 6509830173) (lf 981891931620196380) (lf 6509830173) (lf 6509830173)) (node (lf 118210990497927) (lf 7896134290838605381660) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 91265841168422) (lf 16040927463) (lf 16040927463)) (node (lf 2023615) (lf 134153707094086) (lf 2023615) (lf 2023615)))))) (node (node (node (node (node (lf 90117) (lf 2105473) (lf 134153975529546) (lf 90117)) (node (lf 15100813469) (lf 1134996726765027356) (lf 15100813469) (lf 15100813469)) (node (lf 7896134315035445444742) (lf 8265105201110486532124) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911015) (lf 1099000916034355242) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960827576454) (lf 3162411) (lf 1044938474623008828) (lf 109960827576454)) (node (lf 11745452175) (lf 1117024659922944112) (lf 11745452175) (lf 11745452175)) (node (lf 13893198023) (lf 9297996781644673400884) (lf 13893198023) (lf 13893198023)) (node (lf 7584211047) (lf 630578720528236552) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940489) (lf 3227993) (lf 9731940489) (lf 9731940489)) (node (lf 1098981675520925844) (lf 136349911810076) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 118211661586583) (lf 9150566955237920948296) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 91268860657676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286173) (lf 102265520676922) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 119860592590926) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 1004406080929234964) (lf 778319) (lf 778319)) (node (lf 16846315707) (lf 108862791794726) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335431) (lf 1157563659344281824) (lf 7453331373773036159014) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 98966985769012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460469257547055112) (lf 963869282075574312) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132506789404873) (lf 1004411581708681284) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7453250302387237781643) (lf 3408183) (lf 9003056050843736145988) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 138548129792016) (lf 32439284424723) (lf 32439284424723)) (node (lf 1646737) (lf 8265042165009354391606) (lf 1646737) (lf 1646737)) (node (lf 13577380161132323242088) (lf 9127526408) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 3490145) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 109962840309806) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626206978131) (lf 9150566962934502342742) (lf 67626206978131) (lf 67626206978131)) (node (lf 7986896983) (lf 6936777489418304241676) (lf 7986896983) (lf 7986896983))) (node (node (lf 121506572230805) (lf 1116982327450206224) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135011022429913244) (lf 136355548954736) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 876645) (lf 1099000914557960212) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419772) (lf 129753781469226) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 7305757431078695960632) (lf 10000375941)) (node (lf 1333122667058085896) (lf 1116994973108994106) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 12175328519692063694914) (lf 138546787123240) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 990900776048754758) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537279629) (lf 3195205) (lf 1099005860212703320) (lf 10537279629)) (node (lf 8929043885775664726162) (lf 9297969740255699828752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 9298167921729048674362) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 7305757404690416893960) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925139) (lf 3285391) (lf 12147925139) (lf 12147925139)) (node (lf 66524279119913) (lf 136351522422836) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956382669815962) (lf 9127583752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528306077785) (lf 990868890010189836) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8117414155484147122316) (lf 1597504) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 6862999529118679597084) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 13289119814) (lf 1892515) (lf 1892515)) (node (lf 139104664395965) (lf 115461069619256) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208417415) (lf 3326229) (lf 1062950674377670712) (lf 11208417415)) (node (lf 1400973) (lf 1008919577168183374) (lf 1400973) (lf 1400973)) (node (lf 15906463885) (lf 1080987063388209192) (lf 15906463885) (lf 15906463885)) (node (lf 1639378441600868458) (lf 1098993770618060882) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731956875) (lf 3260747) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 8265123208911926280208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134155184259268) (lf 1008926169741606976) (lf 134155184259268) (lf 134155184259268)) (node (lf 16309182643) (lf 8117477194329896861704) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946378259) (lf 3539321) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648923) (lf 13422362688) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853149) (lf 12818939916) (lf 14832853149) (lf 14832853149)) (node (lf 9445854497302812360888) (lf 129752305074196) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1564827) (lf 16913031292) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 1008892084880932892) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 15570108511) (lf 16443613413) (lf 16443613413)) (node (lf 2105595) (lf 111063828348996) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 90119) (lf 8658067521) (lf 15570108504) (lf 90119)) (node (lf 319523) (lf 10939269160) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 9150593952646429409308) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1004418177570586674) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1812045835) (lf 3309867) (lf 8707854098070271393852) (lf 1812045835)) (node (lf 16040452239) (lf 95667175669776) (lf 16040452239) (lf 16040452239)) (node (lf 16040714383) (lf 1008905279020466228) (lf 16040714383) (lf 16040714383)) (node (lf 7449731119) (lf 81372987424776) (lf 7449731119) (lf 7449731119))) (node (node (lf 1319057) (lf 3391835) (lf 1319057) (lf 1319057)) (node (lf 65424633258023) (lf 12214255656) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553853078) (lf 9298167929425630068808) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028021) (lf 107761535320076) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 33537050976269) (lf 734172510832263184) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311925) (lf 119861129461846) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827023) (lf 1004411578487455764) (lf 1827023) (lf 1827023)) (node (lf 9298289549712696230074) (lf 120957419880486) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1335443) (lf 3227907) (lf 8707664936990316838954) (lf 1335443)) (node (lf 127005875298439) (lf 837769597188259894) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147973) (lf 1008906378532012072) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 107758045659199) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887580933094851559428) (lf 3391803) (lf 1062958370959065158) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 702640711002193936) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16175079625) (lf 900822184887844922) (lf 16175079625) (lf 16175079625)) (node (lf 1657395039200706664) (lf 134149546344456) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161436819) (lf 3195235) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 131953073193006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104575551798932480008470554) (lf 9298276023513268551766) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130791) (lf 828739303156154380) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914654638229) (lf 1335336) (lf 103914654638229) (lf 103914654638229)) (node (lf 516143) (lf 837755296490520604) (lf 516143) (lf 516143)) (node (lf 942183) (lf 11409285162) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 107764085456946) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1105927) (lf 3260685) (lf 8707709980683172020280) (lf 1105927)) (node (lf 10994520702000933650442) (lf 113260637044800) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99740291233317385788735498) (lf 1008916274136809512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 945866978798223434) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246853) (lf 3342661) (lf 9003074085033454960744) (lf 10537246853)) (node (lf 33538930286643) (lf 900799095143661584) (lf 33538930286643) (lf 33538930286643)) (node (lf 133605361377491) (lf 963880277192015936) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896947) (lf 9002857859474782650376) (lf 7986896947) (lf 7986896947))) (node (node (lf 12147925125) (lf 3457393) (lf 12147925125) (lf 12147925125)) (node (lf 136351858475188) (lf 109963377180726) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725718605853) (lf 1004410478170505224) (lf 68725718605853) (lf 68725718605853)) (node (lf 66527500640313) (lf 8707908114877520871436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 778273) (lf 13825761358) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 8264952078723155656732) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 13556768842) (lf 1990851) (lf 1990851)) (node (lf 9445872513899808129212) (lf 129754720993336) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1122313) (lf 3490077) (lf 9003074058645175894072) (lf 1122313)) (node (lf 1548429) (lf 1008923975214694486) (lf 1548429) (lf 1548429)) (node (lf 1941725) (lf 900815587818078254) (lf 1941725) (lf 1941725)) (node (lf 16175177963) (lf 127550328922200) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745222791) (lf 3440975) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025331) (lf 9298167898639304491024) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269451923604) (lf 1135030259721961536) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 68727597867109) (lf 1044909887320686600) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6107127827) (lf 3391869) (lf 6107127827) (lf 6107127827)) (node (lf 138001260109995) (lf 15033172032) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101304989) (lf 909804096918732812) (lf 15101304989) (lf 15101304989)) (node (lf 1153058410180968632) (lf 8117396136133673811988) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1826967) (lf 837759151358033948) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768226848834) (lf 7600959364060951412764) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449944167) (lf 15839518828) (lf 7449944167) (lf 7449944167)) (node (lf 2105535) (lf 127556503011396) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8657969249) (lf 129757136912476) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 119857706909736) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 9298275991627431346204) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731139051561) (lf 1099000916571226162) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9597722763) (lf 3506479) (lf 909834882774548548) (lf 9597722763)) (node (lf 16174669969) (lf 9664200720) (lf 16174669969) (lf 16174669969)) (node (lf 1974479) (lf 8265042163909842763828) (lf 1974479) (lf 1974479)) (node (lf 16040943791) (lf 91268592222216) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 3178845) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 13825065000) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882121) (lf 8855401038958056620110) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980549861) (lf 120955675049996) (lf 16980549861) (lf 16980549861))) (node (node (lf 85835946946058649289785356) (lf 837759150552727568) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021045) (lf 138552827412566) (lf 139100906021045) (lf 139100906021045)) (node (lf 12987084341976450695256) (lf 1004418175557320724) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68727732019293) (lf 97867943788586) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 872488965) (lf 3318163) (lf 7453331375972059414570) (lf 872488965)) (node (lf 1035927981061849222) (lf 1008906383028650038) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 963872580610506792) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 1004423676336767044) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1206980094170578948) (lf 3375425) (lf 8707908146763358076998) (lf 1206980094170578948)) (node (lf 133602945179827) (lf 9297861653864642740240) (lf 133602945179827) (lf 133602945179827)) (node (lf 63228026216531) (lf 1116994970222854202) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974511) (lf 8117369107938839773192) (lf 1974511) (lf 1974511))) (node (node (lf 29139004465157) (lf 3342691) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953558581) (lf 102266661453876) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139083) (lf 9298240000213807661152) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577880247) (lf 7748479264659274694668) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914386137229) (lf 13087703092) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806208975238779568160) (lf 963856087935942684) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892581) (lf 12819300408) (lf 1892581) (lf 1892581)) (node (lf 141304224719085) (lf 120958225186866) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4764852231) (lf 3408145) (lf 8560172056890246201400) (lf 4764852231)) (node (lf 12550791339) (lf 136350381572160) (lf 12550791339) (lf 12550791339)) (node (lf 15772377291) (lf 1008919572671741992) (lf 15772377291) (lf 15772377291)) (node (lf 15772246187) (lf 1004423676739420234) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973579) (lf 3260743) (lf 1140973579) (lf 1140973579)) (node (lf 64325524299827) (lf 1008885487811166224) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832787605) (lf 1117002666804314176) (lf 14832787605) (lf 14832787605)) (node (lf 16577896691) (lf 8560172030501967134728) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659591) (lf 3178869) (lf 5838659591) (lf 5838659591)) (node (lf 1531963) (lf 131953610063926) (lf 1531963) (lf 1531963)) (node (lf 1567320846287716380) (lf 1004413776705437704) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 136905775554793) (lf 101165002326036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86441664369572614215221262) (lf 14631329882) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940559313576148996) (lf 7600896313666168111132) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 14966997074) (lf 7852597349) (lf 7852597349)) (node (lf 1056879) (lf 111063291478076) (lf 1056879) (lf 1056879)))) (node (node (node (lf 40134926016521) (lf 3473695) (lf 8560172059089269456956) (lf 40134926016521)) (node (lf 129754989936780) (lf 1117012562409111587) (lf 129754989936780) (lf 129754989936780)) (node (lf 15906611341) (lf 8265042160611307880494) (lf 15906611341) (lf 15906611341)) (node (lf 16980517101) (lf 1062970465587028060) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 3162451) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 100066027552796) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587159) (lf 7896134315027861192776) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936103172250681396) (lf 8707854069482969071624) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12550643867) (lf 3359103) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 113263120072776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2072797) (lf 990868890211549196) (lf 2072797) (lf 2072797)) (node (lf 8389615707) (lf 8707773011286746021908) (lf 8389615707) (lf 8389615707))) (node (node (lf 1318945) (lf 927848736091652124) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 8855337961075482624028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927751) (lf 882796792805621798) (lf 7449927751) (lf 7449927751)) (node (lf 2056383) (lf 120959567364166) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1335429) (lf 17249050865) (lf 134156257230956) (lf 1335429)) (node (lf 25841275035655) (lf 900827139535339566) (lf 25841275035655) (lf 25841275035655)) (node (lf 48933166948361) (lf 1008901980485435432) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500509225) (lf 1044940129259290680) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624270987) (lf 3309875) (lf 1044942872669519940) (lf 13624270987)) (node (lf 32439284441139) (lf 119856431841296) (lf 32439284441139) (lf 32439284441139)) (node (lf 16175079631) (lf 9298167918430513791028) (lf 16175079631) (lf 16175079631)) (node (lf 8855513644349823500462) (lf 103363220307976) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 3375457) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 16107044904) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248486510664) (lf 9150593980134220103758) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 9298276040563618513076) (lf 6936723446222775697420) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85837127663780156267462668) (lf 927831143100301328) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 138553095848026) (lf 12685058205) (lf 12685058205)) (node (lf 12987084341976450662432) (lf 1004423673115541524) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 68727329366109) (lf 108863060230186) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630618117) (lf 3211529) (lf 9003074050948594499626) (lf 4630618117)) (node (lf 57727112241161) (lf 927843788759089210) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044945627757707400) (lf 113254932676648) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925227) (lf 1004413780866187334) (lf 1925227) (lf 1925227))) (node (node (lf 10537246859) (lf 3506497) (lf 8707854110164899299410) (lf 10537246859)) (node (lf 133603213631667) (lf 1134986279256391696) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470404365078690807826) (lf 9298059835337991585850) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17248952553) (lf 828737104132898824) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182836931262867980292) (lf 3244397) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 117659824472116) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 14965997631) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9150697582724241866934) (lf 8117450174931155845132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6936696433977169445004) (lf 13087752250) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705568800) (lf 1116978477548240924) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876131) (lf 14966816828) (lf 1876131) (lf 1876131)) (node (lf 141304224653501) (lf 103366441533496) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208302727) (lf 3178773) (lf 909828285704781880) (lf 11208302727)) (node (lf 15772115115) (lf 1117002669690388552) (lf 15772115115) (lf 15772115115)) (node (lf 1810635) (lf 1117010363385823272) (lf 1810635) (lf 1810635)) (node (lf 68727060930661) (lf 990907373118521426) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301723147) (lf 3457353) (lf 5301723147) (lf 5301723147)) (node (lf 64325255864341) (lf 8043681215233716191248) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443482309) (lf 1080977167783411776) (lf 16443482309) (lf 16443482309)) (node (lf 16577880275) (lf 8117459179931387346952) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 3309941) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949035) (lf 109963645616186) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810651) (lf 990866690986729480) (lf 1810651) (lf 1810651)) (node (lf 141303956283577) (lf 111060607123476) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1564833) (lf 16107724912) (lf 1564833) (lf 1564833)) (node (lf 15369576645) (lf 900805692213428252) (lf 15369576645) (lf 15369576645)) (node (lf 7852564549) (lf 14765514844) (lf 7852564549) (lf 7852564549)) (node (lf 974959) (lf 127555966140476) (lf 974959) (lf 974959)))) (node (node (node (lf 79174032212100) (lf 3211559) (lf 8707773033276978577468) (lf 79174032212100)) (node (lf 11142328850567594852390) (lf 1117015860944044067) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 43435743043599) (lf 9298167915131978907694) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941733) (lf 76974940848136) (lf 1941733) (lf 1941733))) (node (node (lf 1224996691971784716) (lf 3293523) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 846777897163571348) (lf 117658213859356) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 47834326425623) (lf 8265105225299742343240) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028083) (lf 81373255860236) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550627467) (lf 3506559) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 131954818023496) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 14966489108) (lf 1826911) (lf 1826911)) (node (lf 16980599019) (lf 97867675353126) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362346513) (lf 1008895937198424092) (lf 4362346513) (lf 4362346513)) (node (lf 127007083520135) (lf 8043708243428550230044) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577798375) (lf 122606687289382) (lf 16577798375) (lf 16577798375)) (node (lf 1958111) (lf 13556711498) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 155653) (lf 8658067577) (lf 14093582418) (lf 155653)) (node (lf 15100813457) (lf 1135014318951071772) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 9298122869240100470812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 882803389875388466) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960827576452) (lf 3195179) (lf 1062952873400926268) (lf 109960827576452)) (node (lf 16040452267) (lf 1135039058432458864) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 900818886352961588) (lf 16040714443) (lf 16040714443)) (node (lf 7584211023) (lf 8117197971152999383048) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940489) (lf 3277145) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 138548935098396) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 9298140907827865796680) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662517) (lf 97865930522636) (lf 16443662517) (lf 16443662517))) (node (node (lf 15944730714125) (lf 10939293760) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860085) (lf 123159127523406) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843423) (lf 882786897200971796) (lf 1843423) (lf 1843423)) (node (lf 16846250203) (lf 111061815083046) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597575) (lf 3162371) (lf 7748515307749944885286) (lf 1597575)) (node (lf 100617059360903) (lf 981883685752750132) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098123534344) (lf 1008905279020367912) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136904835915977) (lf 909834883244310596) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 3424567) (lf 909835982286176326) (lf 1155085)) (node (lf 63225878470707) (lf 702640709391581200) (lf 63225878470707) (lf 63225878470707)) (node (lf 1974497) (lf 9150485880549023481910) (lf 1974497) (lf 1974497)) (node (lf 1657386792662171752) (lf 120955406614536) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 113261375242286) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626206978123) (lf 9298140915524447191126) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986798647) (lf 6936804511016068513804) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572230797) (lf 1134996725959720976) (lf 121506572230797) (lf 121506572230797)) (node (lf 532543) (lf 138554572243056) (lf 532543) (lf 532543)) (node (lf 942181) (lf 12819152934) (lf 942181) (lf 942181)) (node (lf 114852675792889672658288700) (lf 134151828045866) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221601413) (lf 3178765) (lf 7748479288848530505784) (lf 13221601413)) (node (lf 10920940896786378440712) (lf 1135009371618508858) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12175256455500754599946) (lf 927851479636181032) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960235) (lf 1004423676470984774) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537279629) (lf 3227973) (lf 1099008059235991640) (lf 10537279629)) (node (lf 8929061900174174208146) (lf 837748699823554576) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14430134419) (lf 9298239979323086733370) (lf 14430134419) (lf 14430134419)) (node (lf 7852679251) (lf 846751502642413576) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516339626117) (lf 3375473) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023593) (lf 138550545711156) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 14966390792) (lf 1810525) (lf 1810525)) (node (lf 66528306077753) (lf 1044912086343942156) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8117414157133615890572) (lf 13422362659) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1614019) (lf 810733699129049116) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 13288333382) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131228) (lf 12348751928) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355901063) (lf 3375389) (lf 8707854095871248138296) (lf 13355901063)) (node (lf 1941675) (lf 1117005968225271886) (lf 1941675) (lf 1941675)) (node (lf 1810629) (lf 1117015860944044072) (lf 1810629) (lf 1810629)) (node (lf 1639378441399517284) (lf 1099000918718709842) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731956871) (lf 3293515) (lf 9731956871) (lf 9731956871)) (node (lf 11363716799950966136852) (lf 9150566924451595370512) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 120960373522580) (lf 1080983764853276736) (lf 120960373522580) (lf 120960373522580)) (node (lf 9224480056519836713138) (lf 8707773004689676255240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378251) (lf 3187075) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393267) (lf 13825065024) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766813) (lf 9396019212) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410315284664) (lf 134150351650836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1826971) (lf 89620666974236) (lf 1826971) (lf 1826971)) (node (lf 47834058006599) (lf 1080949679992602652) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 15571083368) (lf 16443547845) (lf 16443547845)) (node (lf 2105591) (lf 115461874925636) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 155655) (lf 8658034801) (lf 15838576728) (lf 155655)) (node (lf 352291) (lf 4496818216) (lf 352291) (lf 352291)) (node (lf 48933166964805) (lf 9298167905236374257692) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 97862910935090) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3326251) (lf 891820484265033796) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 98965710602256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 1080962874132135988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 6936642379230459625480) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 3473755) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 12482723880) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 9298276015816687157320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 111060070252556) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237020685) (lf 89619861667856) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311901) (lf 123159664394326) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 909808494965243924) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 127554489745446) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3260675) (lf 7305739408983605051434) (lf 1597587)) (node (lf 819750800901554310) (lf 100066497396790) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 102258876825640) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 107758515585092) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887580933094851559428) (lf 3506491) (lf 8560280150977884684358) (lf 9887580933094851559428)) (node (lf 92487031319406406267060242) (lf 8043483056850111528976) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 15101141137) (lf 927843783054721082) (lf 15101141137) (lf 15101141137)) (node (lf 132507192107241) (lf 747672310840082440) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 136351119769646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 8855446081551400173658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 8117396131735627300876) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506840682645) (lf 1597480) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 85766202261532) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 14966669354) (lf 942187) (lf 942187)) (node (lf 139105067245789) (lf 108863597101106) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1543577607) (lf 3293453) (lf 9002857885863061717048) (lf 1543577607)) (node (lf 10994736881380318601250) (lf 119857706909760) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14698537163) (lf 1080973869248479272) (lf 14698537163) (lf 14698537163)) (node (lf 16040943787) (lf 111057050468426) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155205) (lf 3162439) (lf 1155205) (lf 1155205)) (node (lf 31339638579221) (lf 927820693310537744) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929206034056095482002) (lf 981894675969933376) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332435) (lf 7305793433487435923464) (lf 8255332435) (lf 8255332435))) (node (node (lf 810733704834072708) (lf 3482023) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136351858475188) (lf 113261912113206) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725987057693) (lf 891817738707189768) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950943288) (lf 91269397528596) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 221199) (lf 13826023502) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 9297969746852769595420) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 14966931530) (lf 1990819) (lf 1990819)) (node (lf 9335178535360133824700) (lf 134152767569976) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 22541129293831) (lf 3522845) (lf 7305793462074738245692) (lf 22541129293831)) (node (lf 1941693) (lf 1135024764781297750) (lf 1941693) (lf 1941693)) (node (lf 1810573) (lf 1080959575597252654) (lf 1810573) (lf 1810573)) (node (lf 16980484331) (lf 129749620613208) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892706439) (lf 3457359) (lf 13892706439) (lf 13892706439)) (node (lf 103915996995733) (lf 10469310492) (lf 103915996995733) (lf 103915996995733)) (node (lf 134155184144532) (lf 1117024657037197376) (lf 134155184144532) (lf 134155184144532)) (node (lf 68727597867061) (lf 1062924286098604040) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107389979) (lf 3416479) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109979) (lf 16107044928) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980386013) (lf 945832893937762316) (lf 16980386013) (lf 16980386013)) (node (lf 2056315) (lf 8707709960891962720276) (lf 2056315) (lf 2056315))) (node (node (lf 1564815) (lf 89620667170844) (lf 1564815) (lf 1564815)) (node (lf 98530627489893313900199942) (lf 7896107269240841109532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986815079) (lf 16376127604) (lf 7986815079) (lf 7986815079)) (node (lf 2056439) (lf 129755526299716) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1106053) (lf 8657969217) (lf 134155183489116) (lf 1106053)) (node (lf 1466531) (lf 123156241842216) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 837765192095219752) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 1004418177973239864) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 3162419) (lf 8117477227315245695044) (lf 11476770955)) (node (lf 1974417) (lf 109960827043856) (lf 1974417) (lf 1974417)) (node (lf 1695889) (lf 9298059832039456702516) (lf 1695889) (lf 1695889)) (node (lf 16040911055) (lf 93467615510536) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 3244381) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 14362001448) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 8265123242996786741326) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104664461493) (lf 127552744914956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127537679366701088780) (lf 79169132453904) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 123159932829786) (lf 12685107357) (lf 12685107357)) (node (lf 12986944728738600517664) (lf 81370236518420) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 68727732019261) (lf 101166478721066) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 8117414162626811232298) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1080963977066709046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 1008908577555300392) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425608) (lf 1044942872669577284) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1206980094371930116) (lf 3408193) (lf 9003056051943247773766) (lf 1206980094371930116)) (node (lf 102816485367955) (lf 79169132494864) (lf 102816485367955) (lf 102816485367955)) (node (lf 63227757748243) (lf 7600959380553625829434) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175177961) (lf 6936804508817045258248) (lf 16175177961) (lf 16175177961))) (node (node (lf 1243008891726479364) (lf 3211625) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 31339772813353) (lf 12080119860) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407855819) (lf 9298276037806919712880) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781975) (lf 8560136003903971360780) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572181645) (lf 12215148598) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601592) (lf 981870486713860124) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925349) (lf 14966784056) (lf 1925349) (lf 1925349)) (node (lf 141304224719069) (lf 127555295051826) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4765048839) (lf 3457297) (lf 891813887195267128) (lf 4765048839)) (node (lf 11745452171) (lf 138549404860480) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 1135020364117164072) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023324234301610) (lf 1062960569982378058) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973575) (lf 3293511) (lf 1140973575) (lf 1140973575)) (node (lf 64324987412501) (lf 1080943082922835984) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443400389) (lf 1135017065582231616) (lf 16443400389) (lf 16443400389)) (node (lf 16846332147) (lf 8707745983091911983112) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 3195253) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 136351656640566) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567320846489067548) (lf 1004418174752014344) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 136905775554745) (lf 103364025614356) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319067) (lf 15033720928) (lf 1319067) (lf 1319067)) (node (lf 11953940559313576148996) (lf 8855274910680699322396) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 1564760) (lf 7047258181) (lf 7047258181)) (node (lf 1056863) (lf 115461338054716) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9740205138888510980100) (lf 3490079) (lf 891816086218522684) (lf 9740205138888510980100)) (node (lf 1433647) (lf 1135026963804553306) (lf 1433647) (lf 1433647)) (node (lf 1062970471896088716) (lf 8265069182209072152622) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1974509) (lf 1062977062656868447) (lf 1974509) (lf 1974509))) (node (node (lf 9346855575561) (lf 3195219) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859493557) (lf 102265050841116) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254343) (lf 8043708267617806041160) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724918087124272316468) (lf 9003001974662858768392) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14698127515) (lf 3383707) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 117661166649416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810589) (lf 1062926485121916940) (lf 1810589) (lf 1810589)) (node (lf 8389615675) (lf 8707854076080038838292) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214830097) (lf 963859940924637212) (lf 2214830097) (lf 2214830097)) (node (lf 118211393167559) (lf 9150485866255372320796) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986798663) (lf 1004410480183771174) (lf 7986798663) (lf 7986798663)) (node (lf 2023663) (lf 127556637229126) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1597573) (lf 17249050849) (lf 7453250308979743342630) (lf 1597573)) (node (lf 56628003282983) (lf 927848737299611694) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259970569) (lf 819754091852234792) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820872) (lf 909830485197799484) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476885643) (lf 3326259) (lf 1062957271447437380) (lf 11476885643)) (node (lf 32439150206995) (lf 123154966773776) (lf 32439150206995) (lf 32439150206995)) (node (lf 15101190289) (lf 7379535399074901999670) (lf 15101190289) (lf 15101190289)) (node (lf 1974385) (lf 107761266884616) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 3408225) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 16643981352) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956297288) (lf 9298167932724164952142) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2023543) (lf 747674509863337996) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736230924) (lf 963859940119330832) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091061) (lf 131956428636256) (lf 16980091061) (lf 16980091061)) (node (lf 15101304993) (lf 1044916484390510612) (lf 15101304993) (lf 15101304993)) (node (lf 68727329366077) (lf 111062083518506) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630683653) (lf 3227913) (lf 6936804531906789441586) (lf 4630683653)) (node (lf 57728185999369) (lf 981886984287633466) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 123151745286184) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 945864779774967878) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246859) (lf 3522881) (lf 1044956066809086040) (lf 10537246859)) (node (lf 133603213598867) (lf 783705504295010320) (lf 133603213598867) (lf 133603213598867)) (node (lf 12470512451469747699730) (lf 9298086856935755857978) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1974505) (lf 8560117987306438590472) (lf 1974505) (lf 1974505))) (node (node (lf 1243022086335799300) (lf 3260781) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 66524279136297) (lf 119858847760436) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191345281055680184474) (lf 666607518017028104) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2039929) (lf 891789697939456012) (lf 2039929) (lf 2039929))) (node (node (lf 8117288054694580748428) (lf 524323) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 1134992876326158364) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 13154902084) (lf 1925351) (lf 1925351)) (node (lf 141304224522429) (lf 107764488110136) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13355786375) (lf 3195157) (lf 945857082723811384) (lf 13355786375)) (node (lf 129205167055019) (lf 1135017065582231587) (lf 129205167055019) (lf 129205167055019)) (node (lf 1941707) (lf 1135024762163740712) (lf 1941707) (lf 1941707)) (node (lf 13429788193594314408036) (lf 1004423677276291154) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3154239495) (lf 3162443) (lf 3154239495) (lf 3154239495)) (node (lf 64325524299797) (lf 8265069165716397735952) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832672917) (lf 1135020364117164096) (lf 14832672917) (lf 14832672917)) (node (lf 16577880243) (lf 8560181037701221892104) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 3252619) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 117660227125306) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 1044909887320743944) (lf 16980353243) (lf 16980353243)) (node (lf 136905641238713) (lf 9932832788) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1826977) (lf 16644333688) (lf 1826977) (lf 1826977)) (node (lf 13490495621) (lf 927827290380304412) (lf 13490495621) (lf 13490495621)) (node (lf 15906709733) (lf 14764728412) (lf 15906709733) (lf 15906709733)) (node (lf 909407) (lf 129754989428796) (lf 909407) (lf 909407)))) (node (node (node (lf 900799099506311300) (lf 3309863) (lf 9002920938456868274236) (lf 900799099506311300)) (node (lf 11142328850567594852366) (lf 1117015863829921888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879339946054) (lf 837768491032854580) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2072813) (lf 6789032397843495747592) (lf 2072813) (lf 2072813))) (node (node (lf 1224996691971784712) (lf 3424599) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1098981675520925874) (lf 119857237147676) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 103366625961301253300994070) (lf 9150548940839411433544) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712114419) (lf 6789068428839538032652) (lf 16712114419) (lf 16712114419))) (node (node (lf 14698111115) (lf 3539327) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026805) (lf 136352864600136) (lf 35738222026805) (lf 35738222026805)) (node (lf 794719) (lf 1004393986301149204) (lf 794719) (lf 794719)) (node (lf 16980599003) (lf 101166210285606) (lf 16980599003) (lf 16980599003))) (node (node (lf 6509830161) (lf 1008913529384468508) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 8265069172313467502620) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 882798991828877354) (lf 15638257863) (lf 15638257863)) (node (lf 1958079) (lf 120959835799626) (lf 1958079) (lf 1958079)))))) (node (node (node (node (node (lf 286725) (lf 8658067569) (lf 129756465823826) (lf 286725)) (node (lf 123156108116112) (lf 102265520603176) (lf 123156108116112) (lf 123156108116112)) (node (lf 8486466154191170060422) (lf 9150566931048665137180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1004410480989077554) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3244331) (lf 1098981670956761148) (lf 1138699)) (node (lf 11745419407) (lf 85771570872336) (lf 11745419407) (lf 11745419407)) (node (lf 16040714439) (lf 927840484519837748) (lf 16040714439) (lf 16040714439)) (node (lf 7584210991) (lf 8559919828922833928200) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187981) (lf 3293529) (lf 1187981) (lf 1187981)) (node (lf 31339772796967) (lf 11677319208) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 8855446071655795523656) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028069) (lf 101164465455116) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 51129237069837) (lf 10939924496) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860061) (lf 131955220676686) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 1004410478975811604) (lf 1827035) (lf 1827035)) (node (lf 16846250171) (lf 115459861659686) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1204363) (lf 3187075) (lf 8707755006783841157158) (lf 1204363)) (node (lf 127005875364007) (lf 1008905283517022260) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098123517960) (lf 1135006070465789992) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136905372803301) (lf 1004413780731969604) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 15944059559947) (lf 3522871) (lf 990900775847395398) (lf 15944059559947)) (node (lf 63225878437907) (lf 6641530507245635469328) (lf 63225878437907) (lf 63225878437907)) (node (lf 1843345) (lf 8265069186607118663734) (lf 1843345) (lf 1843345)) (node (lf 1657395039200723052) (lf 127552476479496) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013756563) (lf 3539297) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 117659421818926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 8855446079352376918102) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986667575) (lf 7305739392490930634764) (lf 7986667575) (lf 7986667575))) (node (node (lf 121508719730843) (lf 10940022812) (lf 121508719730843) (lf 121508719730843)) (node (lf 516155) (lf 138555109113976) (lf 516155) (lf 516155)) (node (lf 827459) (lf 14966636582) (lf 827459) (lf 827459)) (node (lf 114852675792889672121417788) (lf 101167015591986) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221666949) (lf 3195149) (lf 846777890921480248) (lf 13221666949)) (node (lf 1333122668064743432) (lf 109955995140131) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 12175328513094792527882) (lf 963880277192015912) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846266603) (lf 1044943972181205062) (lf 16846266603) (lf 16846266603))) (node (node (lf 1187981) (lf 3260741) (lf 8707908158857985982556) (lf 1187981)) (node (lf 8929061901273685835922) (lf 7379535378184181071888) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16309248211) (lf 9298276008120105762874) (lf 16309248211) (lf 16309248211)) (node (lf 7852679219) (lf 8117414143935113560072) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312389) (lf 3408241) (lf 10537312389) (lf 10537312389)) (node (lf 136901614297269) (lf 102266795671606) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057755) (lf 860288693024784392) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528305946681) (lf 1062926485121859596) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 270363) (lf 13423108168) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 7379508363183486566428) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 14966898758) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131196) (lf 120958627840056) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13356032135) (lf 3391773) (lf 9003002001051137835064) (lf 13356032135)) (node (lf 12684976269) (lf 1135020366734786638) (lf 12684976269) (lf 12684976269)) (node (lf 1941701) (lf 1135030259721961512) (lf 1941701) (lf 1941701)) (node (lf 1639378441600868452) (lf 120952655151192) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11745222795) (lf 3342667) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447603) (lf 9298140877041540218896) (lf 103916265447603) (lf 103916265447603)) (node (lf 134155184259220) (lf 1135026961187029056) (lf 134155184259220) (lf 134155184259220)) (node (lf 2007157) (lf 8117513223126915891208) (lf 2007157) (lf 2007157))) (node (node (lf 3959660571) (lf 3219847) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 14362001472) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843421) (lf 14966423564) (lf 1843421) (lf 1843421)) (node (lf 1121531563521933496) (lf 8707628896098669903892) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1237135) (lf 810737553593761820) (lf 1237135) (lf 1237135)) (node (lf 56630687948871) (lf 1116978477548437532) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099008067021611204) (lf 15839256684) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2105583) (lf 13154058308) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 155659) (lf 8658034785) (lf 16375513176) (lf 155659)) (node (lf 417827) (lf 109962102112296) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 9150666010240467468316) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243881) (lf 122607492595762) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5033271307) (lf 3359023) (lf 8560181070686570725444) (lf 5033271307)) (node (lf 1433745) (lf 100065222246416) (lf 1433745) (lf 1433745)) (node (lf 1695945) (lf 1135006070465888308) (lf 1695945) (lf 1695945)) (node (lf 16175194343) (lf 8117233999950018412552) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 524328) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 8043744299713359953998) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641205941) (lf 115458116829196) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 51131384569877) (lf 810737552788455440) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 131955757547606) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010313305) (lf 1004413777510744084) (lf 70925010313305) (lf 70925010313305)) (node (lf 68727732084845) (lf 129753513033766) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7453313361573549899818) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 900819991971561526) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638012103) (lf 900822184887795752) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 122608700555332) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1206973497100812292) (lf 3522875) (lf 8707854103567829532742) (lf 1206973497100812292)) (node (lf 102816619602099) (lf 8264843985735028801552) (lf 102816619602099) (lf 102816619602099)) (node (lf 1080987069697294480) (lf 1008908577555349562) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175194345) (lf 7453250292487068925960) (lf 16175194345) (lf 16175194345))) (node (node (lf 1220629) (lf 3260771) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 138550143057966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 9150593986731289870426) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130743) (lf 8707691942095406694412) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682637) (lf 11678277678) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 900805692213231644) (lf 1564855) (lf 1564855)) (node (lf 942115) (lf 12819251250) (lf 942115) (lf 942115)) (node (lf 139105067245757) (lf 111062620389426) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2617319431) (lf 3326221) (lf 7305793459875714990136) (lf 2617319431)) (node (lf 10994736874783047434250) (lf 123156241842240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15772278987) (lf 1117002666804314152) (lf 15772278987) (lf 15772278987)) (node (lf 16846250187) (lf 122609103208522) (lf 16846250187) (lf 16846250187))) (node (node (lf 1286285) (lf 3211591) (lf 1286285) (lf 1286285)) (node (lf 64325255864371) (lf 963849490866372624) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832787653) (lf 1008916274136809536) (lf 14832787653) (lf 14832787653)) (node (lf 8255332403) (lf 882780299661443080) (lf 8255332403) (lf 8255332403))) (node (node (lf 1237015) (lf 3506545) (lf 1237015) (lf 1237015)) (node (lf 16644513974) (lf 117659958689846) (lf 16644513974) (lf 16644513974)) (node (lf 1567320846489067610) (lf 1004411577682149384) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 113643749955258445950812216) (lf 93468420816916) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 188431) (lf 14362632278) (lf 188431) (lf 188431)) (node (lf 1459221259681833026) (lf 837755296893321244) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 8929278100447367282850) (lf 14094426194) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872510601273245884) (lf 107764756545596) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 22541129293829) (lf 3359007) (lf 882808886963765308) (lf 22541129293829)) (node (lf 1941645) (lf 1008926174237950042) (lf 1941645) (lf 1941645)) (node (lf 1941645) (lf 1135002771931004974) (lf 1941645) (lf 1941645)) (node (lf 16980484331) (lf 129757338239064) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892968591) (lf 3490127) (lf 13892968591) (lf 13892968591)) (node (lf 134702859460787) (lf 95667980976156) (lf 134702859460787) (lf 134702859460787)) (node (lf 1761367) (lf 1135039055815114816) (lf 1761367) (lf 1761367)) (node (lf 68727329300533) (lf 1098953083654438920) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10537361555) (lf 3506557) (lf 10537361555) (lf 10537361555)) (node (lf 138001260044443) (lf 16643981376) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101304989) (lf 1004418175020449804) (lf 15101304989) (lf 15101304989)) (node (lf 8389615731) (lf 8117450179329202356244) (lf 8389615731) (lf 8389615731))) (node (node (lf 1826959) (lf 900809546141335580) (lf 1826959) (lf 1826959)) (node (lf 98531217785703672605851654) (lf 8043681221830785957916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 16375513183) (lf 7047274567) (lf 7047274567)) (node (lf 2056431) (lf 134153572876356) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1138821) (lf 8657838145) (lf 129757942218856) (lf 1138821)) (node (lf 1368103) (lf 131952334995496) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 95661806960680) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 101160975851576) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 3227955) (lf 8117513256112264724548) (lf 13624254603)) (node (lf 16107552912) (lf 113259361976336) (lf 16107552912) (lf 16107552912)) (node (lf 15101190345) (lf 7896134304032744914996) (lf 15101190345) (lf 15101190345)) (node (lf 16040911023) (lf 97865662087176) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570256915) (lf 3277149) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957911) (lf 14630469672) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900407449987498056) (lf 8855419053356566134862) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980549813) (lf 129751768203276) (lf 16980549813) (lf 16980549813))) (node (node (lf 85837127663781805736280084) (lf 89619861864464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 131956025983066) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471084095537184) (lf 122605479329812) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70926889558109) (lf 103365502009386) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 882798991359115306) (lf 4630585349)) (node (lf 31338833174537) (lf 1135007172595253302) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490495625) (lf 1135009369000722472) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664621465800) (lf 1062957271447494724) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9731940491) (lf 3440961) (lf 1044946171204403274) (lf 9731940491)) (node (lf 133603213615283) (lf 900799095143464976) (lf 133603213615283) (lf 133603213615283)) (node (lf 63228026183699) (lf 8265042167208377647162) (lf 63228026183699) (lf 63228026183699)) (node (lf 1974509) (lf 7231952413996934955016) (lf 1974509) (lf 1974509))) (node (node (lf 1243022086335799314) (lf 3309929) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 66524279136309) (lf 109963242962996) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 1826879) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781943) (lf 8707709956493916209164) (lf 16577781943) (lf 16577781943))) (node (node (lf 121508719730837) (lf 13087719478) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 1008892084880736284) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 12819333180) (lf 1990885) (lf 1990885)) (node (lf 141304224719037) (lf 129754318340146) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9597689991) (lf 3490065) (lf 8117459206319666413624) (lf 9597689991)) (node (lf 15772016811) (lf 1008916274136809539) (lf 15772016811) (lf 15772016811)) (node (lf 8634058124478159274122) (lf 981902372551442472) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 1099000918181838922) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 3342663) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286613) (lf 1116971880478670864) (lf 33538930286613) (lf 33538930286613)) (node (lf 14161584277) (lf 963883575726948416) (lf 14161584277) (lf 14161584277)) (node (lf 16443662547) (lf 9002893888271801679880) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 3228021) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232299) (lf 138550679928886) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101305051) (lf 74773166751752) (lf 15101305051) (lf 15101305051)) (node (lf 136905775456441) (lf 107762072190996) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319063) (lf 15033983072) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 9150422815860589019164) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852630117) (lf 778328) (lf 7852630117) (lf 7852630117)) (node (lf 1007727) (lf 12617187388) (lf 1007727) (lf 1007727)))) (node (node (node (lf 79791760605864921497911300) (lf 3522847) (lf 8560181066288524214332) (lf 79791760605864921497911300)) (node (lf 25841409253391) (lf 1135026965952036954) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 9298086850338686091310) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 1099008066416705644) (lf 16980484325) (lf 16980484325))) (node (node (lf 10035172900632860393480) (lf 3227987) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025301) (lf 10469507100) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 8855365006862502707272) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781798452) (lf 8707908112678497615880) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12550627475) (lf 3441023) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 119860189937736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353181) (lf 12819005460) (lf 16980353181) (lf 16980353181)) (node (lf 8255135803) (lf 8707908119275567382548) (lf 8255135803) (lf 8255135803))) (node (node (lf 4362346525) (lf 981874339434151964) (lf 4362346525) (lf 4362346525)) (node (lf 127008023060679) (lf 9298059818845317169180) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 909818390569893926) (lf 6912794663) (lf 6912794663)) (node (lf 2023647) (lf 129755660517446) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1138823) (lf 17249018097) (lf 6936804525309719674918) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 819754099167117364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745161) (lf 837768490630152232) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751456828358694338600) (lf 990895278490615868) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624369291) (lf 3391797) (lf 1098986069003272260) (lf 13624369291)) (node (lf 63225878454323) (lf 131951059927056) (lf 63225878454323) (lf 63225878454323)) (node (lf 1843401) (lf 900819985864589366) (lf 1843401) (lf 1843401)) (node (lf 62129856946281) (lf 108860778528776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 3440993) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 16912449576) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 8265123247394833252438) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 6789167508031340363788) (lf 8121147479) (lf 8121147479))) (node (node (lf 86322065875085) (lf 981874338628845584) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905971869) (lf 136354475212896) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214564941984) (lf 1062930883168428052) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 68727329235005) (lf 11409227818) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 9463472261) (lf 3260681) (lf 8117450195821876772914) (lf 9463472261)) (node (lf 1333096278779019272) (lf 1008908582051905594) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 58829979639883) (lf 131948912050216) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 1004418178912763974) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155211) (lf 3547567) (lf 1062970465587003480) (lf 1155211)) (node (lf 6863008549520194945170) (lf 810727102059282448) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470512453668770955282) (lf 8265105217603160948794) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2105585) (lf 8707691939896383438856) (lf 2105585) (lf 2105585))) (node (node (lf 99516339626131) (lf 3309933) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542185) (lf 123157382692916) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029675162) (lf 1004384089891045384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528440295513) (lf 8560181039900245147660) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8117414157133615939732) (lf 1335360) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 581699) (lf 7600842270470639566876) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 13154115652) (lf 1990887) (lf 1990887)) (node (lf 139104664527069) (lf 108863999754296) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208351879) (lf 3277077) (lf 990893079266000952) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 1135017068199903304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663117) (lf 1008926169741606952) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314408036) (lf 1044950569250971730) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723143) (lf 3195211) (lf 5301723143) (lf 5301723143)) (node (lf 11363464596172608782356) (lf 9150512881256066826256) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16443482261) (lf 1008923970718318656) (lf 16443482261) (lf 16443482261)) (node (lf 16846315731) (lf 8707754990291166740488) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429905047) (lf 3424633) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 136351925076026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 1062924286098661384) (lf 14832853149) (lf 14832853149)) (node (lf 141303956185273) (lf 120956211920916) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269911) (lf 16644595832) (lf 1269911) (lf 1269911)) (node (lf 1876165) (lf 963856087936139292) (lf 1876165) (lf 1876165)) (node (lf 16443580645) (lf 14967079004) (lf 16443580645) (lf 16443580645)) (node (lf 909375) (lf 134153036005436) (lf 909375) (lf 909375)))) (node (node (node (lf 900799099506311300) (lf 3326247) (lf 9002956967253887303740) (lf 900799099506311300)) (node (lf 11142328850567594819598) (lf 1135030262339436640) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879339945998) (lf 7379535397975390371892) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 6936606350433440595976) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971768328) (lf 3178841) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1098979476296319124) (lf 123155772080156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215052822) (lf 9298122893429356281928) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641320629) (lf 7231790286609372577804) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14698373275) (lf 1335363) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 138551887888456) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 1004396185324437524) (lf 778331) (lf 778331)) (node (lf 16980598971) (lf 103365233573926) (lf 16980598971) (lf 16980598971))) (node (node (lf 6510092321) (lf 1080953531236483100) (lf 6510092321) (lf 6510092321)) (node (lf 127008023044231) (lf 9298086840443081441308) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 990885382885965866) (lf 15638257831) (lf 15638257831)) (node (lf 1827007) (lf 127556905664586) (lf 1827007) (lf 1827007)))))))
set_option maxRecDepth 524288 in
private def p36091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1022202c3c7080910061e3840088070f1c20145058b121412283c5890a0d167e2c2859e8a87161c2a1453f8b0e14fa29ec5870a7915062c38540a3ef0f1c8fb51218b1244820e2c215038944be1d7912e8ccf0844333521b8082472c0a652198bbe1c6a90bd0e3046617fc21d42318c1208c290ac03d07a9484e09d9211a3320f52907c11323b948362ef8631241716fc38d4895855222544b289530de9482645b823f1103258444048a592c22292887d10f0551481e1298370a40b05cc0dd52038dea0f54900c8c912b547fe08891dca3fb21844ad51fb8c0e17fc3b151f980b6019c21d51f780ce182420451f5842a1dfc3bc82c681cf03ac073802e87ab0ef41ea51f38afa205c2cb51f18ad2167a8dfd1bf162147be19c8af2a3db07dc1bf8167032d47ae2ee8634a3d307e4493819710db22fc43651d183fe47428f3c77f06e5166e2be859a9d1f17fc31a468d8d1e1a342e74e8d923e257e4b0895e9d0b3a14587833b16153a1619e8345169139e67468e85031e064473c4e859d1e062c74251e58bfe18c2746ce8d1cfe063476351e380b64786020807aa3bf1f943f687c4a3bb0ef401e813923320f528edc3cb078a13a28ecc81b0ce61f1a8ebc5890e6a0fdc28551d58876120c20451d386fe2d7a8e8c57d102e165c8ab83b886eb0eb41ba51cf8c8202342d8824f12662236458888ca39b2d5458e833916dd009600e802500f5472e010807aa393016c11951c78c0e180c40051c584a60dca154c20f0551470e3bf8374a3831904106913ca37f2d2c19c8b62926f187c03c8841926e2464420510b842217fc117488fa216223a8dec0d704fd0dde1d68376a3770eb43bf8376a37305cc0e051b7900a1bb43d251b5811a190405591b3a34e46aa8d8c5d50c3d092e106808d049546be34b86930b9d46b6278851aa35708340468250a13746ac84d84172119437686e843aa357107420890a8a35310742ea83d4890b121422b51a7a20a21128d2c33716862cc419d8b34a3471fb43f18768a1f30f0432190f92339468601d83d6a33f0eb436a86d906e54676106809104a10f5e2ec83d6904f176432083bd041a023401d8826919324644644861923221828cdc3bd031a44948a391999196218e4588862a32f16f42df878aa1c7182487151958fe61fbc3f68227065e079c14651938d0e0eac06b827c928f1e9c353896b12da251a8c8c80b076d463e2be88130b3144fe2eb913ea31b460c42d518ba2d220644005189878e162c2c48408a30f1d5c3af8800a30b0244127518392ca22528c0cfbd046e3e028bfcfed0bae3fba8bec12b09990c461d4831087a700dc1e9807522f720ec4615153874a454a8bcc03707a545de1e3806101de1022118c21100ce0a241185175862a438a8afc3a5102645548af9173916645c64ba888ea2df24748b6c96d10cd45ae354910b11d145a63bd87790b9d459e1088230a1c7084487151658bbe1c2431851638bbe1d7431851618d0e1aa28afc687043209fa8aec781098e14fa8adc3a10f9945662be81ff22a616648abc8bb12472494491515587520ce48a9c1ff077545463bb816d06b9453e1d687870d1a20028a6c5850ad6167a8a5c587075a1e2440051498e121f220e2c6e302560b0a0e1c1c303aa071289ec5b1227a19928a3c2d5022204ea8a2c5f700aa0fc241dc96710751dae21c807e8ecf1dac3f28766a2871e6c3325141919a23021e7c3bd079d44fe3ce8664a27b24e44b28928a2771e6c37b5139877a0f5a89bc6410cc144d61e991338cca44c6462893b92ba24ea895c79d0ded220e8958882905f20bc4ac86f6904f0944441882711820f5a897c73902be0caa896c10900fd237646e912b92ca2302894c01f002e449e082807ca24b176c01e83d6a2471b843c482c4a2431ce40af8508a23f0f0c3628113097d44763d280fd12d625b4429485f9286217a438c1d3121625b4438511b91ba259442251198ea61d6440040858efa14fa041c085002a020a333c5ff0636018c11946638cce168c3315117a222053288ac63f0cc9444e3c3837290ff001c002887ea223047408d81f0a21f22544b289528f9f162c34c848c8f9b1f343f187cea1b7085417890da90ff1b1c1544837906e21fa46ac91911a944363f086a912e6442e4ba8944a213259446e48cd904e233287fc007000a0b4c87f51078c8218fc7ce510592ca220a881c7a10cc943ee32090faa203001c0018641049d23e641788f8926b17bc1f74829905224d287fc3550d8e0aaa44cc82f1131233e41488cea1fb23844ae88f6a1f724e433250f9888e43de419888aa1eb201c354487b92ce21ea879c5df0bc23fba472c6bd0c6520ce41988e490f3259443c50f1912e221e4ae8886a1df17c430f40098012001425e50ed924221564a68854a1d705640ae802ea1d3056c0ab802ea1cf1df40ba853ea1cb035c07e50e380ce08ca870c8a912ea25a21dcc3a50771437e174811f05850cde86f90e1066e2d22870cb6f21bf0d041998b54a1bb101c2478408a1b7047c36c82c2a1b3075c0ef81c0a1af07640f081c09db3103c20e84191db1435618a834ca1a708442df82bb0469434686890d321aa3f7a868d0d105b20b2c7dc50d5859e3ea2869cfbb21a33f341698fa687a30ef41e850cfa19e43440198efaa1a33a2c867c035007239ea866c1ff076d) (ReplayFast.packedGroup 6 0x25064278940a597097c13952c9903a1dfc3e552c790160e0494752c58e622002961c68b08fd4b0636e8800a57f1a2c13e52bd9176248c2cd52bb906621d295cc03b01654ade02e807ca56b130429f87ed0a1125f640e897ca4f30e3493c4689870e1a22959c0d701f54ac63fa828ca55f15344048598a55b24844a58855123645c406b868722c225dc11d80fca55720742b687caa5530e34060435f8eea0d7a953c80b254b0ee43d392a392b222d246dc8db124124c649892a191fa13fa94fc0b30c3e20a4423529d82ea49aa94dc1ff2439492e92586a68197032c0a381bca51720549455299a1da166a94bd17110a14a1612b8654a2ab43a4196472581c21202060c1f7250902de06080b7005d1a263ba8167074e153440481f90afa246c48e88a922da25641af835d032e06643d387a522aa023432086c70222198449c9105230624a412782a90e4a1a244975295887a49563429254a527036424084170d514a4606b928f8772497c07d528d8d0e4a2e9329289a4a21a9a943c7a710db21b44b852858a9a4872941c57525030f64271527f82da14ba93ec44d0a79489e9138598a4f717fc8b3527990160ee293bc1750a8149d6260853aa4e71a1423f52718c12101a937c1690a9649b63b9852ea4d711342a0526988a2028a933c44d0fa705fc3c485408d571fd428546a58d561f4c352526583ee498e40a83b8a4c303641dc80fd24bf215c45d525d8b1213042b2525b902e0ee292cc0a5087a11d292bc43d07c611f28b7d16f0331487640b921ca4ab036423f525392961aa2928c8bd12a10816102859ea49f08144be524d825e06f2925d2410b354926101859ea48f1864922c6850d51490e2cc92419246253a91fd1cf01f948f64748850a477159c2cf52398212020a91bc61922c148d6345827ea46717fc8e4523181fa48be8e786a890d303fc42a8868a45b23e4463522b8ee614b2914c00f0165489e3d3922592b22472911d19d244343b407e521f818a06f290bd217076d48761dc92179176248c2cc4877911a21da903c05700b207c2901c83110e947c62ee8630a3ab074c49951cf90b225428e6c01f00f547162ed9202a37b17748f251a98a8a13b28cdc0d901f946460af87392242130c197812b058922be4578926a30b09241af51798256456637182c4a2ab1e942eb87a6a2930f248ea5147841a473a242c3c9090944d61de9134a287084490b43d3877a0f4a89dc035027143e62eb913aa1cb175c8a150cd874a4562742c3ad240d25f62c291f092f700dc8d44979812243e24bbc3ab237925d61d891c492db3a148e6496b874a46421ebc3bd07ad259e1de917892cb00f48cd49618c86461249ac3bf1269257640b9154929b00f48a34925903245221ddc3a5077509f61d5827c849b08341264251841a0942127c20d049d112e1e0844a923307ec87245998afa16621f5c3bf07d50fc61df83f086270ea418942218416088210fc20b043d088e105822284ff0eac13f44478782111a187c3a9061d09ee1d5827a855b083c15642ab841e0aaa487c3a521990ede1d283b6876b0e941da43b3874a0eca45fc03d07a112f61e184bc87db0efc1f643ef877e0fba1f9c3bf07e512e61e184b889770f0c25d452b8afe14aa297c57f0a5d11fe2c1847e8a5315fc294486f917e21ba45ec8bf117922be45f88ae914f22fc4534859917e21620e9c92503a521ae492886a91df249447748b1924a243a42bc92510ad004e4588012909f22c442748439162210a44ec8b1113920c648c8830920f2464483484d9232213247dc91911f5252e4a6894a91db253447648db929a236a448c94d112122864b088a091fb258447e48d992c223624acc96d12d5242e4b6890a915725b4455489f92da227a497c975125d20d64ba8834921325d448448e992ea23a2454c9751151250e4a18958922f250c48b49059286241248ac95d122923864ae88e090932574424490192ce2402494c965125120964b2882491e7259447947e192f21f824b9c97d0fc124ce4bd87e0926325dc3f0492f92e61f822d8c92f0b6124b649685b0925724ac2d84929925216c243bc9330b6121d649885b083a721d40e9487390e6074a437c87703a520d643781d2802720d400948319062004a416c82d002520ae4158012904b2094009486783f215f42cc891d12da219c0b3819712d61dd43d2891b12ea22a416a835d874e0d721afc3a706bd14b62bf852c89fb160427e44ff8b0213fa23ec58308f912062c18480888b0f04222444987821122221c3c1088512fe1e184be8b2f15f42cb45938afa164a2cac57d0b2947ce0ff91f2a3cf0eb48f340858b0e02128e4c2112391470e1d691c2a2eb18248ba519d83fa463a8a9c81722a545f6321919ca2bb1b8c8be5125877a44928a6c2032299448e10a9122a2a30e9c8a85145877e4512889c58722b9439e1d691128acb1594873428d87620a32246c58b091914ee2c3853a88af0f2422b50df842a437a194c3af06510cb61d7832c865f0ebc1974379875a0de21b9c3ad06e50dc61d6837084670844119422f842208ba11ac21104690afe10a82be8587085416144cd87961332116c2110459101e1e384068a1b1624286450b8b12142a284c5890a110c9e1d7832686570ebc19542c7842a0b1a160c21505810b1610a82c484bf084c12f4409878e)) (q (ReplayFast.packedGroup 6 0x1fac13787c6990700f41d682dd0f3a44ac6418c8f12b60dfc9d853bda776256a2d3c5a70bb636f22d3d38b075a0ebc6de8ded0db20b1c16082f1021a373c6bb803d0baa17642d285a703da082c1d683af0db20b1c1608021059237846b18de70c9236a409c885b11e612f427784631b920244412804f00aa35046e185fd0866101a9ddc8c922494ece1cd8302a73b16fc2db8634a6cf44e48988660a2e748b425e4e63821a398a8afc581097944ae362912aa25b0a543195127875a0ec49dd50e5803200848964da5807e449a324c3ad076219249dd4c69927631a26a6c64121c932e6290844898d31124059854b22292b1e1d882968953031c14b42a7811e111a0f6cda526ce0a9c0f68d410066358a153d3cb03da4f5c2348dbc83db35346de8467075a0ec46d283af045e16f4116801f04be35346d4804b276637849ce8dc31b7a4d9c6a0841708d2358c04693bd1b5e083c1df85e90ffa07b46f385d10c82116424682a70d3a128425484a50cc231a456342a7841e0ec414b93db0946129c42282a719713276445884d270131a61538938958f0eb41d783b1158e30bc6558c9d18d232dc65a868b12ee45cc4ae42a7904a0a9c4944cb9875a0ebc1d88c2f195632746348cb7197232d4070915e9a9b4ecc6a68de0a7870ebc1a74d4d875a0ec46d283af045e16f4116801f04be17a42ea939d26ce35341ea88c31052232c4278da927b61a7430e873d27854f6e1d8829701e6031c9dc8d62a7b3044c09c53d7806e3502731c113075a0ebc9c582c70db2398a9eacdaf2716373a9e9c03707aa45ec03b53d1919a23041ea53cf8c8621dc8be53cd91060f526a6c40f083a35329e5d3671b494f2608c8824a78f0eb41d793c5823e0b1a9e1c3af12da0d3c6d9536f8e221d8a60ed36f18394f060288078a77f171438d53bd875a0ebc1d8822d00420b1c2df822ea777025412f53b9811a02ba9dbc6530142097a495c92b0c3d4ed63208928a7674e6c6d253b190c204ea9d7c643088d4eb61648348a757044416a939f275347f489d539f8ba60b549cf53a791f2234a9d0c7eb075e1fe49d053a58b0603840e953a3951e0cec54953a1869e0d243888760a73f1b1c9c6539d875e0ec411ac60900ce08d29cdc3af0762442a316c62d0ec14e6620683d4a72f17bc1f5539580ba101a9c9c0910c8611229c8c08f01654e3e4649138a71b1d0c37a538b875a0ebc9c4c12b0dc60b1a9c3c3b126e14e1636c82c0a7070dfc6415381811a02ca9bfc64123552f3620d83d497872f145e1838117994df639e834ca6f7105c2f7805107e14de63f587f90ed14dde2fe8406a6eb1b4408c84bc967b2cfc59e854716894dce1d8810926e31af414b536f96120ce459a536d875e0d229b5c7eb0ff21d829b4c70907454d9e1d783b100b608b29b2c6870d4d4d8e1c5896aa6c30e9c3ba892ea6bf4d7c642838118fd4d7e1c2838b19554d7640a928f83f64a3a960c6e125814d6e3ba87a6a5e31c0438991aea5871834978843aa55f038496152258a8e1dcc40481f9255e0e3c912530f83fa0364987859aa6b3031410081c0a36310648d85357809e00dc03c917b07a14d560bf87890a7d4d4e40c87090ec94c064049300a6a320843b2534f81c60394017534d8ad64d2e4109248a693497c1dd435d82ce1dd41ae53478ada207433e83970f954d1639b832ea68720242a38598a477208491d52d783fa4b5a9a0c1fd0b354cfe393815506254cf62a68198a50f0e1c943533b8ede24a2999c6850d4d45be8b78596a1974ccc834874721954cce3a1874b20d5318e30a8c62a65f2e7c5bc85131719491699793329a5714545814d038c2e491267fcd2b19fe144468185471a1933fe5f6854d19fd34ae28a850f1a46151c69553398d0a24ba99bc15f0a194cd62a38b04a44f1dcc913533396ea4cc62888b7ca65f14542878b90a65b1c7c3a74125825204940f8532b8c321092994c4c10a094c9e21c8636a5a70eb40b981f08a8305d42298540a1a7434c96953258aea032c984802ea6474804378532182e249a60749268a5f7055497d48ab915622d2967c399259d496e0ff925aa63f1ddc93f463982e6470a31bc6370b6618e298ec0d903ea4abc876d0ed01f54c6e129837690e721cc07d531989821422434c1f510d2064a988d31102f20afa98bc5e30e354c560278220a623071498882c0a62707e495753118dc214fa03ec04100f94c3e23f930d91da2482985c0cf072a46e2984c16f028206f2983c1cd06b94bfe0aa92fea60b047c15f530382be142a980c597244b48943d252ff8b020e9c393829b0622229e4538972a44f202491352f9a5f213043f6853ea5fb0f2c1e4853ca5f71c9c18852f9898214f4284845521d54bde48d8598a5eb00840a652a1a54223aa437c86f11e14bce0bc81f0a5e301ac07e523da47a03f2933c55b24cd4a1e0b38775250e0662433c54d10cd22b645888ac925720a449552ef89824482122c21704894bb605792eb909e232a974c83111154b9e41488c2a5cb0104903802ea5c7481c03d526b8efa49aa970c56b2371493e40e924ea5bf166487692b2a5bb242c48e52dba4be454a96cc3b9033221ac45d52d781b203ea1afc16706bd4b560b78171005d0d7e1c3835ea5a70c84161487390aa21ca968c61900e648c2967c17323754b363f287ed0f95) (q (ReplayFast.packedGroup 6 0x4629083c11972238c41988f910ea004425f41518a421b142e983c11972238c419894311f221d437884b9097e17ac2f685ef0f221e5c0a88930905b0f046348119105909a66e0888d1bbe37946f882690e863762134cd9304d137ee2c4858b1bf647dc7204da18082020602d80809b2717c42f78d8f8b12162c6c0cda723ee371a134c03b0baa0ef42c4858704d2395c89c88c12212360427183cb22ba384c10789290c7e190c73b82651c05360e2c4858727c136062c485870b5a1b0465c93e11cc909a601d85d522722304463894304d2138a6bfc11f058909a62ea85890b0e0f2c8ae8121099a1b04378879b0f3e17541de8dcd1bd636c46dd820f1252190c1348dac911b02946f281dd03ca38446cd8d8f037a023c4468da11afe13546c385d5007644e4465884f016606441368d829aff119c2724c698a42169a446c08f1bca174431f888d1b2613546c3803b2272230446588c52212213c634488d8c7e37942908cb911ce238c884888d11f224e42d38d811c6635fc2e891150f4209846c14e339bca17449bf911506a61e343d08d8305de0e8a708cde509c21364a168dad011a0834a188e691cba394c71983c30c86175401d91391182232c88288f3235650bc70881190da212f4009892909e2012c2f491891c8950c66f284e109b250b46d68dcd0c8650c471485211972239c471888d11f2169c70391ab285d50c632185d5007644e446091091972374aa17c6d9023e0bc416251ab86a646aaa16c4e1014a099423a542b832202caa14c8cb109e02caa13d38125d60f5aa12c03f020a01eaa11c0550bee0fba5fdc52117f630041f28bee905b23e4416542190562384223541f9d1a1d42a0ec8dd07ad506e21893da885b16242c5842c905f20bc463442d80ba10b42015419918e0f42a0bc3d90a263402a0ac5c50999504e425885f026924f649e88caa823161c2c5940f8142194c22b40df8db20b1206dc0db01be2092a06c54716d14a8e95187a2a817033c0e054098b0a161c59e54078b12161c9ee54058b12161c2c58401080616f400f8456a8071c241a854018cfa1f2a8fec139173747f437b4afd95fa50045ca854d173550062a4854b17414afe07092bea7ff07e49fed3f10b314fee8cc8134a7f3240446153f7902a1a140fd93f5a7da0eea9f9c813233a4fc692086a8a7df20541da53eda4a622e29f5c1ff102e1dcc2a3838b26c64fa695187a4a7cf144c28a8c58a7cb016c02093e3821201ea9f0c12109994f7e18a8348a7bb0f2c8ae53db80ba100a3d4c8090f5115c640e857124914d9e3c4817f06ed21fe2ed895312b6460c464887f07a94a96405877325494cd62ec9366a4e3019c93851c38726470a57ecafd266a2bfa9e5c81f0ed14f1e20c85d50e9608e430f538d8ba64e329dec055043d4eee2ff8da8a71f0a048b34cb9811e32e29c5ce9705aa3a2a99bc35326fd4b662d684bea58f17f4202518d90be212a893c77d0a7543f62df82329cc71d0c30e4de7811e02ba6e7c3c3022e022c412436186c20b12223c08f088d37262f7841700a20fba223c63f088d36be20b90aa9b530c5411949638be24c524abc315058524f643181388e2b1fb43f287150f8d227639c933682f709640bd837090d30e1c37b464983ee4b622d3c1190da212fa239c00f0555118e45e8962837306e46de8d6308e6169c231936d1b65118e6db8db31b5e0b244348d7705ee37b42ed86c708c636a432491271bce18ec4ab4897928624f2231cdb305ee37b436385db059236dc23180050232373c44b86f7271e256a44bc79f09a6376a231c3550d8e0aac44b9183110e254c37b879d1bce45f42318dc890d321a46d7489b90220eea434c111059221a42d685a5279643f46db48699b6e0b24088889b1b520d5401e82ab113a21a244dc649224e379c31d85d921f921a646583d72795169e1358d6288e736bc0f683071ac6169c2d285d90bb6379c6f686491b5221a444d8d7709b2373c08c8472927f148425f489b822200f409c918d0551169e6d78e631ac6169c434c2cb127d169e6bb81ed060e0cc43f583af0ff2169c08c8dcf09b237b46ea87650e8e2d522d3cd7703da0c1c6b18107258e169c6e780370da20aa444d88fb097e0ebc59883ad075e05245a38b49151e2bcc0b6837f10d1169e0f68307258e169c6e752c783da0c1c26c8ded0d8e0aa48c189530dea1d1c6ea512b81ae07ec9634e639b5e044401e82cd0272217c4639138990720dc46545a78da20aa49c7889a8373169c6de8d6303720b246418ded05e20bbc6bb8e6304de35dc6db82631b52379c32090fd807a0eb489c88cb118a218c49d813b0cca370e1c6838716b1320e6b193cb2716373c2d38d6303720b246de8c83278e35dc9de912b127d11ce23984631bb6372404886430a4212fc87e844899074f2c2e291271b5219049c58dcf0d8a0b246418d7705da36dc4abc79d0dee255c49d913e99074e2c6e786c505924eec4ad86f70f3a24fe1358db683734e2c6de83ad075e0ec415f9305058204340138d770b7e1b042e285b70db2097c6f68da91906370c1d181b904e224fc6ed879b1bcd370e6f68dbd1aee1e3449fc2711bce19049dd83bd03da082c49f895b10ea197c37885f70be21a7439e8dc31bc24ec6217862e990737b46e78dbd1aee36dc9d88c83279709bc6f353b18fe6) (ReplayFast.packedGroup 6 0x1202949c4c1242b05d429f51738c36185450b50d580ca100a866c1df03ae06f2734c64b08ad397630084049cb301840f84e4f868e08ba70ad2c10589274610883c70c1245a24e7c9cf13a2173a708c1f703f62a1a438c51110e1380e48a88f69ae30a6c1714d598d0a036445d88b910ae23bc4a5929301f934ee06b90ed233934e640b90cc9a430364342848098af1f9c3f787c497f720643b04bed8b0e4bca572c7110ecd29ce34293f2938b05a449f497b83f2065a49fc1f9033121ce19d8b9e90e3203c99642a98d8e0aa23ecc2d51b6111ee207921480a7363c0ee81e50c1a014c26a847b0fb235c472c8011025e136c0de860d002239a40c685890b0e162c1ec845917f6393a3ecc05309aa1f6443884db1cb921c66c784f11b1e014c209858907b22dd23eccd8f082611ec02987d909e215142c481dd03ca21cc43884e1037921ce27885850b12161c1ec8cf90a9233ea438c3d917d91f662a28d8f082611ec02984d503ba07943068d6f0022063409781bd07b22be223dc46900a50fc6089893e80a7376430680530022359c1f8860d00a635ec26c8d8f1b82369c1f1847b1c0610ea23dcd7b1b1e369c1df8da11b62374c23d84f10da204648b9474991e612f2295c4f126e911ee4bd8d4487e3183402980111ace014c6bd8da721b60c546da8d8f0c1a014c6bd84d91b4e436c18a845f1bb21fdc3f487691ba637347088521014f137c6ef40539bb2014c91c80a681b7044c0888e0a80a7369c053805b00d637046c78dfb0baa00f41ea88c7120a232c43188c1119a04241f884f101b6014c28e873d0e9611ec6e990d509a213ec08691dd2362146e13592e688f7385403d801909f5014e6e0803d1b1e37ec2ea83d51196218c27880db09ee144402940db826a043427d8dd280a737046c78dfb0baa00f41ea88c31052364c30e8813014e23044668da70b0e07e406d81cd00a624d423d80d90a3615342a48ae70e122b9228dc5990a36246c484852a81b707e4035857b01b6166448d89211212215407e851b02d214b43ec88348a37161c54d40db825e151427280db09f50fc66c78d930b12161c1f8851b0a3200340298749026a07e443885490942315c30b8d2090e316242cc892110aa03f454c44fb8b12161c1f4c6d70999036e00c8a72814f363c1f1860d087637046fd85d5007a0f54465884310c623046d387e90b0a16243fb85870b162dd45bb8b7316f22714a0b9429014e043408981111cb2382c99886d90ed21c444ab40a787d20efc2bd813501b620940fc8169088221c469d8d591cb201d427d80a710e521c62bd84f709e234e4438852aa85316145bc858716ee16245ba803d07aa232c43186e709a21b5c2668e69021a4cc48ee81350e1248945bf5417825e16242c385450a92139409a86d7021a13329dac6d90e354bde8cc813aa5cf359c0c68ddea1ab0bac86a52d985ea0d428f9cddf031e36ea8d8cdb105a236ea8d5c52125b232e28aec83525ed443e00083d49cef0444363910f273d39c614083769cdf0dfc09d4e65885212ba72bc5750379394e2188e3a9c8b016ca124e41899a13a26d4c315058600846d44e3f9076217271dc5890b164f6a719c84311ad384e59f8511167538462c485870e96348e2788d229c07040c8f14dfb8826103c7174d55919a45122d3c20d0ba24ed2008c01108ba35ec6f58011282237946d6845b1bbe169c6e084d71ba637646aa84e11be135562e887430d8a353444b8d9a8b4f37646aa8df10076190404685d1083244d41ea88271182232c1a988f3109e50bc0598db10a96169c26c8dd29b47196430e4d9b8f361bc26c0c4190f2e46c26aac3bd1a9a44c48d04d53804e053267ec84f277129ce02d93e290df047c0a64869870621a23cbd2e707a9054ea149138802300446bd84d31bca054c6f585d110de373431f8a7309ba37c46e087971bb2106489a879d04c236ea634d109088d29ce008893189be35ea216c42d1b8d223620e8966843f17c4027823b043d21be01d84dd1b81149e1d48721125d054e0088d7b09ba379429381530baa3702293c03b1b81054e0088d7b111a232c26e886f11823704463894311e6379442784df077a134c2a2857b1b6237c46e98d371b9a083c08c86d10b4e023c2938013097a02cc05780d502a607d441a8dd910ca1d0c0cb82d30de9223626e91391b8121be26e8de5280e137c13287978b12162c6e08df11ba637346d683bd0baa00ec3629139041a190c46089290be217bc6c0479183fe205c1dd8269a2ae47ca0a8d2eb07a9004605281dd03ca22340088d9b037a13b46d18de50fd216143fb8d970ec21d0c437826907b20542134c41f082634fc2168d8a82a32fd42a48d08802322346ef82690f2e004426b8de50fd21fdc3b0815109ae21bc290893107b21e42498c41f082635542168e3e90df16142c485871a5e348c1ec850f0f2105462bd85871a7639c472c852114e624c40a840119bbe2234134879709ae379443785d30e8639643628de518d237ec2f8801098d317bc008c011126318fc2338e6e90df16142c485871ce23994290886f282e347a437c5890b0e144428a83d919f11e5e6f28e5710de1e5c3a18e4e90df1fa43fb87608f2f379472783d90f22107c2098d53085a38ea3c8c5850b1234249988cfc88ff21bc23f45ed81b207f42f5d29901f9)))) (q (q (ReplayFast.packedGroup 6 0x51ec30a93f0aaa71854354555183fe2de2aa7c1ff13a921ce4398b50aa27544c4ef554d9a4e4bec654554b902a0eeaaa4c8150d4d551e95e9152aa8b052418155439026492aaa0c1ff2a7f205c2cd915724b51a8e40a86a32a7b4944931553b878e0f1421d5539a9f207dc57f5537825613a2a9ac25302e60e541bb486d8eea059c43655338ee605a42a5852c90db21b43d348afa62622bc1af4cc786fa331a5ebd53307020e345eb553398260dfc6634e8d8bc64ed2438c80f0a223a3443854f395522b623fec7fd0ff6193412f94f3013207c23a7c4630e9d54c656c838f157d54be8bc889c84430154110540187421fbc3f38579280154b60a481c2aa570524a5d4aa995522aac1c38ac4a1c343841af552983ae167a381c7030601549e1c1838517d154961c5838519652016408880498eb036406b8c7495530e041c68aa8aa470e441bb4be18a8e2f82a90c1ff0b35547e33c85cea8c32a34549834115414e8e02a9460a5cf4e8c5504ac390124b9a553cac307160e345534ac395660e24561551da2f24482720c55b1c81546e09084e2aa3345e4a1784e49e8b3cf420b8f44aa2f190489a551595ee0cec579551393860cec4db4805900a33aaa88d05520c2103c828550f870632aaa86c0df22f213a2a79c09d29e5037606e882491b7236c2124cbd86fe32f2a85c38117a154265d18b9d0a222e3aa83c601081154167b182d51f6d540e36c82c2aa03203c4088ce8a9ff039403454fd96a60cec5b654fb898a1422a7cc1ff03f22bdaa7bcc951926151c64854f5a9ea106420f8ec0a9eb41cc20d8ec8a107420c837841d1d8953ce326825ea9e34c0c92254ef8c021002a76c0e502b601a2a73c5b329cd32c66778be5070e32c2a75cb3515ee0e3c5b8532f97d215246735245a48a4cbaa74d0a7217a105c7745499a95652625ecc37d07120e2c5ec54dd8db25372a73c5b50d3553961c4838b1821538e0308404a48331942878c5aa137490484d54e187ca2c9a8e1c2af2386077c19554dfa952138aa6ed4a909d1519e1e59466a9b7057ca54832ea9b3084c10a8a4d28c628e2870d0e126b5535e0a7832e99831dcc66054d58a262c52a69c331065153462888b4ea967157ca5954538c02514aa66c3e5299a166aa67c5f90c6553369868724a997008c20243b783ee0e241db54c98b7e171434d54c786560ca40ad9166a983530419754c589861422a61c3d909d953060ef8378a97f010c0a654bd855e0dd2a5dc575038552e61088215065152de2fc8630a96b17e431754b3898e4852a58c4c70dc952be26194ad8a1214140ae8404a9570f2c1e38504a95308541e586e30b9d529e8908348a94b44841a754a385aa3ec2a50c409293f0194197549d9fea10447f5549b8dc613a2a4cd0eb0a15525e2618504a92b130c8905493867e4d8a950c0e102aa4a82a48c77302d21e94436c86d032d523e21e92aea5430f9439392a0a91b203c2cd548b82be0cbaa44c7e70fea1d828f4d1e90b3152167b09485203101de7198076a90f25643d4548585aa3ed2453c3a90e4e229c99f5483855e0c02a40c1d50a7d4a869508480a8ff15a4276547d83be0cba90bc817242d51ee409859aa137204c2c94ecfa1363b3aa3cc41d082e3f82a3bc7fd0ff61fd4197836903e10f6e1ed94758e32179aa39c12703e1419e3d0879d20cd51c63c7892ea8c317dc1f950a1822612f27a5c15f06593d067a58e89082e3d0277bcef72142104485953bd8bee4ef27bbc12728c13dc60fb890b871a25aa0e3c90b116906767b884171eed066e0cd81c70339219e4048866a8df15d423a546d80c608ca1b0c2ef06c151ae5c783e5170d3fe616a8f4e9eb33fe47ac82d51f5951a68bc832e816b203c05a5467898a00baa32c5610f89518e0bf8378a8ab019c8b3538b80c6515276cd38b1d553b3e7758ed91d9d51861b182c4a8bf156c26084e28e9f2014376874ea8bb016c02c832ea8b70b547bd5459a2620f5aa2bc87d11aa4512a2ac31b0465513ea2794551d3a103474f5455882a106c7f0490f83fe243aa29c48700ce1012a28c1b72491513e7518fe708223fc246dc8db0b35513601a8e9ca89702c497583cea893047c1615447a20a2582848c417083a4242487c817257a243a862c7452189507e09284cc816b1454a0f859a816302d400180b0886710cc02e92c6a88b10e40414e8d9d1a166aa21c5ef228d510636391c485530444154482d841e20b26c0c5d51b014f3e1e093ce890b192c24251358bb244d2a16c731285950fe046942a9b37175c6cd543d807a44e29ccc03b2731489e2a39226a1a7018c869533d83f24cf2946c81525194a460fd929090cf0e14433543b8bb20f3a69dc1fd1a7527162a489c488f7175423d4e7785aa39da9e3c5f1278d50e601d9138a86f176488a53a587564e92065c57501954ace0fd92b2a43b07f490e49638476258a1aec38706b94d1e3bf93468a83158c2a0527983ee49e2935c56124d54a762b1929ca3430ef48d04961841a2582487c817121d15962c38564a86b50d4a1b8a4506fe280aa1bc381071a27aaa1aca3914aa0e1c4f6488d8baa2232a19c08d286319041274bcd8bb62f32a16c5cd0b9643ac01783f90a154c0e39c9302a85317e42fd8800a71f17fc9c752938abe4a4aa0bc72106214cc61ca92f384a64d9a973c599261a) (ReplayFast.packedGroup 6 0x11f20bcc179099214f2b4bc5ff03930a1c8b340ff87224bca07cc0f9039203faafac80d116e22e44af894b2bea1d42b4ac1df06e95a4e40581690a9619229aec0d926b948f606c923d1a415a46399832d065e0acc1a8568f8b324b74297568d809e175420e93d2ad170d148a956898e161d9ab43c72f0ed15a161748350a5d74bac0565683842609cab40c5c30b7618baac0c5d52b0159fe1a28b6cacfb16f42da8630acf7170c2dd8630abcb084caf25679a242438ab3bd30325f23d2aa39c3af02ae51ccb3ac72f065559ce2f085fd085618d2b38c483086559be01c818b016559b61d683af05d20afab35c1fb15394a8634592a0acd3547c3e356678c8219928c6c20d011a209209cd18d0271480e1059202accb16242c5842b2c8d598e6c184e2acc34bb44b3565f84da11d2b2ec4f126f5596e2ff86bd22c52a3e5478a9105362a32b2cc6c5097d595e97c80ef2c294c062a681f92601455e9a091572a9559563968504aca71c3437e85cea2df07e48b756478bfa10020bec17d2c8d5946ad28550ac9f130429e564d82fe1e241ba497192e222f41dc564b88c61d32b24c939226d591e0bc802e8997132c39894ac8f0b1e043c285ceac6b176cb1a56458bf61cc42e75643851e4be2b1dc5830afe58eab20d62f2c65112e2c1857f0122190c22543f58b0615fc2c0857d1a3e0fd468a561dac565874b18563f903e57f2b1ec8212bf958ee46888cd11c22304222800307a9589e2c1857f2c4d58e62698d6cac6f48b41ea563587aa48b4b19c6c50afe160425c4e038afe160436296311c0612e2b18c57f0afa1e6c2a7562f91e623fab16c90511a558ae2c1857f0c7e110a9cbc5830b024e5ab14c9050a31589e0478444ac4b0634b108e030aa1588e0c68550ac4315fc2c081130975587e222961da212244ab0dc05107d9575e2bc95d6ac3318fc2244877841a21da90bc1ff242d585e1d7872f100158560339616873f0e7c3e6549d8c4e18842e75479ac2a51e4a4e56178c121012b0acea71d3a103c74f561380e62a32b08c7350a15583e20a8f58ac1b3d5c16a8faaac1716f42da8634ac134b0416048ad915a0d7ab03c6df0db62002286c73110021b7c28656058bfe08ca369c6d50da620020a2c141028e039a09fc13f028a039a91ac0e12469580e345821912ed551e40b9546ac032054aa3c1ff2a8d57fe39587290b9d547e337951ea69307ec9a455fd8e5a1d82afdcde72236111a9a4d34901f957e631295f8a683204c9a055f98c5645a2afbc8190f894ade21892b6abeb1f6c35455f39df60b547824ff99ff23e4aaf8c72d0a154bfe19992feabdf1004a7795ed8c0a2002af5d4290c5d57769af95dcabd31a143438c70abcf20842cf55e584220a32af1c1fb2b1d4ac6958832e87d313b41f484e4abc3129c14b406180c2100aaefc1fb0771577666a837d1975576e0fd88151ab20ee2447c68704fe223caa9c80d2aa5532e2e194caabb31a14ac755d78742575633e87ccaba71f8c3f68764aba315dc3e655cf8c4618a48b4551daa3a44baaaac80d2aa957360af930322424be4a3455cb8e2e1f32ae4c351225d571e38595c5873a1f32ae1c70917f54af640881ff22a6145495e52898c4e18848b4405380a6379209ec81525120ed209bc13d000a04da9ffc81327fd57061c08baaab7f0ce45a84cad97ba32b41c38cdcab7b2eb46218387185956ee1c08c10ab73204c4048ceeab6f2f8c675854b19c5556e633854b176d54ee6858ccf071a2fc2a9cc6190d494e662ec9398a1a7048c86955018cae54e2402c80f1009531639894c4a9672034a8054978e62525a392c68b0e492f3601b8bcca8ab1e04a594f4b8e723d2a97cc60928a915063c285408c730e6431c447f8b0611fa86ed2fd25f13296a9d90dc9853556ca3d433d9852329419e8345193d311e9208c46994b329419c8cd29cbb121c72e55678d5a559aadad00b04723e22ad9d131079d56c611c8f8aab5f27744ea8511139d56b62fc85e10c6556ae44088b6a9b7536c89055a98bf21a6aad3c1df0a7d569648a88c49aab355446055a3801e02b2111c05504455686ab18b10ab3f0d145cf5585ab0a3a92a91c603045d490e129952290ef190c43b8960989f204c92186a6985330e4627833b1851567658e85111629562eac5954aab370abc8f3559982960122817c63f0c8240baacbcc391a72312aacac2eb065d564e7e58ea9046e3e3aac8d57f1d5153d630084870d35420ea7a9082ab1f562c931558d83fe07e45d6558ba4a255229d7c091275d562611b8f90a407015490155879e2a08ec7815585a02208ec7c55583844a0d3aabbd577069d56062ed9018aaff3e3c11d9016aafb013c0288f82a88300dca20557b92862222abcc3032aef0c541804e93aaea3a9c74982391d3155d6aba823d046e3e32abacf7d04763f22ab9c5d90baa405aab8c60322cd55be01b91c4aadb3fac7c0823b1d3955ae74d8fdb04763dfaab4c61927d9559e2fc95578bba18ca9fec37f2aad4f9e40993fc988f313c6258511188d49069f39240aacb0d3c173948aa0434084830823b1d75558e58c8515163955867d0823b1ef1557e19d8b4ca04f01440279026aabb00f48e255398bb245faa7cd53929f1556e40993f0a7db20549f69264aab34c34957555782ce1922a8ad515160553e6a7c8b6aaaab)) (q (ReplayFast.packedGroup 6 0x530a9c1d38328654dee06786752d054ce610a8213072e479a97ec2d51fbd488633e8272a3d301ecab551db8ace139a4e6c17f1399476610a82130726479a878c693051941ce30b8da290ff1b1c43f86f49d93007438487ed2bf22fea6d1c1ff1ae31a144d94bcf9a162fc42a58d0094ef082c2f88da31251298601e8a6094d31cac3054a61a7f60f5250ecc931a72321250dc80b27d20ed24fcc817269127ce2a68d3893c709841bc49df803a1e0c3c3949c93b700dc89a49d7870e323a4e9c1f903ee07d456949cd842a084c3c48378939307dc0fa899693871adc13949bb8a9a1e9a4dbce11076526ce40a93f4935b26b4760841720e526b6208840f1d9126a62ed83d4928f105c827462d903e18b2451ceb9081e3af244fc411083a416244ec48d095d17ae06c85ea8b971cbc19645c78efe0e5c8ec44f38fda1f2219dc33b22a50f2e391937a879323cc9ba43c783fa48821e2c68b29990a6e3b98946805b05ac9154025819e5b2a00ec025005a0f1400e83c707920f2c27985c7113a52ac28396e90fca1fb40eb859f0a76138c272812f0536053438b82f713f2544c7e3429b879613cc1e285c709ca5ba40a495430b8e5ba41e383cb113a13cc2e5802d078a0b0c27186390dce46942e396e913be0f1c1e585c70a0e053c44e89b7136626ec14d94171146227c6b8837d1385171e4d485c709e626b453b89d713be144c24f89c8935b13cc4d689d70ae2550a4d6c4f32696275a4d4c4f3078a0f2c27186e70b8e26a453b87090e224bf44f189b313a6270c9f5833f135926a628889de93131b4487847dfa35a13c408c86d12c5e12f22a1c80b269113ce27984a10a861f7cb8444f38ace276c27989d70a8615141e283c70fbe10ec251848f00d626240fe919d1242249c42a88bd01fa03642b985752de2270a3efc50f139116e640a86a889e7159c4eb860d0a8615142dc898903fa467448d93f30d0e29cc28784f30fbe5b9c2ba89f289e7143c2a293ff0d0e13cc3ef96e70ab629823efca1d091e286a279c67f0fbe1f5c2c08545078e0f240b48bcf09e620d4068848d0ae629a48ed89c28b73128c2dc45438b8e26a41e394ab0fea0f241e5850703ce12340ef87ed0a865c1c1d4871d2dd215cc2b391e913ae277c4e989cd2dde278c4e4880f0ee61284b5389db2672246a8f4d6e913ae14544ef45c187164a6a2dcc5b90b8244b28edc38d102e07e40b491e90b3204bc48e91db12b21b9cb8149a98aea26a2b84c56713ad5c1e1e383cb113a26dab82c1f702d2065ab81c77310161e922e3c5c70b8216e42e589ce915722ac1ae5199a3320f42b80c1e510015bfe3978328a1e304641aa82ab21e245f2a1cd109118250e2b24c17306e14e0e8829648997321148848cb897b34e0c5ec56f9a24614eab79c4df26b1009601281092de5009601296f3ade616e41e285c1078e5be44728ecead2b0abc19483270fda5a52b7ec23b1f115bee27487c309c95be6b7989c8adef137c23a56f58bb2259ab79c49f078e0f1421d86bd13b6275c40996f32a42270ab79c813078e0f1421d860d1242252c3548685091e2732b78c9f324f229a29f8c81326821a149f842218bee0882876c7ed0f8d29c606b8a0583fa43b42cc49f993f229c45025231901a0364342861724615bbe2c189ccadd75644ac287a12ad5550e2e585b9078a0f2c27296eb09c52a0686b828c94e329c45404a77805a0f1400e83cb09ca138c388814c94e3152453b49fd8d0a550a344d31310ce1a224fcc9f90a96153453849f993fa151c4fc56ed855e0bf2b75c1490e35555628a9554add31cb4a5556e78d320f1c1e480ef091906fe0ef81d7037d4bf60ba92fca52f4b5c94b92be8f9f03bc3e756e5855e59d28fdc72f065247eca635383871a2f0a5eccbc317b24e0a916d22d097d5b8e5ed8cd52dc322bc65556df91563dc2b6ed6dd1eca0b4c7a856dd85a20b747dc56db966e145459f56d98a2a0d044875205872a4812b6bc2af06a15b560fc854923d15b4e1c0935aac1b305cb068c3aada3027c22b53958c0a1cb49ca560da61a1c92a43d60d1fdd43762ad90dc92171534485838d290e22d2322c6450c8e2002b67c3f729b71ce4a6d56cd8cf619c42e756cb8736070ab64c2f706a15b1e3f186e4ab771cbc9a950e190321da2662c8090a9a4382658c70f0bcd2f5665895bb17aa0e3466255bb86fe56ea9dfc5b5277d5b160ac96aca9f71cb4a7d56c38fea1f9c3b45573aae63fb42e88fea8e0f1bec38385cead83402c3a2900ea18b431486056bf96e20e145ac559dab3a2c62b5ec1b3297d4bb68d0803b25d95aee397832ead730bcc0a656b7878e0fdca4a85cead6b3f243a18fccad67057c20456b1987a0cec615447386aa11cc12856af9e2a06347b05213807a484a97bc11125ed5ab63968508ad57094c14656a982d22f3ab53c1f90a921662995d47b123e2364995548d83fa5232908d211026d522e39c948a993b32749bf56a584b61e1c1bc56a3809e5a8a25ac0510786233441284b526f559e6b3c91f6ad2f017cb4b56a3846e01e2420c8410c3d5a862419614ad3f4edc1308374ac5358a4469569d8b7e16dc317552f8d7a18daa93c5ff11c94b7692f80f8a31f54bc8974bcf83f215248c792dd0a592f0e5e18bd92a4e2f3ab4dc4db060150ae047942aa58b1624962569989ea) (q (ReplayFast.packedGroup 6 0x10f423891d5071228a4509947d1f163e148828939286e3e0426e969a94270c2c13a854914fe27d6253849d894a0a5a238c461143226bc51b830b043208447bf8461143226bc51b8213061608641088f7908c2295410a821306e205cc5018389145228644d78a3704de0c2c10c833908e208447818f7d1f22062c17b8f4c88e30d4c8be88891132222c4268461042a28644d78a3704de10f4185821904223dec78190ff2039118610a821306e205cc4d7830b14264fc49fd821908c227b419c8471042a084c1b9837102e627b4405849d139a27dc4d793fb03be07540b087e30eda1fb4947852d0962502c1dd88b7114a4cfc28489f4a81707ec083898a893b0c2c4868911112222f491a9153077627c44fd81fb093a262a238c21504260dc40b98a1327e226bc9fd84610616273410c81d506e61f8c1a9827308ba084478184711f094a3e94789f69f0b08441098f7922fa3e12238c9f70422502c238928f1f15502e445884d0422084c7bc8f8100764e02230c30b042a084c1b8817314264fc44d793fb04320d4c108940b291a09ccaa184611ef23e14781917d111611c44268f810076407618582750422084c33a829701e64ee4057808f2039550e109838d139a29342a5830b042a0dc40b993f1135e4fec10c82111f155236137947d84223e3aa05c9cd071a29342a582130cae09cc108846d1f154fee516838d13d14fc6505838d13c9284e18593f123aa086450953f1842a084c1b8817306e61db44d789cd145a28c49f889e894270854109837102e60dcc3b689cd1416284c4f293f183ee152cb49880f254d4a3e2a285470b3e27ea929c1f7254d47561088f7e935f0854108821306e60dc43f6947c931b15142a38a1302ea502a407c657014a09ca367c2131f2d17ae30c8ea68617550c2f5830b149d1b2e19883b286170e941859543135e4fec2f58a630b060a3c4d080d903f60a4453c881524c622ec45988b910ae23bc4a586cb14290c2e2f59543135e0decb178a3f149e0e041bf8a7f061627ea2f5c9af051e17ac94785eb131a07f4367953f141517ae367880f0bd6183435e95410d9e26bc9fd899714964fc452845eb8d9e203c108948d1d260cc4487899703fa26bc9fd8a4b23aa294440993410d0a17ac49096fd24a55236367880f135e4fec108806b2b6a243c4cb8a4b03fa17ac8ea881314a1340e11b8f88901f203c3678d03102e548449388bd042a08448a9895d06625bfc4da4d03935e0decb1786cf0afa4fec4cb8a4b147207f406c83a723aa2944409934112362484474885512961b2a407c6cf135e4fec681928f101e340c947948d0d9e08440ff88170b36249c45e95b522a54a3e4d7928f1415340ea468d03135552362dd92938b861af43184d038d9e26bc9fd82112dde3a4c198890f101f265c5258a53101e5234490894b1a064a4ab77c6cf2a8626bc9fd821100d656d448789971496294c0fe91d5296617aab41c5732b951b3e36789af05222762af2c7112c7d56be2e682150b76172410885c3291652ac1a395aea9570854108948b0b9a16ec2e485c32dfe56ba949c29114a11b3e36789bf135e4fec94781ff06f658bc10a821104265bbc067830b04e6195c23594ab21b2435c19c92b113694a3e1bd962f140e0e041bf8a1906162792367c6cf137d48be3848766924b204c342922f25ad1b3e4d793fb102e496c94d88bb1172151442b894b23aa276436780a504d6033c947898d1336262c342854d0a921aa44d2899f0c2e1df449289a2a51f26bc9fd8211251e036407c80d1142201acaf2956b0cfe2a0630686a88d9f47544ec89af27f6550c257925b1172252c45d88ef25361514459881703fe1b3c06895e50fea19fc3f786a92b1e183432b8a8101b2284430b8a65004600a42e485c300360f64ae1847514ce115c95489f1252601ec6524a81ad0618343f7867f0fea151440b857d135e4fec01485c9131a266c54086171326268ca4496c305ea0f64ae18475134a0e8c21e845726c211f4949940189ea2672367d1d513b226bc9fd9543095e496c45c894b117623bc94d85450d9e266c93993f5087a195c961c3d908e91b3e92d88b9129622ec47788571166205c0ff83a50afa26bc9fd92c313961b2e07e82150422084c3428d21266649cc35483bf0c1a1744307823b2ac23dec43b86cb0d9e24ba961c9af27f628443428d210d520f8c1ec92c2a3ab0a444d74a81935e0854540439f8e2e0e7a540c9cd2c5e267c1bd929b0a92151c4c5863913490c2e10882130af250040678a8086130d6c184830b23a95c3638e832eae17202c9ad92a5147e27345375709874229fab83c0d926915bc64fd837f147d5bbe4dc837f134d5ba64cb899306fe262aa55d6e92dde292c52a8685070a313ca5585452a595bbeac583810d0a299ab74ca3b14721a14ac55543894e550ab73c1fb2a95550e4d784a50ace5b9caa196e90b3d45ce8b9861915055ba610a82110426075c0ec92b0adcf127cb7385bb0b8618cc00d802300fe08441a78e9313555b9e2dd85c30c6648ec0ec95e52d865224b65c71106915a9e1a28617136558be10a821306e20dcc0f087ef2bc957661089587ab0e39eaaa1c2150422084c3f287e7065e544e0f3828ca99b4d341a854ab944628a41c08a20a82f07ecaec53fb81de1a64af253f58d0a55229f4c5750292) (ReplayFast.packedGroup 6 0x479c18586cf06fe27ec23882950ce65ba413980a5252e124c4f8447188e20242254c215042602448f389b88937085410891532d160cc4b7f8a4288ff0a54238c67d095111864f6854d149d0c36230854d061911864fb854713f50c362a58a6e853722e44a588bb10ae0c2c1099549101e4aca0c9c76d0ee61dd4a6c4165916645c445d83ab01ae07ec4bb830d03a50246230830b012205945058a19140e1dc414a84a90eea285c32b928d1432282c3658a150ede07fc9534165812205942308193030650d42388295061612a432b847f1472294434388070936152c14d449b81e61b2c527854d03f233144369287272600e467e88e688ff12a432b830b04ea11fc4fa9279116a256445988a903ee202c1e0830b041228fc53c970b0eea0d741af86870d46152c3d186c70c864e4c308860f257511fe93c88b9129622d44ac880b042626ec2a687730eea290451e93f512f2156c81a447188c2064c0c1943501220c2c52a829509522a1432b928c83270244230830b018e064c52a8a4514060a5425486cb150a195c53f868703fe54ac514837d2b1d064e04880c708c2064ca1a847114720e14a958a2288e30e2c1c087a6832702442dd85c303260946251912c83270844084956a81ef553c4df409188c20c2c13a8213052e4dec33a8273014a02444f68a0308e227aa048c9e108c20c2c13a829726f62444a1a8211012203dc035849a81ef0c2c4cb80d71472059c4e4827504260a5c33a8273014a03dc429916d12b227d44bd409188c20c2c13a829726f62444109867504e60294a1a81652d26064c367864301224e4c87b8250832749e445988a91176215c435969313920f04185820908fe059c252835d06be15340c980912726268408888e101ae03dc037806d10552446a1a8a0b1432281c4f2847f094a153450a4831820e09ca0b2c6cb02c9126e35e956a86b70a542dd85c30935066e38e94d682cb11840b2819b06b629fc1c08a3e86b7066ca1a830b04ea0d6c2a28831052e030c9ac817512220e041be952b145124465228547147920c69bd943486b7066c109835b052a270c40b81ff06160294418838125be264a418c30b25be26921adc19b0ee20c2c13a8297286a030c13e835b148a0e2c3d3d52b14410d6e1c0837d14ea0d6c514477194320e04503435b902e07fc1c0877724fe244448488bd123625742cb95af146d066ea1a8a551472293c1c288090336288c1ad952a84fb05d42b1935882cb0594230827d14aa27b451c8a4f0ee2066e18582750a8a151c526817526f6066a3b8ca5510121dd4109835b04e6195c9ad896f116249fc526855f1fb10d6e18580a5018629c44cb427d82ca118413e8a45140629fc94d925b1172252c459881714320c2c109854506b6029413987710cae0a549b28a8486b7205c2be830b0756085410882130f4e436478d8f211e46086413c835b146e5c3449747a7902e0c2c0619291134909f60b2846104fa033c052830b13d6031c238d12b131509f60b2880b08e222e44a5830b042609cc32b827d0cea4d944ff427d842609cc0b28471116a256413e876f0a8a085410890d903861dc49ac87a7064e0cbc39787a982920d423d3c175061608443d3821908ba408a3d3ca330a8e28c23b8c21304e60c2c13a80230422006c14b86b523d11dbe185827513ca28544c6820126f60a5a238d25b13a909f6405816508c20c2c109827d0f4e195c13980a5253628fc4fd80c3142509f63ba929b147d066e9ac829682cb11841858209030650d423886cb0f5207340b3816502c628e45038983147e49e42a691d1116e22ec45988b5114221ac8b8895903361f5c3b8876f04fe09f410c821d04360944515888b110e52acad78831125a0cc451086ef02660b920cdc80b042a084c92987a50cae1b9c13980a5033604bc52f47a988c2060ca1a84710d961ea445d896f24f2293c4bd916d123a4c4a3d4c461030650d423886cb10d61ea445488b312d249e44bdc2131472293c3ba8809267a203c4dd47a9924611840c1943508e21b2c3d49313149d1ea64358215042649e445a8959135e28fc2a6933d12f6029409782730cae1ea43738a5f86022884513d2fd1f5126be93c88b512b20d741af830b0eea202c435821308fe153450a89af0f46195c13980a5018e284e89589a0935f11fc2a681830056006c373879b135e289c97e814d1ea926be37381f706160854109830105fa04bc0c980a504e619d48ea8a79043209e43518a330c2e0d1c53e46cb894a0c2c13a95e089530c2c13a8213095209ca24dc4ad0c6511fe93c88b512b2202c0b382132da6203c324447188c2060ca1a8a55148a11c494d8a7f094a295494d8a7f06162a14248926514ce22ec47792ae88e3059c52a81f7042a08442388a37291629b423f8a7f24b622ec477830b2a7e4abc2878a67091e297a23fca5508fe1244533447f83ee0c2c070868b0756085410892af08fe23c40a788bd0d960c9a238ca5503ee2864185821104320ce481183b3116645c491a8a6708e2113453a44718a92124453f44618616085410989cd06e60dc44d7876d02c205cc2308a55143228dc53a8a03067207dc10c84710936284c297449b861624344888891117a48d48a9954b14ce29fc24d8a8488e30c2c2308a19135e28dc10c8a55042a084c1b881731406273453a83530422))))) (q (q (q (ReplayFast.packedGroup 6 0x61c1858275052e0874185821904f20cc41a784ad2b5e25744df42798b9226d210ec30b04ea061c048829707360e7410c837b0b76170c10e863106b617245198a2d146e03044f4421d861609d449f82968437086c4b488a7030e21b4185821904ea024410a80230422170c1ce839b052e0424749959110ca576417982f5011a433c13c8a2d1492522c1a38407043909e6185886504f202441088e9305ea0bcc10c896f068e008c2e18211042a0c2c10c886504f225bca45840701220dec10e8a5914b627bc30b93ec843b2194320830b043a08548b98fb520323d847fa897f13c2277436386eb0222480a4b7c09106f628bc4f495691469086e4b481870122084410d8e9307360a5419889bf01220dec70883b31176215c1858987138e01cc48c49698b76170c47248a784da02422e4c21504220d1cb7f421b8046006c14a807e830f061c10d830b04ea127210dc4a7030f26fc10d830b04ea25a414b88a710da084410a948b066202441bd830b075617342dd85c90b860d4407b87a70e5e0ecc0a781df03ae22dc45d88a110ae26c44e789d5130e1604aa0929b0a1e035c9598545138e074c31681870dce269c92682e492d30a544ec809106f6086c19880f7076622e44a5830b0b72186425189c6810b02141d1495d81220decaa08a7914fa4fbc30b95f4914f0d2410dc30b0432229c50f821b067e28b210dc8a7061608644ae89911302287c048826d10da086c10a802304120844109801b12d255d4749807f12de27a47e58f951f4e3c1c04680a907b23ef41eb882711820a74412496f8616264406b8091074228b42a18a3692d30c2c13a937092bb229c1858219145a287c19f8211122202441bd8a2d052a28d440a83b51172252c1858687150124fe1088910914f085410896ff114e0a54b3d891182123a4a453c2150422006c011807b1d2616ecb7f929290db09ac04848658422084c429d5611d290ab636882ac905707b46f082391b65203e0f197008f4f085410896ba86af16dc1ab47a3868a41ca2dcc6870b711e4601d83d0899716fc26547718efa51923b7c1ff22ad1b3e28792a0861f1ca418746a38e620c3a32ec3472dc9192640b95208c8707fcb3544a9902e56e224dc3932b3511c608f966c81cf007413a830b01cd0f1672084ec86af16fca6e43558a96524219dc50f07890c3e2df94ae86131604453429b841a4f3a0b6c5d90cb902460b6829b018602441099220853709dc9bd816d861609d40b6829b052d05b6048924f02d90a6e252816c84ef0c2c134c275052d05b613b82130122488410a82130122479c0b696f1061209a418580a5061e0dfc1c48a4114421a1c06396e904de0a6c69d833b0a8a571c521430f820e05b410a82130122479c4f5837d13ce0c2c18489ff0d0e5bc405282692dd209bc14d8d3b06761514ae38a00861309a40b684a9042a084c04891e7061619cc14a82732dd2029413b96f1061227ac4f2835504320ce44ae88b7116622948b8830f0fb625da184c30b06fe281c4ae88bb10ae4aca13bc213012209a40b684a9042a479c18582111472282c1aa82191ef509a64df816d09520854109809123ce0c2c1d582112de215f4351881704d209dc4f589e913fe0d5c1be868713ce56bca3d891b124e24bc45e871d29a6454a13bc215042602448f3816d2de209a440b86a306160dfc1c48a2b1482288434395af04ee195c9254277842a084c04891e702da0dfc1c48a212b5e5bc413982770a8a572a13bc0a50616290410a82111a761e44b74833102065bfc503967b1d2509a610980910ce605b410a91e7042209a44f589e913ca0df43b789e72b5e1e4419883452dfe2802134c213012219cc0b6821523ce0dfc1c48a2b140e28843b7849b2b5e09a20b6c215042602448f3816d0c9209dc51589e9145a205c238881b0ce609cc05293fd0a8a15243e5877d146109de10a82130122479c185821104ee190c503427784223dfc25486490d4608547d4830b043209dc13c857d07560d64184881714151a8e0ff81f913d919260b68a330616084450a864384323dfa23fc72f2b8505b60b68a4f13f60854108948b14d616040fb82130122479c51f8167061619f413980a5018e268406b847f1176577c1d9881106625bfc53e447f81220c2c1d58215042221ac0e98199029e190a0b6c215042602448f3847f02c2192433e8273014a031c92d88bb10ae1a8c4f5898b02da4b5c4fb926b13e11a8e0b08215042602448f3816702d2264c51e92d724d628ea324ca3902ce27b223fc30b095211fc13b91d488ff0854109809123ce11fc4f58a39102e19f413980a50ede192223fc57d042a0844048830b075609d4109847f0d9e0a5c3398273014a1dbc35189a703f220d40a7832f0ae64b32351c865116624fc351476f81220c2c13a82150b86151496687cd298e1c5ca0146cf812219f414a857d01220c2c1d582150b7608442e1821304e60294081956b0c625bfc39780f722c60cbc3e6814f0a8a20d443288b303321a8e92d89ec88ff024423f8a0b102e56344f2857d01220c2c1d58275042a0844109829724b619cc45d827303a602940a793fd0c870cbc2a292cc833715f418583ab042a084440b925b117622cc0e9819b125d12a62548a4f08e202441858213052a19cc4cb8273014a4a5c2498a4a895312a410a82130122) (ReplayFast.packedGroup 6 0x279c015816703fa15f418580d701220dec1d58985149628e434589cd26720e445268a55053605a42a493131012064c098922682cf02441bd830b102e4a6c92d92910a8a15342a488bb014a23bc0b38a3b148a28f4957881b0ce61df43b8843d08ea135429d4167939a4ce453a402b81220dec4f5802b139a280c4f6830d253504c65619225123625fcb6a863f125e1bbc098413382ca004c4dd898b1342059c4c941318dd211842208133026217d49014167939a267c2a4816901220dec99c8391132e26944c78817242e489416d96d482cb004c4dd809106f60c2c1d5816b1316266c4d081f902ce160c07089972a82496c94d88bb0a8a15342a488ef03a626944cf92af0e4a13dc3be843d02c905ae0b58013139207f418580d701220dec40b954124b64a6c94888bb1166215c477917101fa006c01989e51422059c2a48725246a4e944e7841509ee24fa0b5c9bb13cd059629d84c11339004e4dd809106f60c2c009899b1342265c2c1868b102e550492d929b117622cc2a288ef255e1c9421e86c3134a151c4cf8175139a14f44c984c128024d82009c091106e239cb84809100260e845334013861602441bd88172522496c45d8857123200cc459917111de4a6caa0868b255e1c9495f9235011e004c29289cf0441004e20a8051078202441bd925b117a205c0fe857d0616035c1d5820912e613d48a288d711a2004c470939302d6066c0b289b491cf02441d08a54906f27844f389c901220dec92d929b117622cc2a388ef22e2272c110c30b255e1c9495f92352726239c41b801b0441279e00d8a1493c302441bd830b13c2293c531880b2bbe22cc8b8960314292786185809106f620244e4954124b64a6c94888bb1166151c42b88ef22e2246401989cb139f4abc39292bf2c0610549c988e710864f02361c3a101210a6e185868b0b06279c0fa8a2901220dec1d583a314460d4c4e6880b24f2289445d88b3116a1dcc2a592a5116223bc8b8892f12b21e942eb926f0e4a4afc2fa86c30535272600d8a0a937712944ec49b98d0e26ca4d8c1eb03de01a24c6c56302ea26324d7c0651cb1269e31586250439268e0bf8789072252f24c8c4c709c5031610080c50aea21b40de498d8402487a4c3c2c521a1260e10b91c70bfe014a4c0c0ed005d1c562b987cc87270e4c453825b0e2a08720e3c1692456071c7b8497f82d207e4b47497b83fa488a398c50526061cc416149798b8617fc2fe8069005d25de3fa87e70ec525be2ab859f03ae4c624b4d23f2aa525761d081c2927f515c11040238bfe0844011474f806a01e2300c6012bd91c1e1a0874f26c5007600e870692230074b6648a7803a547a44cc01d2ca5225600e96688f0b00743c24889803a59120bec01d02f9051600e814490db007496a4865803a57e23d3c01d25111bae00e95fe827f007409f46cb803a4552346c01d2b9d173e00e949c8b9b007497845c9803a4d3a298c01d26490d6e00e91ae86b3007497240b7803a02da1a5c01d0d190b8e00e918a855b00748b442a5803a43a214ec01d21d500be00e802e843b00742e7421b8aea4c2a0c3ce1316850376af98f1880ff1b7c29884cc8047007488c86512ca5006e048807f00460c1400d82f5069100ae0489339074227aa00dc023060a01fc048801b07360d2200dc07f030e0374048802b0422006cb5c8f4c81ef353444b8d9a81bb008c03f8091030e08442e480dd073a0e447c8807f0662061c10889bf137227844d39279116e22cc44088a906ba04443638f89048208fc9d4938c81bb0c141a44023854a0844048818704d63c0c10d809100fe061c10e83490f4e084410a948b04d60d2c1ad8023012208541088f7b1e9a044406e9369042208547bd82131ef217340158353139a4dfc26688891f0e226415640dd84223d3401c82131ef2060c86684db284e3e02011c07f06b61d7437383490f4e053c10881870056006c097814d09b21384a668183004600ec7c04023812201fc07b833106f6008c1d989be8047024403f8331030e0dec011801b116e22ec45082e301ba4f8c43240dd86160eac1048211011a509c64e93811be6409414e8359108a0f0c06e81d286b702440c3802b0422006c2e4835b029a0e840db89e10d961e6c7c546cb84223e422e4c2111f22118610a821128b50d6e1088f4c8697086c03f81871362087639e809104da085410882c905e60bd4a3e821d1ef50a960c3809104da51f210dc07f0662086c529834b116e22040c38211047e0a947c4434b81220dec9f783b3150607ec14a89a2854b01fc1988187061609d445b88b3110245c41209235083e299452d849904f3128414b421d9e9a3e4408886c70bae225210dc09100fe0cc40c3837b0422086c516834b10220ed417a88b71102090411f8f910e865bf210dc1870422086c36595af1f11086e1a8807f80fe061c1088f7d13ba0d144df407f842a0844b7f89b5030e08447be807f01220cd419c899714460e741cd8a55042224444f6830b052a2944343860d06b611849ff8a4e80ff02441368187042a008c1088213003603cc10d82791ef23dec7c782a500fe10e421b84312b6a3e347c0821d1f050a9610880f3061609d49b88e9284f30244135818704223c0a10ec5ef077e4e6446091050b4e0a949bf421b830e08447be4187830e128410d41878436)) (q (ReplayFast.packedGroup 6 0x1bdc3cf8dbb05e609c20b6c8e70206085c2a287ff0fe21fa44c180530bbe1d7431a840b07b2187c6e084d909f605b46bd810d05ea47cc4e748e78206085c3ff87f10fd2239c4f486e71306014c879875d1b820f6431a49e991ce15146e089cd09ce12c44da49cd9bb2040c10b8d8f07b2135c6d08dd31a8a13c420a89cc91cf0b241e6861f02da37c413894071b620b4c6dd42718206085c1e6854502da24fc6c78dd9081a37c42ed83cf118e250c36088e713d237944b287431b3609c46f549e98206085c1e68545127e16dc6c78dd9081a37c42ed83cf118e250c36089e923c9239e0818217079a15140b6893f1b1e37642068df10bb60f3c4618829118e250c360869d0cd6379447389e98e7a366c4c2c26d1bd5239e250939c8cd7364c731416d879a187c081821704221ffc3f887e91306014c26c86d70bbe1d746bd8d8f1bb2087438d91e5081a22fc31d866b0f1a1a744628deb127605b230fc103042e15143ff87f10fd2138c4c180530bbe1d7431a84a123c9146e0c6921284a3505422b41039b4e040c4c282511bb2187c6e088e71bca38ec6e3840d0baa0f3c46088cd1326374c27d810d09b235ec2a28a610a3647ca30fc103130a38ec6e3825109aa374c27889cd0826379422c875d0c3e37324e6c5890b0e33e422c8972930b369c08182510b0a16242c38d45009e37644e68dc109c213546bd8dd3022600d492287090eba2bf46f289850306107c03c8e3f026927366ec8d451b4e040c12885850b1227344eccde50eba49124e6c41b0e3e4d5a4cbc75d2a5d263e2c4858b2c8d239e128875d020654ba30fc5850b12161c278852111ce145468f41ef9bf616242c58e2f1c46107c9ed8d4a820707bc08143f180222732081c251131e1cf41f88de51b26369c1ec840b1b8237642ea83cf1182230c46688290c3e1c7c4cb8d7b002213640208d671ba6040c4c9807b00ba371a4cbc3d90a8a04bc4cb84e5280e46c24cbc3d908162764a03899693cf151c5da49978a8a37046d891f30baa0f3c01e92f6931f09440f587f706a20bac4cb47fb807a48420f7c4a109461fec0f7898e93cb0a3414b49e18eba4b624ecc3d9081615146bd8dc11ba647cc08989cf807a466409d43f187b2102c12885450b12161c1f883e9021a35ec6e0803d117e232c43189cf05920bd48f9813a939f1fdc0f5854507b20fc42729407065e09443ae834c87e3273c13783f0939f094426c83d90816369c6f58dc11ba637642ec83cf118223344d8c9930fb2371a4c9c4f12289253606794be87e3094426c83d9081610bc1f88da71bd6371c6e08d671ba637648d084f11aa90fc612882f70eba177c35a91630b7e19f438d42519326273c4a683f10bba151449f85bf04a1264e4ec89cf13260f8c4a683f10bba15142c2858b00262784a2289b104de117425784e3127e102ca0381210b7e1b04318873d03de0794132826d014600bc0188df11b8236c46dd82d3238927861f886b5129927668d489cf88ce0fc24dac5870b12258c9ee8dd29327371c3ec894c91f75864007965887e30fc43f487f10a8a1f144a685890b0e37c46d38deb1af6175c4da820b0f3627244c98dcd11f60f0443a88c90fb2371c4e78dc109ae374c4b98dd909e234924e7c3cf081a37623ecc5890b1617f43ec49939be237ac3cd89b50bae264c6e3842f2809264e4e4820b132527361358d6687e325340978df11b4e37ac2eb820b0f3627244e583f11b9a27346e38993877e264a4e6c545298650121f8cdf11396082c6f588fb07e1272e36286c71342374a47dc5890b1617a42fb8dc70fb310bc20043f1878227246f885d710ea24a447d895307e243e46e994070fb1272631f86411b9a50446d649bb8962139a134c6c704d1269639e952e93371bdc2d6913e929b37944d28469129a35ec41b8d931be2266c4da8dc1077a098c1378dad238237aa4dac6c10d8a360c6e9499b8f3e09ac6dd494d9b8237c42a2812f09d6266ca0388cb1b62218c4a6826b23e526962a287f10fd216142c481dd03ca1fdc2c3896507b237c46b38011031a04bc0de84670f8a37ac3cd8c0d0ec233fc6ec49658a8a37c46e08d67002204bc4b284eb1343501c6d8499f95662ab42a38aae933b185430c8bba8dff1bfc5fb499b8baa50f24cbc32f069d264e2fb913c931f0a5c4c5c261051926166f280530e3f08ec6a2470783fe144438f870692ff382c2788e0892e737342908dd292c735ec3ecc7d91be124feb3184ec91cf16242c385211a45235e02780511b1d20de2e98df08e7f1b143638e29280e381a398c5730e12477a387c0cf03851bfea858bda8ddf370c57a838115ed1b0e33e95c68beb19b433b86ea89ef005c8e64473807e4b8a230c70f0dfe08721d5d2f926050c365c4851117010a6e36385d70f3a190437b8953220a460c2394277823e5af2134c5db0f3620bc1eb4221858e0b0c177936684131cc40ac85068337177c3ae93b4826322e44a588070d0e4aa49b281310d51064e3968764805721e44148963060a00aa0b5c5672985004e009849304ed059e40986a882cb152c0e34133a726442487d41318cb61a1c0fe80d7102615f41d588bb1166248c42b91712682166407e80fb232609fc3c98033083e08ec04685f1125e1cfc94f402ba6fa187a009c01306161a7413440139376276400981650266) (q (ReplayFast.packedGroup 6 0x376446b8d45082a0fc46e983371b62029c164899327be369a4c7cdd911ae351420a83f11ba613c419b8db100a637c44e58117014e0b240048ddf179a230446688f3132659748508da71bca35ec9dd81b7126107be20581ef1bca263c6a7841b1c4526164d88de492ff359c138801092c738cc4c948d787e2014c46b8117066e0b240048ddf036e01044378db091af13a43f8c00908ca377a029c117014e0b240048ddf09a21f0c18387f103ca258c0cd8de500a6374c6ec8dc1007a17541ea88c11196233442189931b8e394c38fc71f1a8a235c3a74963866e36c23f8c0091bbe136c20580a70b0a16246ec89d903df102c20c81ee83cb002426d8dde822f045c3f881e51bca014c1f880091bbe16242c58dd3060e376426d8dc1007a10642ea83d5118223344c9941b1b8d1fc66a28dd903ca379420f811700a608ec46b80091bbe137c26d8d7b0e9e210c465888d1b81079608b80a7066e0b240048ddf1b6215cc0cd41179be236ec19b82c90012377c16e8db11af6047c08b80111ace06d4a5f411792fe370416e8d7b066e36c40538dd90fe2230446681e51b4e17fc18a91c9022d1fc62ed83371b620b240048ddf0b162f346a28041086621bc6e381b5081a359c3a0c03b07a907966ec896312fe37042c581170866371c2068992822f35144b1897f1b820b746bd83371b62029c16487f103ca37645e688c1119a045c6d38315221639c498241179a8a106c4d841159a6e1b14004857b1b1e05b402891ad097a0fb428c80750e82045408b80d903fa45724bfc2dd0e8a35ea4b1cdd307e300246ef84b109a2134c4da40a7814e36d219bc33705a60b441838df0866f0a6419b91b1014e0fc46da442d882a27b21f8c337025e0a6410780091bbe0fc46f2896309a2014c6ec8dd30da225fc2168d450e3e013c20f874f1086232c44684db1b8110b66e380091bbe13446e983c31b2616242c5842d27b63704205803d0baa0f544608929139226124bfc41313d90fc6097829907e125ce54e8a990a222a8219bcdbb066e35ea1f8c9e112c50cde0048ddf09be0fc46f881b709a60b246e98dd904d6359c26e8dc10bb600ec4988271066e371a498c01525e91d1600484dd1bbd0cde20696370a55029e6ec80091bbe0cdc2688745014e05b42c58239046e37946e98d4509e210cc6e34745814e0cfc2c48b66866f0cc4053833f06861fdc3f4876516dd05b66e984f11b1d029e0b687450012377c6f880a71b1e134c6e983310fd216243fb8dd90eca13c43a38c5a82db029c0048ddf09a216246ec8dd302da363a183c0091262377a0b6c4f11629029e19887f703d6085c19680a7060e00246ef87450f8613441648dd91ba635ec1668db10db20b0c01084db1b820cdc2ef8271276a371c39e816c866f0cc43fb81eb042e0cb43f48769066d1d166f882db1af5029e19887f7014e1fa43b283310fee07ac10b832d066d05b620689932c5a46b2053c009014d02066448c8b0a8e323a004c7451b820f6400480810fd216142c487f70ed205b23a2c745007a00246f285d51bb210644bf83ce92cb0b548ff4745801237942ea9139079a25cc029874512c925ce0408db5001237942ea9139118620a44b9497f810236d44618829001237940088d670e8a25ce9e38dd88e8b02046da88c7128600246f280531be21d144e58d9b08de37aa49ed10911e646aa473c8e7007a00dc69f48e79b0e00d46a543079b6a35ec16b8dba83bb374c9ec8d7a8013002421781dc801300246e342718b12162c4fb400993e207741ec80810a8a07ac2c487f70b0e0024a03832b04e20fa40108973127a361c70382cd11ce0c1cb028df4927b0024a038db104e227c449e82cd1af524f64b9858903ba0f642a2858704e20fa4010810d010207ac3fb8009280e0cac4f8840b127a58146be830711cf16142c48b3116a2239ca688b5492e716240ee83d90a8a161c13883e9021a0024a0389f1081638bc7078d97059a24f601e893d07a109c600484d91b0616fc3fb80810fd21d9413881dc801337640ee854507b21394271808103d61fdc004832b285e374c27885850b12161c5c68b8b0a8e15244b98b9315f65044967400983ba15141ec84e509c600246d3840b21b648cc6e98dc11b623514295803711f25062004c3d9081600246ec89931ba500262a284e309ca376446688c111a623e404087f703d6085c19690db07c627ec4bf8e071c160f3c1e885a5001127ee46988f90a56374a138c271094218c24fbc5fd081127c60408db493df0424a2241dd810207746da49ed89e2264c9d39374927f16142c4924483bb02043fb87e91bb207744f489ed2a5e24fc3b249ed9bb202043fb85850b1227b49a9924493db16142c389eb96ee2de42a38b7e93d3263c6e341dd8fee02043f485890b0a37640ee92450eca1c449a9854503ca161c57e9409037a35ec1668db127ba278e23484e4939b0a5404149838d6a18da49fc40d09c23702473c0810fd21fdc38887648fff2c4419f8b6284e3177c138461f8082053227dc9e3074509c62a285b70bc224fa0b6d2451bb1040e2ff8632810309c46e0846711ce05b41388dc1020627346bd854509ce501c6d881111be2272c1f083d91bd643e44ad808110c244ec6a2427182da239c08182170a8a0f34276893f0d8237c46c78dd90bb610341e788c71286) (ReplayFast.packedGroup 6 0xab43e24a198d0a4fb250bc78513952856b6d8b429427077cb084a1184b61952505c7850a7517262e49388940f4e2417f4a03a9fa2e8a317c5cb065a17ec3174a018eba18d41a8834f0bf656524ffc9050a2d27ee39694ac88af444c22b49f793ee143c57f8ba1071a2daa4fbcafb16ce0e345c949f18a1e2c424f6c36306d209ca4f4c57b0585277e3f587f90ec914e629c89ca93b31ac4a6749cb8c9e115a4e4c7a10cc526d639882e286df0dbc12f49b1875a277c0f848fba2f217263e993dc8b63175c31f83c10a421b1449685b111c223e447d4139807204e46f340b98b9200bc26680b9135f05f422a80a293433c1c7e3818d1ea5263e14a8636930b15342a38bee92ff05dc01749659d8a104483a4957aab24c4a49fc0e901c612ba480ca271ea92226444949891cf0d6c46bc0e7051921a624191f690bb018c02f81ee908304ac3718956906f174c8774801a68a055c26642a985aa0aa23fbc09d03dd1fc606c868525a11fa60f7886d060d1f6639687688e9310c42854009801226ba239c00908e5008e00480228c030024300473f80125822322c0090c891c7e00494728a1b002428646f580123852369c0092bd519ae00496068b1700243694589801257ba2c3c0092c2d161600494288af70024960452780124b4a092c00902490d660048358887f002490343c98012471a1b0c009230d0b8e00482e286bb002488c43378012453a183c009222d0a4e004911083e3002440041ef801207c20f5c0092c0e507a0eec6eb0ec90456004819f222d036e01c8f52809717541ea40118db20d82004cdd901b627bc0048ddf08da07ac0ee84f10012377c0258d7b0022134c6b7404b822a07ac20681dd09e207bc6f2804b1be21d0c1e441ef8012377c2688dd283d7036c7298dc683bb07740f58dcd0012116c6ef41dd809600243f485850b121fdc2c58c971a2207743888765066234e466b41eb8012377c2c4857b0b0e11e40f788690ae615d41498b9310122bec19b9313123622a45c88b8b0ee60c1c0f585890fee0cac14c82af06ba2d7219bc3310b124c4c49388bd1ee22d9a183c527169d0a4e2c28589171907be02585891676036c3f487f70e2227bc3b041158fe204520eec5850b12162c0ee8d10822b045471741e58a1e2cea08ac11501b6102c91c416d881654ba08ac1150fd216142c487f702da49143b281ef0fd204543fb85890b0a05b4922876101b61d940f28347246637d487280830b164f6c711858719f6328c62584f1043238a463984cd05260aae2df85b70c6507be1988009106d07960258b3682db05b42c2858b170a05b408a8e390e7e036c02580091bbe1fa42c287f70b0e10e42188de50ec2388c2e9874314f60794697843f08b6389a0f2c3bf0dea254c4ad8929120e0f9c28b416d822a036c3f487f702da10e43b0416d81b610e40b641dd8b12162c186416d822a38e439f804b0b1637942e987430dea2554414866b1712045471c8de50e86036c0b68109154105b606d806b001203644bd411583ca370206dc0091bbe04546bd84df022a35ec6a28dd903de036c02580091bbe37c44e5874709ba55bc6e041159a8a37640f780091bbe04bc08a816d09a2501c4208df082db351406d8dd9022a0aac6f28dc1006a04bc0f7804b1ba60774089920f066e216c2d2816d0e9104566a280351bb207bc06d804b0012377c38f8dd327b2216c42e88cd11e620ec48096a3022a0c1a1e4c9cb2ab90aae02580091bbe37042ea841d241e374c26894071be20fc46d840db9bb2351415580091bbe036c183c4db1be1036e6da81ef05561f6418388690792235c02580091bbe239c6f88d7b1b82134417580db1ba605b40ee91dd10b61754466898487930f641838869009600246ef88d711ce37c426882eb1ba607746d883c910b5235e17b8df090d3012c2c28589030d1d160b496d4855736d43ec8307009616142c481871b6a235c17482f3025e272c0f7804b0012377c2c284dd02921d146d88dc11b76046401b8bcd238a176c46088c7230623cc4a182ab26ea21a42888afe926f0a0413948d79396235c37384e9009635ec6e980350226077442d886111e6256c25e938d09e2371cb328de4908321046d848d78012377c26984cf03de2684420cd7b07e2370241cc5b70c611d160048ddf1ba6134c6bd43078e7a0c1c3ae81ef009637c44e588391af655bc3a28dc09073272c0f7804b2aba10d46e0430783de1fa43fb87610012377c2688de50096136c6e08dd3060e175490747d983de012c3f487f70fb224fc3b08711166d1f664f481ef0012377c2ba85730fb220de69c8b628fb300242c285890b0e33ec6808bf11a1613c40e38cce83df00246ef841508ca07ba38fc009099e377a1f8c5db12c90cde02596a3107220fc466885f13264f643ec8d8a84ef003cb374271a3ca0cba08bc111139d029e8f284a11d1d014e93d829123c9012e1f8805311ae3764053811704e2012c6f88dc71a8a363c6bd803504ee37946c988370476107c3a1893684ef59942744271822e029c6ec88d700a616242c58df11b8e35146c78d7b231209c420185e91bca102c41b823b0e86210438f4117814e045c19b82c90012377c09781b7126236c46e3827712fd029e6ec83f100a600246ef8df11396374c278898f1b82029c46988f9097a044c26e8d7a814f)))) (q (q (ReplayFast.packedGroup 6 0x34ea89ec7af182929be2c38a6ea277047ca9b512b8ca2193452451198b0e0d2282cd0730aea187a811d3a114911aae3ad90228a1b1aac286504fa09e414c2069058946715aca9646798cf228ca827c4130832413a620c61b188233b261fcc41187d445e41087608f9320643e44a7b875e29ea889c33916ad444658d967f174543fe2de85b50c6543eea4d83c4a1f311845dd4dad807636b287bcfed1f6e406c1f88f6298673344aa38d06986305cc3454c158fda1f8c3b048398b7e20e219dcc3318620cec60a50f3961a0e0458f407f80fe0d82877c2e909d943ae1c68caa9c27004c03d8e13043926462ad8991122126764ce8c0f0c362ee2874d42d23ae2442872c46b298543163428caca143374c5884c418c3218546204d978fda365a848d197079141de2a68ba4a0eb293c3654a61ab3a525c1ad8a60a0e700648e5503b89da13a42ab84cca06b3eac7ab82d11f9d40ae8f18f8ca04b258487b9392a0471d543228898a03b1b1c43b4f8d89ee010403d86cb2d0a51727c2c1d7037526c640f89b09f0710549e0429b85a60a6a7bcc14929992bd60f48af484431b641104f45902a491a731c03b284d0d5e2e283569c671e0c73146e18dc238ca0cdc2eb033505660ac94fa8793085c1e44a778ba229da790c0372cc116be0848e14896b16bc25a490b83f2242a78dd6cf260521de1e088769e071ce4ae642bd82ee0af277bd36727b937c62ec91071be1328e14a801319453b7e9c484e8981b13a4276855f09992f8e6068be307160e345e54ec585a63eca747cb6b167e0cfc58c4e83865652e41524d7d9afa2c6267eccfd04220c9a5f1cc8b071e2f8a606cc0d19d60e2464d46cba9721b2a4eec39722f25bea4eac415209d271e4ee89d50a2a271a439c87316d53a0659b833316950af604882bd06ed0fe6ace94990a120fe4a334e77824e07ba71dc6ef1c7539c66e38c4b242e30e2731c2b706e532de5d78c51071a30e261bcc37196d38ee71d8b60986f56f41c6837f186d32de5de95c1175931f615a8370979f2f3c1b9435f9a162fc466796df06bd25ae40592a312d50d7e5f8835f196d071e5d08aff172a2bf40e342bd84b60af41ba4b3b96760c024ebc9d718f9396614e850899770dfc65d4ca38696328a67fccff16c51a2e04e825e8613332c6358c9f1992202434583089ca7139409283e880ff01fc2764e41978e32141c68c949c770dfc6974e398e5a4382532ca6503e138ce1b282c09c5f18a410e445788ae0872714c36505ce1bd2713c3e30e49388e3f787ca9c2b3a8cb7e900a9c27016c5344e0fa2e248d2705ce9b046e3dfa704cfbb1fb608f474d4e079f763dfc11c8fda9bf707b46d982371a8137d62ec8df1ab6619826f5d1811d6d3796527860a9bbf085c11783c983da0f226ecd0d51bb1101e97c85fd293e101a6ecd2f9268a10021d5c3ab2915374e5b1834516f92f3e15b82bb069126165e7898517ee15246824dcdabfa1354b564dc798a2312c2a68bae9b8705f429e4dc183be028c1524dbb80764bac3c8479786ee05dc4f483728c3b17543cb861c9b6b2c64594821916a136c610c92348a1b1434b08821c9b5b00f477d4da79b4e0cfc1a18b6e9b4f369c5a14a61a92e087439a8a609b4f0d1459a47c7875a07ba00ec091003a1f1a6d0c7092bed0a4e149812509d1365e19696d7065d364e152834e9b1f0bbc9da4d8ba05640ec73b8f669b0f55941a84d8387f200ba6bed59f16d535ee61c9541189535be61c95471895355640f87610ff235526b3cc672a82310a6aac81f0ec258fc3f685889a9f59dc9224d4bac2a100486a93449a8b522cb0a93029a7f4914a789615291534ee5848b0f06830d0458e4d37a01608f4751407f80fe13a2697c6ef16093496034886c9a47162c2bd830099ff14545b74cfd949e0caa662c6470f1527c658c89f11629328e32a821c993b113c32a4c978f0e1e0c4d34a398bfe217451c4751901a1d4262dc5db2a02406a52dc5df0f5e1b4a1bcc3790f06296a5f0c58b0cd613a25ddc7f50fce1d92533c5fd2c210cde1d681f1066e299a5dac143005d2d763f68b5c97371bac3b04b918a9a2f82367cb4916ce2c843678b6496bb19545274b4f97462dec28a8b9c96774e242754af5824627a2561c78928c52ab6305821c8cef19dc3368a4e950b05dc0f7812306f12a0e2c59316950300242034a7f90ba08b253ec20103791ef63d887bc94f7293c0f84a799f9a3e9c16a8f5294eb0cb419782e706a129c640c858694df0f241194a6d863a07c2104c1c5041129ae3238a678f060872532d2c50e6a0872531cf5d2946403a530c3f70c15297e7a28e8294b71e1c10e4a59876218048bb4a55a19643123dec7bd03e1294e2b9847494a358547674a4f8e6e1ccc10e4a4d84ea0c2c34b869311325222525c64f03e129263aa875b03e12916751900b083a3f9a521c41f08263a02520cfef0e863faa51fc57b21bd04ee5cd813a947b3bdc8488ed5081e3b7a519c6eb0ec526b64d68a3320d928ee40c87c6947308cc43682a503dd28de3f687e30ec506be114802e834b06bc0d281ee946b55dc1a84a33a0ee107476142bd857a0872518c6eb05c528be3d9858a945b3f6c20e8e9a94570b6c7ef4a29823e00ba513d1b3277128961008173037904b60f081e70259288e06f82c102ae18ba510c819143f) (q (ReplayFast.packedGroup 6 0x1f32872c7171a753b3620f8ecca0571384b7b50298fda1ca465150238bfa2a02810c5850439285e50b8fc4a03b17848f25003949e0cb2756cf4b08024354302832c846f408411b90031d593e8634c8fa0846f08e411b8eeaa00708f411b90289fff34dc7e24dafa18236bc7764fe39d46105c7f84fa181de0a327c6cf4b03ce45dc39b832c84bb09748b9473b83e2180439d4181803e060442e4e3f949e0ca2709d4c7221537c630b8b7c9bcb177c3184d03934e1934328835c99ff4c0c5f34cb383c20a321b4c3690301326e1ec8ca493ff231c3a189fe8df351b428546f38df216943794c8d9c7e04da5dac14b176932062a3934312f6246c0e6890924552cc647d84e2866b0cd459a83391661310642e927a97cf438ca3695f097c3152c5714bd78c0e49c21a1cb1116fa0d0c59b4607a242438c28285070c0e51b255fc41b081a3ae2556c72f279529deb3b822d25f208bc0ae961094c317f43194a179a063a8a456c12706ed1c6673b82c48e0733fc5b54359986e2f545eb861706b118b6aa583bb296634c22d3cc810702326a1e2cc9706e50d665f38cb3070e33c2154d20519aa0e3c5ed424b84960ebc1a4834f0e22092c1d7834f02121fe41d880830c5a0a5a125c24b0507042424f80828497092c1a882a90e321c1417592d92d920d3c08480830862004c4f784a1052e472c141835b0ce224443818de48553092c08480830552128455642a98212020c24f824b069e0d440848083086e13b427482c908624c0c182840b20e6004c4f7806b094240ac9f483c521f615cc22d82972ae651d4a7c86c10b8a1b6c180945d104609d4130807b17c200c41ac85a7079e43dc4608df1230644241548a6112e6185c9188fff275e3e82154d00f1f620aa47ae45a7aae63e321acd5731f1a0f3c8e288c11f4a511c801424b8212020c24f8109010610c427b801313de12842478297149a092c38886fd0e121c34811834923aa29a401f86ab1132310450b878704e64b0c2ba83a2849727bc084808309420a5c5268431086e41cc1988c1506b20d24182872f260629c42c388030496478430f905928ba54d48ac84e2849709d424784a1086210dc20589ef021201aca6184e921ca0f1487d85450ab615d423684b12ae61b04456826107460d4c53b8a631eb2521ca4283bf0bde0f3c46091050496169c7fc4a77957e2f2a456d4c30aea156c2a2897504e624041248abf11590d664f78109010630542508297149a10c421b907309ee004c1988347235a081c53b804105d20bcc903835912ea099412b818119621baca588e1294ef042404191ad29f227bc60a84a1052e293413a848f0e7a10c421b840b20e6004c03594c309d243942a2857308b655cc6588a7709de1cb4a4b850b2bfa077c0f3880324864e24180837b04c23234146821d042e17a48838fe3079e231c48285171a72166448f89211102215411f8ab5233630ea7f1cf991fc63eac80e8feea20f487c9088b6a94ef55cc1648275078a43ec2df86c106024724130828d01ce00c487b91071f1a0ef41e791c5226a230446190191f2220a453b4f8d9fd63e647f18f810be221da556c351069e0424041843713de0a5c7c691c704ca179a141c27305060a04556521f8952551c54985ed16c948463219547076622ec5c28a9d2417215c8cd5207821241cc4f7804105ee478c073948905193196669861719a1318e6318c64985f314461c8381185d48161c5838917ed480e677854719c947ce56182612c9947a65f88d0102ca342a657cc51071a2eba1c2ccaf070a33aa64ad35f2bba32525ebcc3717aa185c5eb51e7949a0a32381c2270e05475603d805b20e6039c3ae801306b6292414686511c252f8614491e317c1474601f8e4511ad473e1738272a39b0e44a414c7598ea4d228e5ce45052e41cc27b8013007e098c15280e72d220d6c1464f8d852e0d3c00991e31f1a471c12b8a4e955b0d6c1468257149e2ab28e0c39d2381471e83984f7002601048f182e9054a039c958502b84da0a5c009867b0ce2293c81583012af20acc1ad860b122145ce07390f09b170a4c1e24cbd82ca317a64cc7610cd6269a646c5bd239243c2643c38d19792b063438685177d2afe5608abf1a720364643424b9b16092c78b4bcb97963264645816519352b0655f9349191625ec6464abf957e34e45604f6f862e0d8c0f74f3ba73e55eca194eff85d20d5a480d6dd1201348e6918f3b031e3bfa5f3cbd717cd348e0c8818b1edd229e7848fa91eaa3f3c8b98fd88e07084413687031046348c48847038e06229a7c2cb670a222dba0d8c1df1f09069e0d881a703dd470633e9682a3671d9c26a9654a3631e1429f51af8e2213b28d6c71127d12d763fa8b5ca35716cc90551a9858a532437a4e77824639da7c5cf4d031e3e2a8ccc21106361fa28c5c8212d0d46261a883491042461e397876096172c2c1998b0ea2fb05d48be4ff99ff23e92456cc9919362f2c6408169115a48aa620d12b113130fe6208c3ea2fb157c53e504fa09e54428b9c18d022d29a61138a68a2d33084aa38c249927324caa38c84a2bb1f4c8bc47c7824e048c3e382c0a2af466c8e79332866b0cfc19a8b488c97192c32783612cf945561138910a29f53242c54a4b8c96292a734c9cb1cd2161a8a2c641144d44fe10092048fff1ffc59b4d3b9b4e) (ReplayFast.packedGroup 6 0x5224871846b0946138c27682970242052c46b490b9a72431462747838b3234e4b0640818946020236fcbd913ae2f0a1acd0db038a1392040c359022e19f4125826d01220994137865708d60a5c33d867108ba123c1d886df0eba1d7c31289a709c6264436084b10dc619ac1e2867f05160d2439e809106624ac486c8dc129f200c43c18bcb1682313cac580808f072cec0cd8f091f9e1e44465884f206649ac2a6854b1a5a338c68a941715c51b7e526828d03c2079c86b834901221bac1988f1b065e23ec271853d0dce1b7c5f1878313123084613890b17512626587838b163d1e0e57e95848dbf55ac36d8fd886b3128c10b81ed022e092c1368091052e0a2433d867108d6123c375835908761d743af8c9909c50d6687196b723ed045e08b867d049609b4048826504de0d4433d867108d61174a958359092a0d3c527905306621b7c3c0c2eb21dd1b7e31b8d3f065e294460c435986b2045c257845d04ca330a1acc117095e0d44137826d2a56117423586710cf60b2433e824b012209941d78a4f104618dc14b8fa10d320c5411381f112221b7c3c1878106b22bf44c443598c6e26141ac8fd8983339c45be900b0c2e30ca52cd1691ce126061b881df23911cee5d3854d1605066e9258bc2822f128c33e824b04da0244132826f022e46f48f885fb08d6117439d920d03360d3c829832e8e771774a5b91bd04ca138c276812106a2052c46b82968db72c7c58b85471631191e92381f08a0303a44c0431f8c8a53d40f8411788d60a5c33e8823049610ec205826d01220994137831f0bc6140498b835b05920bac17b952d0db6191c10e845d0c12045a36dc2970762092c21d826d0122180448845018e0a0d4218fc297049610ec13284e309da048418f87ef0a02235c0a583508a031b7c13680910c12244218fc297076219f4411824b0876099460c87f50db6140439d8a5906320c7418f92b09833092c21d8297076219f441186010c8a07c4144867b295230641a7486d81224d640a3886ca4d73f3c7bd8fde97a30df45e852539dee45e23f4c0910386436486b8147268a08ac3f4524f8fce182a279c7e509e50f461e88fd6a2d32614ac24c4d9c2a45a260cd4db065e056c652413daad630646268c390d0e04f27bdc9a90bb64c8a530cfb51ef608ec74b41ad8bba29820d1c1ad034607ba923c3c90d35425e051829ca07310bc0344eb18476350253dcb6f174e0e345814231a1c608c453d49899d622624808841d20710db60f7836d0e314256152832ea12342448b350718bba40fc410859f040a076414b849f13b218cc2ff828ca07f127c31b4ee786e60dc43f181d50b3d3b8e8ca82969d673e8414b4eb19d8e41c420e908893133b9c7598ec71d6226247715039a07e40e484b8989212932ee65d8cd484e3293c138435986b24042661d247052d322e8919214870b322c1c2838b06fa330a3a0c7412a952cce5998b4507022cd2645c5a71915493630b86a4a467185c8b04f9182ea14f2659c2e927bd227622e889c91cf0244719837106b632ca15ac2b511cd3b160e191b91afd2cee7628fd8939f3aac80c823b1f211d0692886a487a340147cf8ffb13123ec213bd5810e81045e14681e106e2229c69183591fd636b413b8efb022e3c1213bc3d11196213c59d818b04ee273a59dcf4f287e3d7a275c30109d63bdc59d5033a70202cc7cec08f20653d6e0478f9c9a47348c6d683d11196213c9198f5b1df650ac7af524b871e0e0c5b04ec59d8a4052169d00f05a63ec2532c7ed0fea1fe453247c78f8e0b0a923cfa121c61f3a91fcfd91eaa063478452338316063c78952319cf608f478a5221868a2c0a330d2210cc148ae11e9010983f307c5d4837f184139c665b8e70a44f2b642a68aaaa39305ec1b881e112f11fdea2c8662813302643fb4ebb823e1bd24a3c6d92dfd228ea8985ca913f251c44f88a29d6f472454449d593aa3aec75b90509d033a045b1506b8f36154a833d06720d61e7c8324b4796b20ce45a3522586d64562814c72b205126c640f8295002626c437a505383ce56646e04eb788224152553caa72a622aaa720c2a91c81251e82989471d6d488e01d9334a44344c41ea521f83ce3702908c1d9028a06f2903c141033e002401741f983fa07e45435205806e3a624f3c54d13cd47565b18b6b0a1e2d9a767cb93174214445d34237a3aa08dc35e829125f2481490892071d9e4282908cfc5240f1af411b8291240a29dc8ea84a52489481640f96c32346161c6ef51d5846e1af421d906185224be260ed1d520c23aec20e90508e031c04389821c846f481411b881f0d7a5b0c8d18587183a1d9a902c2370d7a3f1474984a5103e1af43b4872d094227c28f0c5692b9508de25286bd05224784250823712da4284ad08ecf1a9f124c7564237846e353c4b651e18d7a128474995a11f8947568ea9053083e3ada8eac41908363af2624cc4b18722ebc62485491a7143ce8798b0ea3975bfc58551c995260d14550506f9f560b3c7f74abf85fa4f1418149d5957e275475b496592ca41ba37cd3030df130763888b0b866a2c2c60e51c784d60c0a19bc29500260eb419b87ed194615ec1b94d2f8dde34bc5b8837f16c1460e0108180a2272dc48898b1ea2e72adc61c8c45282e31328acc6510f153ab6b0a8eaca20f39dc16150f78ad2))) (q (ReplayFast.packedGroup 6 0x29a686890d919fa2c2c5468b410d4a254445e96e71669296e0cd8fba85b33f1c7ec82d920291ee690f85ca8cf304f40cd466f8cde1ee433c411583c6045209fc091027d242e34b8a688fb31f8c4854735902648da05ec0bd26410fde39a83f68a7320843ec44bf818644fa224c09f0a71001e01980371e1601ac86784e11e32135c78786c5000a116478684dd1e26148425f88f90006001c2338f170b6216a447184489453085451443f987f2568251cc2111471288e36c8a229403177c50049dd873a277252ac7b714b504560ea8114872747641c9487f8bb621fa44ac0911129242e3f78e28803b206400e48a786622952286c6810d0624a2281c26504de11ac28183d909c600c417e86e32986052c33d86710026123c22e831f27ba1f4c55f8ec5237a478c453431f9bb20c7a281c46b04ca004c14b83d9006234ec7e283b109c6530c33d86710cfa127c4118ee7180e0054020890b0a06130c28691431bb5301e0c390d10dc63bdc6bf4ab1980e302c6098ab11902303a773c46f093e119c22e94c30376138c0a690d721b22f3c874818711f64342762d21f2005293e1598a4f065a376e1ad95129bb3077c0f39096856f33b40c8818f1df90ad615b82b49b830f640184d97811a4e048d3824e9aef033ca954d53802e354a692c147028200ba456c2c3115a0b02676cf69209206347924ce3819a012265dd21f0655049e16182c1024e46ea646d0d721b234940e04c8584064b8263fcd312a8e33b2515cc7f190a28ac7aa4c8585b20b5c7b24c7f9f763f3416e8f5294cb1f945324a6b94d60dda627c7e52a512b260e284e69567039c14b43f787ee1412554d4f315522b241bf8ab298672e94580838d16d930668bb91f705192f662338030979f05c40514bc39db2583c5314117822e2be2040d0e30f9e02020beca0b0a7a08ac0be4baba27643ea507c01b141d0d8e1b183a296c306ac0d0843e9677376c0c68d7695f70c641b281f095bb0eb415f46ff8dfe066a52cc2af1b2e0dca509d48b1bb127d627181bb0999275e2488402931306a490345119652144459649818aea4362369c7ab0f661b4a0ddd51b09d904fe09f81ba92bb323403c490b82be0c7c89048a78876138c28191f690831a1456e45038a060c7a288c511164d20b62b384ec8adf080c2b7930a900320845cd47e98b7e4f744004791806e00f474547838176032401746ff808652fc437811d06e11b7e63f8c8506fe2f1a355c37d175515ae028882c86b315dc4ae431fa3ae130c48841bb83c207640dd413da33e4c5a018c03104da09bc09e856b1ef2070a09ec265049619f4018831f027a09b41ac856721061e0c17586de86b300c42b3835886db0c5c18c836d101e07ba1acc26d04ca19f41258031063e04f4841819b1dce1aac746835924760c544fa81d923cd1aae27181c50632445c1a844eb8dfe32ec3c890ea827b04f4018867d0d564d342758711093e3902275c03109d61aae09e80310cfa0994136826f0d561fa451982eb05ee159c22e849f1a463b9c37f47e9a62e467c24f8c948d5704f4018867d04ca09b413786ab1466159c3c1479186a60e1c37f478389da0ba436fcee71a5d1aae09e80310cfa159c24f8e4104062f0a149c2931fb504f60188265027a0c7e2b39070827b00c418f824b04da1b7c32b813d0922127c2539172827b0244ab58db70d56180c253813d052d1b7e18f803109d7208413687610e5202443958910863f00c481f803104da09bc2b3831f06a20b2417582f7114d0c7e24f8fdb16fa0a4e7eb87431fbd09deb5f837d07162d820cdc19b0dbd04f638886ab06921824534411795fe143c57d40318062102c1258117035a513a08bc26f04da0994125867d022e00c4235813d2a56420c38891af182a34bc1748372827b0d24137826d04ca092c08b80310816275c147810b020219f409e846b092a024433d86710dd6420c1d7833104ee1d6c37e86ab063e0a4c76287e8863f0ebc981815f07560db418f429393ee38544c48c4c84ef0ebc04886eb052630545cd84e3100609dc10d90d928d109de19894f917c634bc9b38bcf099a4c0c1f18afd2b0a1e0a09ec40b027a1774081413da5f251e2040d2f9045a548c02f848c8063020408b867d049609b4132826f0cae0cc409e875d0bba06b41558633020611ac22e89d709c613b4147849502160484018952b05d2052c5bf94f9130209dc7ec8fd7130a517c420403197860d240798091260653b405c8f091f9e00c459d8790827b020408b867d049609b4048826504de195c198846b08ba275c1478495021604f438883472a5613ac187945f26d6244452c8a7f0c12284a275c34716fe1c4419884eb05d253e460a837317b209dea9d8bd504ee242a5eccfd91fae21068ea884104ef153457c413d851e09b404881170cf619c4375867d04960994137865706622f0c13b813c978732549858e4084ef085c0f680f30122195c19882770dce1d6c35586470eda0d2418a87e91c8253e45b1896b16fd21066838c73251a2fc213bcc1509c621041b98c951e123f3c01d8f091f9e09dc59dc8cb109e02bc9dc8f9c93af1174136809104ca12bc14b8cc31f421f3c1139271292a2442040c1170cfa09b4048826501021c444eb8625235a11ac48889911c6634bc528cafd1fb1275e08b8081068e1c4412582650876) (q (ReplayFast.packedGroup 6 0x2cc05885530aaa19943318483001e4d0429188130b5a1a0482a891b097a13e44974d83819e360a7b4d2dd2dcd360eaeb867d00620e842b88577259a43640e190e109b2159428492452586123ca0782729283023ca1b8941257128ee7a592f9231d0e7e1cf867d074257443848d3a873f15dc33e839e93cb3ef4a258f0681f7302c07d4979a93213146c1486d8c860eea018c0cf006119ce13189e489e71f948764359812228ea018c3a1006217742ef95d0806319cc1d0857706b2435c86c8147028200c4084886d003e25e431891651ed100c61d085771036408438495d109e600c49a9502186b20e842bb8141028e436486b86730c6e18c409e8273052e09549938978903711a41ac84e12bad1ed63da87ad0b1640823d3c29124f51a36408874c8ce715dc339881b074202443e587a70d1a54ba8b4c3a12ba1455612887cea27f178408147018caa1c02898c491281d445ead29138991b02446465115946e1f12883d3811282599a87dd23b095d1d2e7e395b120211d1eb5a874b0e8e40626d4d4411f5128be8c383488f8f05fc56190d303dd07060de82f303810db61b687c68d5b16dc2d98da88cd3206c2ef87ab0cd21ab4517902080071b140078003245a44e283ec1c526aa4c4283dd07b0f3641f21afc4eb06be485cb714ff58a4e3fd2708ce112dcd04ee3638111027543be21a8632a1d710bc96350e9a9720ca436c821ca1cf0ebc4b64a3b90ca28ea711d1cb1a75277e38889de98cf0e6ca9541518076054495c4c3598ce30d45db88ab915649e2660d53d0b7131762dc925124b51f9e3f38e2297672ecc5db8c6718b213046604bb3976615342a48c5d098231825d9cbb3177a13044f346b98ebe1ae431b50c58ab249224b7c557098225bc2cf87ed290100c63398030a113017403e4edd8836103476e4ee1863a08ba5ecc6b70061225e33a8bd88c8f4224209841f1dc115863cd86f3112e44521b4c107069e191c18082b1055e0c5c18c84a7052a09cc147810102161ff40f7809d10461f34aeb856106d1191e19882e7069e125425184a71a7e0a5484b444986360c740f784490c8d42d61ee8048a12f2ebc8055089a16a105477c4a13a5f2284a838c7e52d8d414e57c838d16c502d63ed80b4a07f12c4819d1e9130a34e27fac719065d3b1e8449081083e3b1a792c57b244a07c2707d40f06e1318e2b98a5398c6294a0aacb7502aa2d2a631c77113961f125d7cc7f175e35ba60bc5e717352fd624a90d497a3106c20c8ea6901f522c9a284088dbf1b7c792838917a11efe48d8c3b1c1e305a337c2c907450dbe3df866e813b0274407865106dd2fce0479618975f30fc63f8c62933b26745d78bf50c2e2fca7f1c6411e3516ee2e185bb0c653e76a82901a98b7316c8bf4f8d8422019c0174a6b812229aa323ca4b0c8d3de6a7394ce99a33344aa08d069a17342caa08cd4850f0a1c7e34f6981220ab43e44a6d851229b2093c6d9024d3c96a878bda9a47439c6914f1b8bae199489891249e1f1c2438a4ddb8ab6115423a4d099896376c6844f0d8e624d4a77ece9d083e3faa74fcec9147520be0cd956a8a6f1cc4ae14251a4e20a347d094ee8253176c417407f8eba01fa04fc129013e14dc1284085a6aa0212378cec51d3d174e2e986f09def3b9c80b85d720313b9e2e985d120353b166e08ea7082a3fd274fcdc1201538ce303958486d302741b44e2986c218da63fcc7f2a8e3192708c6152be9348e719821c98cb30fc6324c7f9bb6348c63f4ddb8c36185c6834c63aa8e318a6e0cfe3083e104c74f46f18e861bc2691c6191a111a7e34f947095bb190c56e4cc18a96153462f41f983f22c62609d14b06325932607c6bb1495302e3218add16d52026404859a95a72b44569854715b12e465c8932e980f114c10e44c5804e131472c4209a60608225e7c5d5079d2b760fe8a9293d32b744f44abf83420532558c57309d9024e04980f094d3384457b4a51aabe2d92527c57d0b02160c688413d84da04f24bfcdd92be11b8e1cd835087a31cbc65d431f8e963602110c7e5249d06be3ba8cc083034484a50417b86e205ec4bf413d827a19d46e0413d830226440098265027a09bc33e86750cf6140c38289110dc60bec0d7896d08160f64a95846b093e117427284b1025608841f4831f19c601ac4f78fc9149e0f44a7c8ab10c2e2c02527c3d115d9264633a82968dc71c141ec80130296050c14b835b11ae478c11382292285060609e826500261c44572862b0c4a0c0c17e86b51776277c0a4814b028619c41ec89110dd6264471982b326a2081c14b88d70302581233cd5bf16d50f466918cec850f48ac75241af8cf619c452782b322a904f633a867d04de09940d785031a7604f4a5d86791f7504f628193170dae04f47468d3b052e0ec424f845d10462a0c1458fbb0cf205040a38bcf285a09dc0c383d0825b0a3409688d6835f127c37180130cf619c43758675052e19f4137826508d61bf444c89a706b6468c0d794bb040e52ec143828d14a2182a143d4bb07620a1c1138b0b220e0dcc52d41af87b2004c22e81af243610ec304828d14a307847c683771616296a0d7c141028e435c5e781af11ad1b8e009867b0ce21bac9a880130cf619c433a867d04de099432b87672ba6183431289a707b2264423584e30dc60dcc534819b14a1) (ReplayFast.packedGroup 6 0x1ff618b831528ee1ff2609c08305d2047c63e83c31d76304c79249b181061ac44d84d418106094c1428eba816b555430a80b49a5716742764c218e5a4c623bccda10e121df43bc89f49677178c10886d91d1a08743d587b3079129a6226848c94a311942734a0185ba1e7474f496592ca280420a840d1d812806836841b1d85277e93881591f19258635e913e905717649e689608ff3178461047f3851249ea3f5c7112a891d1e023886e85970b2c16b8f508957128c72041f7968a0e3457841398a961dcc0b481f7117622d443588b112b25c140cc926d0a5a46dc0898138883b096c12c9074875b1d1cb608fc4863f555c251881a83db10e481c41e9886a56b20f1c09104c603340bd41db8336067a041c4ab03d2020c0f1882b063e1fac0ed8dd50b3e56820f4c1e301064de20f1c083274106e657c8d2b15fd020e0ed84ab270e0a5418f841d03d2277c0f1808326da07040dc81ed042e280431b87f3075a119c2738da1210234bc6db441da6e637ec25589df063e07a43f581db0ff210724efc7eb03b612ac0dc859f1baa078c041938713be29f452882950bc20c7c0f4863314ce2cec08b4a518106358a4efc4d7037113c620a84f116e912ae23281b8883b37542cf850913e10ec61e0808f28410ebe5288b88863f1fe40dc842903d2142c6ea8435086e07b41d883af26f2439c70d8d4704765674256831e875f06e421a93a0863f12ac14b41f583ea29a20dcc3af1bc20c7c6de81ed076206e44ef8237052e03cc20e8d4093bf0c7c9e18dbd27ae07b42f8873d1baa3ac46c0431f84960ebc6f083af105636f40dc803b03da17c46ea831f1b65107611d841c875f37b46d983af161642146f689dea10b37b48738db29bdb36f40dc803b075e4db41a782c90e7a1d741258dd51bda350420d91c50d8a1b1c9ea5081875e0bcc1a45079a9f230a2620d39b1881257601a895c9c2717fc70950678b0a1da2831c20924a53dd677990c7083e42fa7b6c3d9095d3cde5328e589e033cdc7b68f0103223dd241ec033083e20f2424c18d1de520f641e807500160034a0980aa907b20fc41e885f1092568c09a4f49a45204d241bc23b106d0da614a863706d104a609485ad226926be01a89ae9e6f3cdc0c7818b1e913cde79b818d21152ffe814876086bf26141af4bd397fe0e045e9505fa102421484390790ac3175c2b0505d88ea124ca074f1b88ea123ca07499b8f3a175c4cd4e9f8dee16b478d4bfb8bb2054a094c12913511bde2eb86f72402468253fc31b14fd1f2e3848e9e84ff1a1c13f4645a3be2fea0c2c21d055a19143e5404d811a17641de86410312061401991350cc2259c7908807118203d488294330d0e1aa44a781d3021e01348c6505b886e48e251fc20911f526be08886c723f911c6b629121058500a601489ae878711c451f432787860c9a55fc64d157d000e2ed8002822b020c08a4ba9806e2ea277cc0ef22a92a161d68a84898b00642624c7d8fea3be20e4c05f039105de0bb8c7c95bb163456e47d98fe61f6282ac3af23311bfe1bd86fe8c5b454c3164a238bbe288a15ac215056932eea5c8cba82fb08440be498980862622118c211046119862ec86608f2f0eb43cb49af803e26ba1e2c091078914a63b985470a513dae256813c9e5b15b4aea4ced8aae579a0fac1f503ee2a4a613ce0b1f750e3e1c78c43184e0e245de42b7856e33b4796818b1ed541463ff8e70880b142428386050809411e756930281f707f494c80fa9d6b1e6c8834c83807259bc0c58c0f801e04d221fc411277a320c4b3441d883a175421f4be1807e4ada599c4a3052d192e607864a958f0b241a849f988b61f3a461c277166513deb57901088e707840ec81bc84a3152c5ee4061a4e23e840308250885b057c1a643858a9a2f82193c20f279109e626287ed0fea1954532402b918200ac46141b5a3ca59f471f41a9903e1d920cfd047207a3ad480f9045085a410a041c0a508d206e203dc10904f20244020808300f613dc09e805904e606d40d4819f08e61fac563859f0ff227bc41593cb07f2375213cc26309be042486c808323c60e14193942f04a609e21c2c109010609e4131826509c2137c08489ef0106478c218957321b212f40c1806b0522094c2478475093e503c26c92150a0e468c4b68fc51f9225ccace950902923c1c7de874b1c0e3f2c30b8153070a1e8404489f919e14136833904d20921e6c82546d3ac9a066c2b181c282a700ec0a946698bc619a436950318bb2440a0d7c1af143530ae19f833318552afe14295a88af73a647e48fbd2d1a3df208ec11d157d02e609280b886db15ec1b65021972256da795cb5f068a2d62770c7ed0fca0f247704ef98fca0c644f44eefa3465b0c537456b806615aa70cd21f16ba0cb270bc18f026d360e11b8636984317f421586329753106cb51494180b6369240dc13d2aad15e64b088832de9159621a913e887f4f4c0058f20822b24c402b8015022a06a421f4523811a221c424893b26fe02cc1c3966689f313e477c8ed708323bba27cc4f90836107486144f9a146107c84f438f89f20e3c1c68c2089f32ea41c58bac897b575c1cf867d10360e843c681831b0638648318e1720a217640678f2b007625042bc905b20be070c26c856520ba468473188c11196231c462903111e6213c48b893b281e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x445cb184dfd812e02546fe4e3d806e00f469e4d5fa83a58aa6aec8d31b5637bc236845b1aea35a46b5962b11c6442447c88c1224a3584b19963891a737bc4698d5d0076175c89c88c7122e58c46af845b1bb9357e2eb8ecd1b9535766ae8dbf08b2372a6aecdef11a636fc2328583088e238c48b96311bb927fe2c18581274526a604785830afe587c76e48d39b56234c71b84591caa023c6d588d31c6e37bc2c1857f088a238c47c89172c66398426b8d9f1dba133c73948d391a636ac6f785db007639b44ff8ecd1cea39544d48e492ce224546af8e61083658d24d4cdab1bde10344d488c1119a369c91c8d5e922b160c2bf96710bfa120c6af84010836240e2608cf491a7234c6d58de891a7102c6f785810afa3a7c2148435086e375c71e88d30e86145c47f8903119a24549cb96311c85234e2c185811c8e357402883ed11a624147774e3d8b06160472f88d31c7a3b8c7234e3d8b0215f43a193970a2e590471e4e5f8b0215f447c89052c66145c3a18e5e9c87133c7214eef9cd616042be85189d3f160c2bf857d093e123c74f8d149dcf13045274ee387da01446ae4dfd9bfa112c7124bcf8b0215f43a184190a2e4fe45e749ff8b0215f44ff4edd8afe15f4b114ecda872589a761ca652651399e20c8e669b7345049cb49ff883227fc4d44dab84de37bc136826508d6119c6b28dbf1b5636e46ee85db011a3b060c881529d7720840c94eb1881e4e5a74fd45f149d3a3e01d85d907a9369e2c1858100a210441f64c318d7a1fe2240c8e9121212043eb852c933b2c2cb3a8d3a81870424061433584da070a061c0c3133a319c19a499d933a0a3c1988e911b4e1cbc6188e9f0946129c7474e9f84020a546208e131eee128c1554c319d222674147839f0186080419884a31862382410d88c29d1f3a3c3ff83312cee3ffc8ea833f03c930c614a85ff2aae30c41394e918186319a618c201052a310487f8c309cef02347ad4a1f877e510a4cec0c318ce0cc410082951c46369c25185750b96079c985871905563a4a400c29516da0a5419c8b528e031c04200858902e6465a03cd02700f11f163e284191db91f163e2841508263b4a3e2cecd211d1c0600484028dc31a14945466992963d12305c89f0dbd01de6e4805100ed12763e080910cd106163ae863681b7036c0c2849f094a1c2431b4185830a1c5c06d418581b61c24252867d01b60f7c25385710ada207424f849108d211642cf81d9093a0d440c242b78806100401080df268906162c58013056e0a5c0c282810c1609ca0c2c01313160612305c7af04c20f2438042b789c23ab4b0a91a5052e262c15b899d1f910616966860b0309127606d84a5094e004c2e6829681b715b406d867d2b89036e33e83d9100215b424e91df01b61b841a493508dc33a042b6881d0f8a1f34370834d14f22cda400c56d103a1f143e6849d0ae20f7c25380130ef6036c3c6804709ae053424f810d08d2116450f88011ced3a2649c910528663e5273bc34d1d023f2477382611f963c1c817866512723f1c7e0893d1f85287e24f856d094a12748ef834926a218da24ec49f0ada20743e284a50f9a1dfc1ef84a70026287c62b91df1cee3a2437a8157093a29d2744c2611dc51276113829681b719f4253801301b60f842b691df103a1f143bf83df143e102c73b8c570ef61272424ce9110923a2224ec01306a23a7c113849c9d3f41d419480270de939de1ef84a7002615b440e84a512fa119c29b81d70ee21f1450f85ff0bfa0aacaf8877f268a35fc3f491da82db175c7e640db81b60d242b6867d23be4d440b640db8cfa036c2b6881d0f8a1dec1ef84a7002620041a689d7875a2d0a06dcf2d0ada207433e87c50dc21dec135826108160f7c25380130ae21e341f08801069a46947e58f0701b6135c6a9893100fa3cdc4eb86f081b752147fc8ee701b626848834a7fa02e08e47c74083810629fa1b4c08306d1394e0419066830b020c0c240b9810602e2325c0830c95362e0418d8a8cd3020c3344b6181062d823dac0830f6938a60418ff49c37020c77747c781061f1a1b6c08306d9112604184489bf7020c7b74ded81063c92536c08314d92bee0418afa80ff020c03f4de1810638a24c4c0831311068e04181a29bab020c75d41a58106069238cc0830e3136f604190229b6f020c8c14db3810639da0d3c083034d3696041912a9b03020c8d44a4b8106292a6b1c083229d29be0418a6e9933020c64c4d478106394a3dec0830f7929560418a549503020c5404a8381062a0a51cc083147129260418a48936b020c4da4a31810628c242ec08310b907ae04181ea8013020c00440238106008a300c0830c011cfe041873e8deb020c37a466b810619aa2c5c0830b151626041858897db020c5f6458581061612092c08302490d86041836085c7020c171435d81060d72183c083060d07c604181f083df020c0f74d41827a09ca04ec31d050202724e8c109243508c64e882309a070e8c7aa4c7d889a1f3a632d3190982569a61fc05d1b49084e04182131a050266041809904bd304e34990f8936341d44b640e981d234923fecc65187e30e2245d685023e0ba463e89b10ebe3504245810b052d122e13096851826047c1748c7d13622afc3af8d4109161ff486f848f0555304e041875f05d20d8475d877f1825) (ReplayFast.packedGroup 6 0x142c1857f0922240a006c4c10009002e0008d8917c2012a002c001009600146c4805b17c200146c880011b1216042be8e3d1a7a003420d8d9d001610bc4d28516801b001471e8d910832003201fc5df0bfa4ec2006c5810afa0032002c5810afa37440028d43006e106c006c519001715fc2c088ff120a23cc46384b90b4a0f52002c001009604146e28431211100060028dd10002099c26c8d788003002c000844b1bc5002e08c8e2d000238d4209939711a2238400640018232012c0008e2d001a237c46789ff1be6153c0e88d488003012c22f803f00022344470800b081a39b4b158e4c80172334460800b11a223842c1857f2c76168c221400ba8763952000c04b08be18342c1857f0b02369c4ff8335081a0fb41f5800b000216841ea88c1221211146a881d11bed045624e87ab06b9016e083804a807f09bc025400d809611bc22f8e372c563892002c04b08d200340028e2c801b0014025800d11ea233c4ff81191be6153c08a8d49272e00fc082805b0ed638d208cc46900950456025840b082a25046a4400d800a160c2bf85812c42046425d84b9001a16ac1f988d111c2072c207804b0086105413384e11c0a37f408a8d48881f0e1c02541cb8096072c1c3c4691b09072e13384e11c0a436c24b942e800b160c2bf8581070e103420784bb097200140e5440f8b06160447a88f9119e231c1f583ed0b42443a1c3c40f118223341c3440f8afe16042079621023212ec25c80050b4a0f5420584110096099c6ca8d571c1a010c894811585e20454514440f91ea233c1c3cda713fe3ac419ac04b1aae37e473581d1887225020e5c00d0b4a4f441f6404b83a2116c0e883871abe012c6ca81cb0832103420d8d9d1b1259c469e41cb866a103c0e585830afe2f3a19ac387009607446af8d65066a367422e8d9f23422304466847b1b12369c4f78d3c88f7099c1c3804b066a36742ef840f03a2120ca6596470bfa132c60343359abe0e1c0258d95081e07440e585830b02106419a8d890fc6120c679404b8396012c3f183870396012c2ac84a50922103c6af8d650fba160c2c08bf919e6335c2838d128097072c2528491081e012c0e88d5f1aca1f742c1857f226233d466c8d1708f6141e0c5818d1cce4fb223dcd5f1aca468446389170afe15f42a88e631bfd103e24f81ca80970744207845d1aca357c01d857f0afa39cc7368e750fca5944025440f83a2357c2bf857d08ba39cc73687e50aa2244c48b88f3118e588445f8e61081a245472443359abe17546b2803b081e36e41ea41d19aca07441c38d5d1af107462b381cb8afe15f419a847b1a02160c68a87dd039607443ea84950926141a23dc57f0afa14fc19ac55b08f61a7419a83871abe35942c1857f0b0215f42498bfd0cea1f9446991a1244623042d688f3097236440c68e5a91a711ec2498ee688f7234c24a847a91a725bc46984af089a0cd43ee81cb03a21f542be8ae11352293c5f88aaf18124b445db4ae19abe0f34226965e93530e1c6b28e1d1eaa26a470f48d3866a102c469813d0fc9293e1c38a4f1ac925be6af8657079a25bc23a4a4f831606446cc47e5870e1f946b2496f889a11ea3f2cd9f031a39ca23dc3871abe0f3477384e4866b0e1c23d846b066911ee2ba847b092a124c2478d5f079a1f742bf81cb03a21f542be8475089a3404283cd2d15c64b4462f447b88f615fc2be85831a2a293c1c38d5f079a116c26084e488f715fc2be85831a2a05d452785632c9d0e1e3f2850708f6099c3ee85810afa137c26c87d3224e14ec29e8f910fda077c98c8a4f180634a465f8495092640ac1c38ae11a4e195caf18cde8fcb141c2bf857d172914fe2c1848f1a29141e248826709be1f943f18d0e88f711ec133857f0afa136467c896f1706120c28285070fda077c29f8b94970711ec13384d919f225bc2c1857d170925be2c1857f189e120c3f18b828fcb160c2bf8b828fc725bc3f287e2989f1414627850699f333e4687c5830b0212445c04cf98afe16042be8a4f089a347a24bc2670b0615fc2c0857d09be13649aa91211a3e343c24b8cf89abf35946df826709c2136c22c84d51abe15fc2be8e511b1a58947254d5fac4e238c47c8d791352588472d4d5d9bba26a46e547e38fc631925f5c49119e515662ac8175040606f25e7c49119e923de88d939091a7160c2be88d3093e123c5fe48d38b0615f45f5849117e1176e6df84e104cd11ee26f826682331b4408c915e80971064025444b881e36e423d426791a6176c6d58d7504ce37bc2258d6d099e35ccb0e84591ad5112e6f7857f11a6176c2258d61223e23dc47088d31b56176c6ba826708b258ac6b5444b91a636ac2ed8d7504ce37bc2258d6d09ba380c6b9454f8b0215f420a96290a9d176e23482668a9f160c2c0961a8897135c133cbcf1aba35a401b8e470896117c133444b9aba35a45e780371c8e36ac6af8e7284cf37bc2ed9139118e245c46091091b5615fc2be8e430a9e39543cf844b1c42099c7004d699bde36ac71b8d5d1c62587471288d308be35a25e7cd5d11a636ac6f78bcf1ad238dc718961d08be38925e7cd5d179e37726afcd5f08be39425e7cdd71b5637a46f785db2c622f3c48989172212231cb1583cf081a378c6a18dcb2ce23712721c5db1c85391e6f785db11a636ac6ba8d731c87)) (q (ReplayFast.packedGroup 6 0x1cbc36547a7a48a3f123b5c39b06011d8e0798e7701591b6e40589712e051a7e5838725162519d6b4e92188ccf1b6c03989ea8acb2d7465d45199eaa3eec1668fa88a0312bc228848c86f31404225417982f25be2033c06727750c9674995a086431eac28c42ad8b962c2a05dc7090175018e4108e1a80a7018c93d82910aca199c02985ff00c608cc19282ad26a21d8c19082ff24f60a3c148938f03be084433a862b09da56ec1bc85750ed519d60ef923919c60a9425780bf24d10ab63b180530bfe018c119815702be49ec148901d107240ec33380630d3e17fc119815f06421d8c02982ff030f061c7e240538cea018cb0280630fe6177c03182ad0eb2014a156c2ad064a07c42ff82110016194452581570ec6018c3c187a7243d0ab619281f10bfe0844005865114961ebc90f832503e217fc108800b03be0c84b5285df055a1d8c333826b05f61daa3d7c5df042217fc19281f1055a002c0ef83212d4a1d8c333876b05f609ac3d3c9ef00911dae1d18a5a8ec717fc031823324f60a249c7811b03ce075c108828f0522206c3b18de50eb2141c3b5921f008e5bda3b5c0430f061c44183476380c649ec10881d703ce199c08d85ff04660c8433c80430f0609ac17e83068e9f134c83846ab98fa12ba34fc2110bfe018c119832103be49ec140866702ae0b2434f874f0bbe0de435591650f0609ac52d474f859229e4b5e90d08d57018c3d3469f8cce018c93d86799e0e0a047ca82750bfe0a3c148881b1f9650cc44588c9234215947de40018002398a33ac5ff00c649ec2f0829121dd19ae0d081ab03dd181601e944c8c03098432a45f78aae1f8a2edd1970b09076e58581da8b9b20643b845ada5362ca46608b9c8b572e4c2878ba08b4b20444058d348b47584c5844489852a1fe202ac055082a258c3a7405b8912016a2d0c2610385160e68c923518f116060f883650de915fe97c95848afb0b244c3457b858a26722acc5850c0210ea2a8c84d10c206347a4450583c248420aec5090a0a0574875454f84ae0a5a29fc415132504f6251813c8a331ecc0f845078ea6292c00544cb807600dc73d44c58cf22c6225dc721070d12e65dc8bb713fa2ec224ec2611f41088e2fb8222892f13d408c447b93f212ba225c459091910ce63d8cc119d50ff684d8166815f03cc73b80ae84571254115433796e62de45bd8da316c508ae14a828f1ef1024e271866b13e9003606784a1094a11a4006881f0d7a0cdc39787612796024c12583fc81270cdc397826b04c61acc35e80cf094a117c234822b01250cde13186bd08be11a4137881f066e179c5ff43378d7a033c25084a508d2003419b89cd07fb1c2411b833128f21c4423d43378d7a117c40f826f2d960ff2115c81f03e209bc14a80130456081c19b85b51132179a19bc29500260cdc3c28db681270a54249826f0522024c05f80cd019e1294236881f002600bc219826b045a0c6c18a820703c62fb484887090f9910ce137845f103e0ff2049c05f01250ff6219829107f910ce38693cb04c640a21fec763146e04963978dde801b12842498469001a08dc219844a801b128461f800d0942124c092400d801a128424984a508d20ff4384871106625854067847b9c8239c4135956a88974f2c9ca823687fb1d742198236801b1284249800d024b1af46aa40f185e624c2006c711052211a424984a509420a545f09615046e1d7438486b30eaa207c0788a13019a033c006820729c60db2078c469052a2f841a48236801b2f8400980f108be09ac841846d04d6098c3888349024a139400686fe824b1fa426c88fb23e64d140df819a81e3004c1ff83fd019e02fc1038e59005e03c4092444397a23bf2207ca431e7e1054743440d8c0a0ffc262802e879329dc749438594a213a2064c0c900910e0e4cf838515ce1524575435b9da2103476d427fa2e222a4983827e8573307c15c8bad070630b215cc3890d55097e01382b904bd0d2e3ae8350840b0f241ec8204842b042421d810b0202126400496b303dd08163e187c10f5e3684177835b042a041418c840f05de1f0c3db87c107920d2c1028419a48a34ec7e243c9872e50bc4ee42158f6e1b6417787af042a0e5c3fa82c50042048c1e48a74842b08542e6440f85de44841cb9178880b3a4c2bd435b872e4e121a5c4050db20bbc1cb82c106b60414191834b04c23aca202c34b01b63db21adc5e50db20bbc1cb82c5042a1c241ad82c10042048c1a887f52ae20cb21a5c6d905de0e5c2f2821506960414160821504c211645ae43f58bbe161431943c98792459a1f9c70907e60d4425e43f385d612f21f6c27506160d6a026cf8516d50006000804c87d7000434f43878002443219ac00126c1074e00081d284cf000441a41d180021f820e5c00112650466000892e820b1edc3d781f0805717c4015407d80b201f205dca370f91016e202840280973254b248e40801b02ec4c4400b8bbe162c10e40058bfa27ecb2340019bae002c002803d0002106c2c0857d0a32241446383d50bb2012c1378de88003350c025800d00023712006c10517c1002e08c8dbe800b012c00283870bb60016133800509b2012c083800b093e002c0008d8907ea00142478ee68017002c69e841b00b615fc2c0857d19f60034680405b801634f420d85830b022fac0058d3d0836) (q (ReplayFast.packedGroup 6 0xa3c3ac812d0512008cb028be706ba162c0108785058e1334b0290e30c4a51b40e4827108161cf43888b0b1f8a067c46183dd0746069c18943dda08a410c3ef903c833f24c44ff80cf1a8104b625682710bbe1d4c13a830b0c4a0d2c3ac87110fca22643498b0b270a3e848788a4b03ce156460c856d025a05140cd83a3033d04b609683dd19c515b609e84d509a2230c23a826b1f75156621795f0895b177c4ec8103051e12b44c5849d0ab112b62ef828f02062764256825314a20a342acc1d921f512b613885df020612b4288c711144512b613892390bbe0a3c3ac81030ea612b49a982710bbe18cc2fe828f0bb61aac8628d2f1f7512b62ef86330bfa1d6413891bf11be0bec38584e10bb6259469790c50d55118e390831c85e30bc49da43f79132292c815434b8df60fb4171431d8d1a118c44d4271932e128c35e834b05ee0bac4cb89e101221d742ef91e50c6252dc2fd824b069e0a5c13881e70ce60a3412a90b521290b1605b82728017265c3ae800b1bca27841a5967d093e128cb2d82c505d6225c2ef860d063a239c14b431dac9a123c497871707b2098c12484750a8a13441fb89732a120c741298510863b1a1c8c993f322e22e844a290f4801727841a582eb058a265c31180910f82002a162c75d0bbe029c162430d861a346a162c34b063a265c4f082c5112e0f6438b8d2f1fba18ec4cb840b13c212b434e8df51f9d12b62de9162863b0d2c175899713c20244162875d0bbe1b9c125834f29160f643828717093e1f5410e8d2f29f2208ca84804d2b3a15642d2855b13f2233c7ec4313886a1392162c34b05ee0bd406794ba842338fc8d240538d0a014a0c3c0d901f71a148b5927280ff18147ab405f81b203ea029c80d0d510076029805f0b8e0e741a886270c560a5c11580530b8e0e741a8805f24f600c449880210bc2442c00e8f0300fd017e2e3839d00a616dc2da821100be269c1a8405f8b8e0e7402985e10bba16dc2ff803100be0c7414882890c6e1ef43f0805f0b8e014c14882891bc21df431b8819063a1ef41ce86ad0bc212446a2809280bf171c1ce834900a70c4c02985c7073a061c162927b00be27fa162c7b10589061e2e3826b030e0b161898678830f0c4c2b68629042216dc2da89a70b8e0e7400e927b221628ec01082c5059a0a5c25681868adb1af42b647b184d6171a2b6c637103217742b691df0ec915b62e3839d0c6e225440c87b114fe0a3c2b64a7fa1c6514c2c3456d8ada171c1ce863708f622522b6c6370bba15b48ef93508627171c1ce83132a5e206410885730fad0c4e2db85b504220c4a2e3c5dd0e290c4e4d38d3a803b17fc3bf85dd0b6a0e5c00e85c70c6e1f3423684a3062522562db85ff103249ec88591fb00420b143bf839711291f5e5dd87652ba61a548ef47d18fa21f5c3544a7985ea04141d14a7595f60f0a076c2e91ba903a607680e908e525ae8ea896b0b5716ac5bf4a5f98d6551c63946bb96c622ac5ad436fa1923bd420b90b0822b2a9455c854d1575002e35d800a8177206405d95572ace1cac08a87648177004c136836f0175296e33e85770e12456a528c2531f4126e630c89b8949f3d4c7458f4d17523d724f5caf724422bb2349c69317761a5c44c41bd827a27aa072c3892db1038e10081e101c6039469281bc802b005400f82250d9529163428813261d290e02093e316c224c2453c8a70ece2c72514c29516360a3c1f186570d3f2c1c58786872a92253c47784950d3d2846144823493ff19ac49849ab8bfa47aa00dc01b135527ee14a8b4e862717fc14b828110210b3e11e823b06250b3653c82cf059927e61a286172d4e0eec3ed964a93d715cc7648da093d31cbc388834726a1277658f8b170db62c3a4d4c96d069e3f124d2c26d04c20e8cac98f9506a64512156c2ad1a7509c6b3e8270933f2d0ca928b43198e33c24c4c2610605261eb0c906b217125c606881cd230a0a324b7cbd904e5258e0ff81fd15ad120e2418474914f432c4538fc49283295433a49338f1607c2497d6d11c1d24563c38a1092272034919408383be020a481c72b1ca51f2e04887ca8053005c0144095802e02523d7cdad0f5d16ce2e185b28f831e1c3e045a5902a16922e6c7090b9923fe1028d8e83d31abc0f446d38d622afa13cc37b0da5006600c8278836b59ec0da48f983fa320247aca7f1f951ed62ef87b491bf0cc471148d390324452207c40f14bd110e0488d2282f702440bd43238886291216dc9e906461602167c2cf05b63d42166cf651f720b3453c48cf8e762e7a3f0c1bb09da52fc498847522ce5a841478cff0d5627d239bc2970f9e3db2399cf070fc23c621c9d1c309361cdc3998392917f0e6c6bb45a38b462cda41ac39b2a590fae37388070c1a0fac38e8760903719f4ae84095804e025446b481184e635048f547f38772498c2d2464d8c9a19441b04559a32e15623f2c6fd042516ce2d985bd044e38fa3f1cb4716191f1620596a10f891f861678f048fbb1254a0747d58c4638ba3e4c37b0336094c13947c39796166469c891b1912323c5e289092a651f0612d837280171ac4005442b8b7a16cc1108b9a800b10ac00244cb89963a740198f0a8f6f1af487f4695903217d40f84691a9121a4434a889886f3004c1bc84ae8f67433c6d6905b0f5f3c2c01c8f568f57) (ReplayFast.packedGroup 6 0x4a6c2a38b7685e309c43f786b10dca0fb414b40e7825645e40e280e71bf50b7604692e928650b5e92a930d23390b4658f838b16110b1e14a8b7a858b50345b8421385da1d1a108d2311e0d076e38b85030e2906fe40c87d6826f3aacac48fcc812b3a6c74582dd1d550156048804709ae396428489811aa501365788af706662bca01fc1c3028e3232018c0550d7a076c2ef8631007e00c40a491aa807f1af403c829704ea09c44f781db0bbe52dc02a8213086a04f4205804d0122479401f82630086025422f82c71f823a647de8fcb0af23e5201fc07903ea1af414b827113de076cb3e85df296e01540df8213086a04f4205804d012200fc306827304a650bc1628e991f7a3f2c7df8fbb1e0e34bc37793990f6a276c4628fc70c7a24ec4e4819113662bda03cc4a30425015613889ef00aa3a647a98035037e084c21a813d081601340ed86bd007e177c8f2860d1f7a3df47e58fbf1f7655f42ec83d307aa230446588c7119a218c42789170a7e508c7e184d11f8e1e840c78c830aaa24943fb4055837e084c21a813d081601344f781db0d7a00fc2ef91e504e2084403c8e9d1eae3f847c0957d23020b5c02a895d1fca063c2688fe880f301e47458ea905ae17643fd920f031e3a842688ea480f31e4409b88cb07aa1764ac980791ec63e3c7fb8055107e0b5c803885f1c2e134480941378f22218c42196a3149e0b5c9ec81371f0e13447c542119f9e3f447ee8e0b1d3600dc2ec82d107a906fe1098435027a102c02682711f8a06fc7eb8fe7201a176426f8f5d05ae483c2689004837f01347eb82711f8a076c87282711f8a177c0ed81bf05e20b120dfc2710bbe076c35e91e51f8a01340488211037e5a544d441bf8bbe09c40ed8fc5009a024435e91e50422084c21a82fb09ca4e247a593dd1a5e06fc2a0900281f71aec5bf404d83b61af401f85df23ca09c437388ff06160134b40960b0c6a52d452a83131c7e17ec41181f10eda03ec9228ec30722176a07dc37b1f8a21ccaa08b7126020e6ca8a404d8616177c0ed86bd23ca09c4306813d086a01347a5830d1f8a128c07d430d894609c42ef81db0d7a47940268f4b086a04f418586e70c1a302c07d830d091e0c746748ca908c634c218ecc0b16d60c7442089b2863b2dac4d993f70fb60c7468d430d8c1a1af41bd830d25362a4c5b6848f14e62d92186c60d03b61af4185813d086a09c42ef91e5009a3d2c07d8c0b0dce0c345b6832108c62d4a190c1db0d7a2e8a186c60d03b61af4185813d086a09c42ef91e5009a3d2c07d8c0b0dce0c345498da313661f6c18e848f15bd0c36135858f0a8a09c430681db0d7a0c2c09e84350bbe47940268f4b01f6302c373848f08ea10f40c38b6513661f6c18e8b8881f721cc50192e71026123c1d78a7301b224942a2925901f501360ed804d0bbe23fc162404d86160dec0ed86bd04e21b9c3068fc5009a542440a93ef116e22e44af894b0d521f6c342874d091e0c32189c6bd03b62502185c49f04250b468bd8f8280cb19ac0328d2484234ed49df8210858f1af40ed82710bbe59f48f289b0858b1af40ed82710bbe06d44b642bd84aa235a109c1db2a5d007e00f801727c5076e35e8022833f0e6c139412d90160ee445c894b198243d43428b24820b2dfc5bb86db16c502de1688fa68047008c14b84a30bbe18cc096875313b204143ac83f500460984136826b06f60a5c08480f3016e442c13886e7094e12543888b0b033e0e548a594f903b61ecc57e89dd134a3c1a0edd02b1aa6272a0cfc2711f8a042474c87110bfa1d4c3ac85db26520e8c0c1917d13e21384ac98f951e0e398c8c0412d80460a5c05b87530eb209c42ef812d094e128c4ec863307ea0aac2fe876d033e195c1908cc504fa53e4373871126522c2c0cd896b1f89067e2ef8023016e0a5c09684a30c6617f43ac8109221609c40cf82130bb609f438884d51446076a109c75304e24d4a0cfc023052e177c09684a30c661d641fa80c7033e11d43d6855b0bb5067e0968023052e031c9db8272825b008c14b8109016e1d4c3ac82710bbe04b44ec863307ea452c2fe877f0e222c2c74c8fc5033e10547df419f894e031c7e282132be259540ef81d709b2134472b8e4109aa067a109c5ab23aa2cdc1c58fba825b02440118297016e177c3128c97057a0d7409687112a0504b61b984990da502de0118b330e2204b43a982710bbe040c196815702b6075cb7f92390eb20fd44ec94b9004659dc511858122460dac14b80b70bbe18cc1fa877f04e217f4139846b094e086c0cf8e41071e27dc50b419f92ca26143ff9048825b1d4c13885df02060cb40ab815b2dfe1d641fa89d92972008c3888a230b020dac14b84670589008e3a982710bbe04b40cf802302065bfc19681e7051a094c288419f87da0a244a34023825a008c1388753002a0a3c31282750616033406780bf0d9600bc0e4871f093e081a011c12d033e008c09e86d9042609ca011c271027a1d4c1948289004609ca0cfc12d04d60f643ac85df0ea609d41858625069609b40cf8271002a11d421c84df19c6098490f8e19197607241448a6f05de0d940d383a2833f09d418587530eb209c42ef850714960a24874412d84ea0c2c13884ad025a325c0cf412d93de04b20cfc69306b904b62ef875304ea0c2c25686250696)))) (q (q (ReplayFast.packedGroup 6 0xfc00384671e1a01d45d08b8d07ca1c9c1478b290e4a23c447688bd03a21e549f74019815a008c23380771e1a1e3440b803f1f8a001c234845908ce128c2539245138e27ec1f083df2382006425e8a15029a06e41c483b71ea6485c45c8549031a252c7948f1f204a04cc2e885b880ef02b401f8fc5092a128c253807700ea27ec0968b7316fa1e8c588412d8946129c4fd81ff08ca11a428a8ba713e606e4100883504360a3c4cf8b2d075e330203bc03f1f8a02b440b81ff000e11942348467092a128c25382950b5601dc100883504360a3c46192170f2604b42878b27171e26e458a412d852a2dec5a58b75166e2d6caf492fe80eb008c2348459092a128c14a83e107be01d42e194cb225a46ca056c023007e3f1423484590946129c14a870323aa26fc1f080759bb225fcb5684d50ff21d9a011c0750946129c01f8fc523aa1c0c232846702120a547868b71051e0984587904d00460f2203ac04d049200fc0ff8817051e12541dd88b3117245c44a580ad094601d459140ad852a02b45958b251e8a2c1a056c295257e2c4c4dc8b8680ef3f143d381171e1a27cc2d54075892a128c14a92bf19ee3284af4827b04323112026c249007e3f1424a84a3094e2e145bc828f094e0a545ce8b6b16524afc449917111de251439284130b7100fe01f896d08ca2c2c3619113052a129c26284a9094646fc1478469092a0f34572860d030a20d4a7c804d23aa27c44fb812d100101362cd891f124223644a5842100ee1b3a01fc3e108b211a40268075052a128c89f81090e5e52e424a8ead08ca00c40df85e10c5e055c0eb82ab0e7a411c23384a70f72098420e803f0afa34bc70589f120bd01de14a946b0b7253845924075809a1d9c270872f094e43848d1846508d2116423381010216135429d8075219a2bf408484a3092a411c23284a7050e27c480440758e3e1d9cb3a81ef0db227b4572857a809b128c14a86370946129c24a8ead29e2001c232846908b2042414a80f3222235f48508d3b075e103c77590a9216e00ccafd8479106a41e2003c46908ce125425184a7021203cc003833100ea02b4026816f29f225b475694f1215643047768f471b5e00cc5bc807713fa0b1a0b7c467000e0cc40568075114e001c1cf804d08ca11a424a84a7052a1384411802506410136056800706621194234876709c2013453e816f219a289419887110dfa15ea026c4a3000e0cc4056876709c2042424a846708d21194026833323461164253871109aa067429d8ead26062bf48578ef309e242ea0cec4d51d0214ec57e8f74809b0cc4b6191a3073e2064b448e3914e21624740819d00990cce03a846508d20ccc0e1837b094e2c3caa08b18866701d424a84a7052a53e425c807508ca11a42338f0106f61254253829516362c3caa086e118a506767a0884907ba06340ce40ad894618340038331052a44fc0568f4b1616061625182950b7618dc3fc846908b20f844bf8295094618dc38885bb0bc243fc375849502ba135c4c440ad80ea0a5458d86a5129e248c4a488d9092a128c1e684a713e22c3c3248c4b18a631641f2842080eb001c19884670946042414a8075227e564a03ac467202e04242338007047a3aa2003c467092a128c2538109052a001c39e80ad0c6e06141a79591062a34fc63f8074830b0a5425180070e7a02b431b846720d2186c30b82c6815b001c39e84a3094e0a54ad08baf00eb0a5425180070e7a18dc23390c0800f119c0038075015a405c14a8b1b0946129c5888b19161e107cb0040ad800e0ccc0c284a70c1a0704a7c829516361d04587407588ce0424754400788ce042475483330212119c003810b0202125425195912c2a1194234845901e63c5c01990172002404c7fb808f00ea02b40c1818d03223d8c7ee8047066f0bcc183407580a2105c0798847107601d2003c46908ce3c5c23381091d52061419981c108ca119c00390128383178414a84a30c6616ec155898f0eae44fc35c846508d211640e08337144a2634aeb85da866f08040a480e31c520d220e0c20103be433486c81c1008e098490f8348800f119c0c2901b09460ccc25394f908d2178414a86330b7644fc35c822b030a119422c8467000e0d24080810b051e0db49a2833704c20f8490f43378f9a0cdc7ee40078666128c4c784650d86129ca7c860d08d2001c2f082950c661ae422c8467051e0cdc7ee82f3072209842ed80af0a3e21144259109122e12b40c68f7327263d9a256c51f094e53e424a8553052a2bdc0968b00866f06443cf8bc117ee30444dc8be88667119c7e5418588ca11a4233810901e613840c28ebf1e5e41947a9818d00f241a441e8fc4830b128c14a8185095a042423383331d521254251846702125644b0a84a7052a12d48598415066d12d62328467092a128c2538295083e2dec5b98b7916c6404c34285912b150cce25184ad094e2c744f884d5066512b6233900c89334eac80d44638d0a1a1c63b43f58d8a366a1eed0c7082e42ba1e9c28f07910ebe30a861916390dcea6a8b1c86d3316c03c95728697462c397803126a10cce89096ca86530da41a8432186620a548668a7d144a05bc1478d8113390c761798350805b18fc2f783bf0ba224a402883bf2212209425a802d2c310c4e9c584d72d590c3630389f0861718240e442fb8b56) (q (ReplayFast.packedGroup 6 0x2bf2026c025007e008c2518019000e11a423384a7009a01d427084d702920d240e091210a6e02ba03ac04d0032009401f802307be0f84003846508d2116423384950946129c53e90cd038605c403a80b9038214dc60a80c5015f16ac3cd8f1880eb11a423281c306f6263486681090402009401f80230946006424a84a700161d6c3848dcd0e024754207812c809b11942348f13004b00fc01183e109460064198846508d2116423384a7009a0804071802500ea138426b8149069207048908537015e47542d58fd9237234e41c585a680eb0094026803f0046128c00c833108ca11a425390cd131a070c512837b00ea1b9c005875b0e1237348ea85ab1a7206ba03ac469009a11940e18a7d02e2058400c8109219e28944c690cd004a038c1008183007e008c1ef83e109461164233849501720e140e08537182a01d4062c30f0e5a142c2068601043901d6258837b09460cc4003846508b212542538109052a47544f881eb0b5634e4ac28803035e085c13083b50f1e39dc3b188bb1166211442588b122e20a3c88489170a5a160c6808619130d0096026846501c20094234804d08ca03840e1837b003204244c683e1018a433425184a7007e01d48ea82010306008c1988007092a03cc09986e700161d6c26a87090e0216aca7f8799042e0c341da88b7110222840b28ec5048253dc41e82e482cb16ac3cc9209076904ce234846503860dec4c684a3094e006401f91d5021208049848023000e119c24a83850382133429b85bf0b5610043cd8647025b0bec5bc40e180ea0064084804d08d21194071803f00460f84251800708b2119c25380f309c2135c0a48349038214dc2d587a10f3602bc83d907f1d9600cc09940af8cd6098490f4075809a006403a84d70292529a03ac0230e5a128c24a830f009a0f7c1f0846508d2116423390cd018a070cb56850b07fe1354244821d01723054300404d807e008c251801908ca1164253804d09c21354388870900ea529c08b8afd032206343e98d0280eb008c026871109aa0064251803f0dce0cc42328459094e01d4a5391d5022e202c1c68f7113e622d44ac97030f4a1db429d8b9480eb013400c803f001605ba026c03f00460f8400c84670946129c05c804d00ea1d7c057812d0b5617347878101021607ac070412d80320424251829521fe0aac011875f09121d5c05c836107be0f84003846508d2116424a815902ba3b0c4bf930309ae0d24164807723ea3a9480a8f5f1f66175c4d740af8032128c14a90ff0556008c3af84890eae02e41b0803f07be0f842348459092a1e34057815d1d8625fc98184d700ee0d22057c4a3094e53e48ea8117071a02ba070c337070902be25184a723aa183414a828f0b5901d625180230172013400c8109007e0cc4003846508d211642538c15025a12c426b90cf02de01d48ea811701c205941308e77015e211488496191ff901d60b7802300320cc423284a70e5a319403a818515da27cc5874185976e32f461e416f8046119c29b803f0946129c2d58b1f00eb006401183e108ca11a422c849509460424ac2810b2c2a01d2096c023182a119c29b8109007e0f8423284a3094e0e1409685ab1c662c7a096c01909460cc423284a702120404085830705d20bcc07086072d5a56140ef959706ea30dc76340e1a3aa045c1c68fd8817308aca44404d803200fc01183e1000e119c25184a70202042c02683610ebe02e408b8191031a04b41c2830705e63c3c0708fde825b135c0f58f650efa03863cd85aa81730f7c00c82950946013487f82ab00461d7c244875706c2125422c846908ca0f840ae8ec312fe4c0c26b80ad86921b0c03bc78b1bda0d9c180404d894e128c233845908ca001c011803f0a6e3054026872d18ca2bf203ad5f112fe0a04041404d822e2bf42d5818d0a761e6c26b8f64807f1194804810b0202116400380190946008c026822b132e0f840e0875f0e7a00fc183836d00e900fe01f900e80eb042c080810908b211a400380190946008c026822b132e0a5489f83e107be18cc155848906c21cf41c2900f007e0d2498194ed0fd202e43be827904c23f5a026c45908ca001c011804d00ea01dc251801908ca116424a8109069202b4b0a831501c204b2099c63f1972379a096d0091ff63a8c7f88fb1200a023c2b540e189ae135453140ad80320d241828459021203cc70a8ea300663fec8058f890be24c5443e884d1bcd01de2348f1080eb402c251801906621254253810919263704b0a8c4c809b1cf4388900f201200fe16485611ff5008e25180190662129c14a80230c6e425a011c0190046128c25394a52489008e251846709ae135419440198946129c01f8fc5092a006482391d508ce3ab4a788f0d0b56202c1ef83e12956001c232846908b2042414a80f300462e145ce8b79171a19641f2804d1e4e415c8168eb907a238641478033144e1e843c98299042e2ca41da827f1165008e25184a7007e3f1424a8019208e47542338ead29e23c342d5880b074a001c14a828f1a72454c3c988bb116622e4477894b00462dec5b98b75164657a424b872480470a542878b81171e3d144f84019815a006424a84a3094e2e145bc8023173e01d41478b2880eb129c14a8b9d04ea03846da888e8047129c00c8295173a205424a8b850d0a128c5bc8b51074a) (ReplayFast.packedGroup 6 0x128c060800706d2041c0798b371e0e43447de8e9904c23c840468f94813f022414a84a30c6e042400380230c1a0a3c06284a7013e3f141a48757080e513c52f8c9305a6342c668880722c2254445e93ef16c5027e25180070212027c24a9647289d027e25384a323aa03142d5880b13e202241158295055618dc071860d051e042c08081070182001c0849551077622e44a5808b1a7227cc2a2811709c611d44fa84950a6a051c04f969f08aa0d8451c8f951bd6564c7318f068117341c2dc8c7281130a5425182ab0c6e008c071828f0216040408380c1000e129c08480f328921c6439789ed03de31040a7815f062e36f43b2880302663f144ea91d513e20e94aa883bb1bd6564c78388b325da022c04482668267042c01180e3020e030414a84a30556040438c89ed289207bc0af8dbd000e0424a2787fe81c7128c011815d06a2038c3af8349051e042c080822b02660db41d540e3804605741a481090662001c276854501c6042c08080c5094e128c0b29179097e37ec00c908317c634e4a7541658946008c0ae834902120cc400384ed01c612c414780c5094e12542ad8575142651e48198b6282bb0a3c01184a7021205743b38d3b02c3128c7e287670f4e0f24ad0415d800e13b42a280e30962031401184a7052a05840e28b0b02ba130425186370326200c2ba94f9059a1f0a0b0c28f2cee05762518133800e040408582950556362a071c00709d103867208b7916c61ffc90b40c5804603140708350818b0a3c07080c5004634ec003810901e601e40718a770809038e25384a30f4d038638480c4818f1e9c93894790685031601180c501c234ea062c0c50046129c08482950946575c071837b018e0d443d386371f921ff448783d32b41038e0608714818b031407184a3018e129c14a86371f922e741d78d0881c7008c1a880e1818a031e06088190046001c24a80c70ae6294c6a984ec818b45a4060c0c10bba04f413288970046001c08482951b060aac08180c5055a237c0ef81d703ce1c64018826d2ba60dda062c13d052a03040d680c50212001c44b89d4818b04f41328023000e03cc083826d112e3eec7ca8f071f7a023433e8dbb03063902060c02302160404132813d112e001c08480f304da0a3c07080e301823eec06284048183225c00381090181038e0708023027a001c08487ff145251e2070c023027a225c00381091d26590c07094790ffd0386011889702123a4cb21826d1c120a3c085810104ca04f4003889f018b19f40258e41192a434c29340c19452227a05cce8f12ce39f2011d1c100462c3c0118b1f00463a4405c838d15d902e601180b91d2203045764023851e02e474884a7052a031440980e1004653e4071862d1a7222e44a5873b13f24934489879b165d038e40984a729f204cc25394f9052a128c24a870315ee1ff42a684631851008e07080c501723a4425394f912da038c0ae8b91094612544d1870315ee4284697854d0045057674880b9018a038407184a729f2204c099c5991242252c590891316dd038e1a28a7b0e764a6a070c0b91d2204cc0708b2f25522bba070c0e3026603143438e91094e53e405c84a3092a03849f3929b0c32414c5bf40e186720cc42a28afd01c238ec3e989a3087a47bc8898957169903860708c5c8267038c74884a729f2031405c8b2116e2128c24a8af70a9a1a1c409859927ce246c11c861922e248d466440e389463a4405c80c50e22038c0998813094e53e42cc89211296246c8b88d3902ba327c6358db1092a33220aec735164104ce25394f9000e04cc2a6854715ee551c24a81171582517c4d9861917dd04ce25394f916e205845bf40e39d22129ca7c80c501720d1c071813302ba2dc40b0c9b9165d057666a89852a8e4bbc2d541339d22129ca7c854d092a2b0457b80e11365038e05c80c510263a4425394f90b32249c45e89211296552c59087350031031605c82951d2203145b6829518664a6a062c29520ee2c0205cc4a716d6129c5d080b91d22129ca7c8007021203145db838d01c63dc445d88ef051e306c660860d094612546258c531c4e51e2071c4a7098a0cc474880c5176e0e3405c80070212128c24a8c4b1d5a314c50c860d28f103863068ae4818b02e474884a715fe49e4251849511722de43348b8481730a542538b9c815f156c3e940ad8ebe1d5c3268c9880eb444c1c087e2809b5bfc0da403f927e028a012c51f2ab6279c2a48bbc804718642318c290865001e00d846508d200940038f1280332dfc57c8b63001727cc5bc4007809a009401f80230e7a0f7c1f08019000e11942348459094e042403a800b09aa1c4438480ad015e1f4c505817903360e8c2f48f311e6a3c8c7998e7f078218fc2e8820f0da2107c49540af894e2bf2056c3492b0e05f457e407580ea0134012803f0046001c2348467092a128c2538109070a02b429b80af09de13045d989852b0e585420740ad88d201d400c83850946008c05c8025007e0f842328459052a0d843ab84890ebe0aac87f80c526061304056897e818b0f7c14a84a30c6644fc003846508d2119c2538f190f3616ac2e687e90d860d2203ac04d004a00fc01183e109460064003846508d211642338495094e0a5427084d700ea44fc3ab815d1e321e6c2d58f0f04260bcc6a99095069101d629b8c150a76))) (q (ReplayFast.packedGroup 6 0x1abc3c2835c82bb1ce469f9303208e45d41a88d872b9503ce07980132e0e34e44f9866701822be20a7c5d11fb904d68a988bb16e623bc957843d24ee11d47c884d5182904ce5bd8295152904b60188538821718e41cc83f30f99042635b84911139041e35b8897000e3a4c58d813d04ca19ec33e846713223e8425781070212042c61b88e72b320ad2085cfdb135a0ebc29c80608213001c09e899104ca3e8435b8a33095d041e35b8657187245cc6178c85195d03ee36486cd023100b60168844812303ec57c4035806a119c7ee40359fae416c74d81071faa00d420a841f08d23f447ed8f092ce61164232873d000a3f4c7ec8477088e238c018894307ea3f7a01ac09109b6041c7ea809109c23d54089905b1d3600d47ec84691e1248fc09a845910b624f47e94091820e3f541ec865701223f7c2328fd90f9a1e6c52e81090bc211647e985b10a4217a45058d0482133f7c2328fd90f36041c7eb83d909ce195c3e68fd50d8a416c74d8fdb0526174c686895312aa1d9c46688292cba20dc7e88f7f0c120c4c9384107820e135c7aa410782120f647eb905b1d3604bc26a8fdf099e3f642348f09020e107c6188fda821313547e88fd720b63a6c2678fd9082a0f6432b8fdf0f9a1e6c5bf41078cae15143cd818d0f9a070c5fb4105801e054a080cc4b1872371c65b929a81c712844e640e19a762c2c8d18586818b07f496d919a8187029450240c182ea308486e81d7019502de8308f4a8157497c8cd409d8a320b2c05b8f52813302647da86b5027a02647da85dd112e18dc0d681032dfe3eb47d8809d13de3a5a04ecfa7082a46fa04cc4671f5611bc782845d1f5e023c2ea846b1f6609b47608fa8811756b4a444017804e005c15e40898ab6139a03cc721039500a67a591cf2915008e1d192ca800f042c08081070046001c084808900f20264045817503de02741a4831702be056c251849504fa352c13094790052283c298409d811602640c1808900f2041c0608007021203cc2b1847506d202740618fff1d261f144f2409d800e128c044807902120c8c588408b80460274147808b14ee3d2c585808900f2001c08480f30809022e251809d0132022403c810b0202008c00384a70212022ca3c96430156106437e871911be3f1474989f08117027404c818301120a3c08380c50046001c253829501e61ffc7e289f123aa16acaa8880b077622e44a580ab192a0bec683808b0c222792055c4bf072a05ccb79409d8132042c10d8109000e022403c810b0946008c1a8875b018a026424a80c1020e0404147834902ba1c04a3c84a7192a02744f88d7a813b128c0848007011201e4085802306a21d6c0628099092a03040838101051e0d2404e815d0e0251e464a82951ac635fc253902b1cd2021c507875507ee17a422487dd166e132c1b4818301e6561c4298e152b2202c46dd820d0c8246d48ea88451f560a7c17d8a5712510276011834901320a3c0858101000e12fc78185751a8d02660448079051e042c08080c50046129c0848099013a02ac25183a304c24144070878923e61f1c5429503062e3a4a070c98501c102ae0038109011201e4191409d8182001c04c80c500460e8c04480790216040408384a7021207bc4f680ab013a128c19190508157031401180990746042c08081ef02fe0dec25394f9011201e437380070212590c21d9479130a041204cc08900f2041c06280c10046001c08480ab03be02641c7819b13da0274b21843b28f2390204ece9306a20d243aa832e813302740448079021255ac04c409d800e022403c8109210602ac14780c50182008c25382952c8610ec82888311c120d441a48da50eb6027430184950d3502ae0448079051e042c08080c50046001c253810903de02acb218083087651e48288e411c1102ae085810103de022403c828f018a008c08480ab02be0d2458583c9071e3eea055c08900f2031401184a702120264ab58e1513ee12aa04cc08900f203140118007094e04241c7908309464142044c02302660d2407180c102120d44397812d0132057c0ef80ab01120a3c14a95911636053c2e1842b07c61a7a096c02302660224084809f01c60a3c0858101018a001c2539643010610eca3c812d0cd60062096c10b02020a3c099808303de008c1a4964326060424003808928f210ec0718cb30182041c06284a7106205844988e4122ce16f47eb868b23aa47cc09641618a4e068c9db8474815702ac01181330692022406083510e5e038c147810b0202041c0ae809903be053c2e1842b09462fd20a7c02302660d24044809f0216001c2538109042a2a044f894791add0266147810b0202041c06280c1004607bc197816113da20c46bf85c5013102ae0a784a30155053e04485ae81570304084802302660d441a4872f0112305404f80e3051e042c0808107018a001c25380f30996561c0ae85ab029e55ac1308853011a05840ef831709f6060c0db80ab2b0a213c3cd88cb1fde13e4747416183de19ac1b1832e82bb0eac0af8f0313da07ba0a7d1d50b561e841c5879d09f22872099c0230112027c14784a70212058204fc3310ece34ea044c28f00460a5425186370112027c1988b0b11be1cbc709409f8112008c14780070212027c1d583491f8a04cc7de841b1d3104ce0848023051e022404f83ab0692) (q (ReplayFast.packedGroup 6 0x48e41638a83090e51e4025c33d009501f601886b7052e01f435b826500c604f4040407d912e5b0c8d188211206162c19b406380b6225c89785e30d6e04f4338841d19fa49c40ef81d703ce055c03185bf0dae027c33a80c70ace144423383e900fa51e41a1804b827a016c44b826504da012c7dd40c78d6e04f433a88972472031a04fc13d0d6e225c04f80312d86125a04fc8210581018e2f1805b112e19c4293841c80b708840e2805b05860afca8185bf013e018c2b782331262476a031c13d0442016ca818897058616dc35b809f02061d9c031809f0442016c16186dd0b6e16fc15f81c50d6e082428482351422077c57a828114d61eec411409f8442016c16185bf2a061adc44b809f063e1d9a04fc09f0442016c16185bf112e04f491c91eb064a46947e2409f8442016c16186dd0b6e16fca8182bf038a225c7b5935123d60994136856f14d6077c284809f0c3e476a031d1a50f4d016e09e805b0042088411985bd2c0a08b40e281b5023e1adc1298081112e476c0318b3a80b7119c1328221024604f491c8021038a1adc1b983c728f2397402d828d052d0f1e091813d2472008411081c5112e0f1c4ea89ab2d5a4dda1e3c22116150dce44b813d24720dcc09e82210d6e225c31b82ab04da00c4ae988ac86e73a4c5884221827a088204fce93013e3f141b98b108443088444b83c7231614b44be866d07a211ac0eb8b3b065914b61108897078e462c746846a8a4f1adc11383368a43138c3a384e688d7225c233845d08d612448238b30878f225c1a58982858311ac2cf422184421adc44b867b0582040c3178f4b03be075c0f38dbd13062eec24b42c18cf619c411092390d6e225c3b382c1044e52a489080c788ce031a160c8970ece3d2c20c42218d6e225c2f180310db219f413293b523465b0c2c38337044e3d2c1108061052d089e1138296852b15d42734081858e02047d04135878e4d02040c45d010103be07782c682131a5c09a40ef8d3203bc084428f806a3f3a0bcd15d02f1086e36a8787043906d615f82c1004243f208ac06b16360ee494d9541117622e42a2885711de252c589868527ea06d40b38657022a183420f821b07b2033c23a9257087506d694d85452bb64b5c92a93f5014a00cc21e8657036a4b0c62841b5811e151c47b961881572c6c0558295176e2ec45d684a924c102ae1478c43036a31540559264851f14841478c3b187a03642a6897a8a43499495488bb18a6482c10945198d0a554a0b0c289052d01fe3c8807e8037006c0b041358036304a003c0070269042600381088183006c06040e9803603a2056c01b0159019600d806480bf001c02f4511803646c2283c01b12f1076e00381da85e3001c1784505800e168a08ac007022906f600d81bc8177001c05d4503800e258a280c007156513e600d856489e3001c40844ef80361a52272c01b182d137e00d8690899f001c87d44bf800e1cda1bcc00706f112e6003850083bb006c0ee44b580361412257c0070a9d11ee003847a895b001c3554383800e0e0a255c0071ed9129e00d87828947001c6a04497800e227203ec00700f9125600d8ec283eb001c0fa4489800e399223fc0070ce511e600d909488df001c436446380362882230c01b0be9115e00390588893001c6054433800e2b4a215c00715b9108600d8d24883b006c71f441b8036370a0fcc00703f1105e00d8a64881f001c661440d80362ed2203c007244d10160038aa687ff001c75b43f9800e2aa21fbc00720e50fd600d8e5887e7006c1fc43dd8036115a1e9c01b1b250f4600d86768793001c4b943c18036325a1ccc01b17350e0600d89b486ef006c518436d803622221b4c01b08c10d9e00d89a686c7006c764435d800e274a1a0c007136d0cde00d89108667006c44c4329800e190a190c01b0f090c5e0038a8e828b006c0a2431380362192186c01b0dd50bee003946085c7006c29842d380364372165c01b05c50a9600d82a4853b006c14e4297800e0a5a163c007095d081e0038206857b001c54f42b7800e266215ac00713290ab60038a8c805f006c0174295800e2a92147c00715690a1e0038ac484ff001c548421d8036087213ec007157909ee0038a9684f3001c5664267800e2a8a11cc00715d108ae0038aca8437001c55b4219800e2a5210ac00715a9084e0038ab88403001c54441eb800e2a2a0e5c007153907060038a98837f001c55041b5800e2aea0d7c007155506a60038a868347001c549419d800e2b3a0c9c00715ad06460038aea830b001c56c417f800e2a6a0bec00715a105ce1f08ce2804b009463089e718bd05c6081801d806200720b7caed0ade43ca09bce93006204da0b0c709037d04b60968eba82bb08245d5413585020a5a092c81f2796468c148812482670cfc1a040f388d208da009cb63002612945bc4013802603cc35e847e81e703ccaa38d390a8a004c2c686b7248a124c0ae40f38662428435e8aac8027001c40b8b7f0b1a004c8508d392a8e151c922849325de33d456d86672e0d004e40f872f00260cc43ff86bd26dd004e5bf8d390a8e2ddc00380130e5e05841a3881716fe34e42a2800d103e05bc2c686b70d3a124c099854116e603cca2a85cf0ec204d444c8b230d1e089c485914b21aa0ada0b7cb7f02cb4aa457c4161903e1da40d486270c42) (ReplayFast.packedGroup 6 0x48e40718023013e1c24041956b0e223902041c09f02b248e411b82f506d9008e359809f0d7a056491c823714921db419887090dce008c24984a5042e5854a3c801316fe0a4411780832c2206d450d8d392a7506d61848cce813f1af440f876102b248e42498d5528f21d9c1988c150046038c35984a50d6e139429b82db08b6156c32a891504920d7a011d2390d6e1af42a2833d02b21acc24980231aaa08dc52481b5001a1adc23a864f0522027c22a87892595027e00686b7013e09ca0dac6b314921db43aa83310dce038c249881f094a0dec17a83a322960a4411040238d7a0564a3c8013001a1adc2a28475094a26141488ddb08a606d4388907d23e6008a0dac6bd02b2207c35b84e482b31af440f845902b209940da42db86e65612132c15906f648e409283310d7a1acc23284a50926116407186e70e12292417a83a30eda0a443e982210afe0db412cc2db29d10886a7c902107060c4c1d988bb10ae088448c919b18ed08864058a1b0a865c1c63a854d01ae2efa0acd239024a0cc423284a508b2038c00686b7017600d40ac86e70eaa13841108be31c82066c20284d504e609643e9807307c239e41fa8ea30a1e30045e48c0527d62f7a110c71102b302ec91c81250d7a1194252845901c6207c35b8c150ec258fc394872b02b20f7c11082651c2a5bac2d542658502393a0acc81f0d7a305401a80bb0d66066c1ef822c824b1af407192390203049474940e38d7a1acc40f84a501c61164232815904ca0dac3b391a30b16179427084d51206088429d838702020e3c130802520b63b1a1c3c00d0b410dae0ac80e30d7a1acc249881f094a0cc419b8349080230544f8858b09aa11c46a241b58ec209840da42658d7a038c23283d10662099219ec7090c8906d61ef81b482b312941d48159078d038e35e84a501c60e1c252833d02b30cc420040e3a47208dc07186bd28f20db2071c81f0d66124cb0a9239046e0d2419b833107a21cbc010948b04be038c0ac87d884bf37b432891230522097a010c4031a9600843ec86f506d6038a200cb0f2a8e2c621e8c81f094a1adc3848a5b0ee2012c62443c78d7a2b921d4c6bd094a0e1eaf289f087031e744e7437385223b821b6c01306910d8e0398eea86b3490458e93030a2a5ac2187c1e109f50b6e18782db21590cf691c8236866f44641a840d581aa03f2071c9c3001b038c35e800c863f0c4c012417180e606fa079c0cf10de05c2006c00d08d21284079846d09260d3c1a8801328f21e046a28d4a86272614039838281e306343cd80f085131c24144430f883e104c76d42db9de2105485e42d7852e0a04067819e85ab09847ca403b80763c1a02cce9901c609ac74c942500ae01647e2923908163914236845f05ae0b54161826308fe1fd4b618749079a01f4ab9959d079e23d43a58e07118a40bc49d903085af0a0c74c42d593de3a62161cfbd20b63a6201cc18d00724e02160c77522390a763a18bcd27f21472144c13d017657dc189913c81870b5c21e80c32585096e06792c282730d8c6d040ed8e122064a32404b8276012c44b840b14b61c242e685730a6e04e412d8c57069203b41f083df227e1fe41c093030fd2148427381719aa611e2076c8970e1215cc62b853701762064558877901da05c4a4542658e12234c51b897709dd012e0258f0c84b702ec1ce86bd0e1220645178766846b0b1c22c87ce846701cc15e413b873a02ee09d8f0f112e1adc05d422d8b0e07c43cb825b0619088635b8ca2840b28b414740ed94ea03b2093c205024d078e09e8358836b1adc81441ad83f62d8a041c1d7010504ee09e87ca82731184398409981323eda085c67d0215048e164804a805708ec0154107871a04e2081c0390aa103c616a813a81df197452c40c784d6078a04fc6b720b901e6163846908b211cc246405384ce01cc58f401b8922006c410805316dd006e8a68af700362dc440381f503462d9424f8b630fe22c3a00dc183093e15a44be81d701b6014c5b7872d2be21c2400d95c309da225c96380f11e1d014e5b28079093e2d8c30a8b6503460f8c69088e9128a014a03cd30316920ea42b3849f16c6313c2588685034603642fb8b69013e07d457b816900f2167c0eb95f10a162dbc38e8615101a14644b48387030e25143b9852509022dc420a841101b6426203cc5f716d2200c40e882116e22dbc3b980792a65027e9818b490752127c5b186850bee2da42b8934d229a2dc45b788030ee6185425d40798d0a068c48688b111da34841f1930316920ea403c407d8096027c132826f027a19c433d9239082e031c07783370986531403e94ac81df09b409e923904de012c0778107018e027c13286b70c12584403e82c681df012c09e9239018e19ec338826d04de099404f86b701de17e42fe8a6706da079c25c40ef827a0cdc27894c500fa0c3a04fc6b7013e0a5a063c14b02e5027e09e86b708ba0b1c1328ef881033f049d78f9480fb077c934829c80c70a2416d405b82f6066a025c13d0096016c35b81ad01de0a5a025c05b00961adc44b8f6b00c64d44395955680c7016c35b8f6b0c6d016e02588970ece016c13690d113ad012e33e85e30d6e018c03e871b235604f4b4e8467010212443518401112e012c8d2904e809704f402540818d6e01f4233813d0bc61c6cb4e80631046))))) (q (q (q (ReplayFast.packedGroup 6 0xe691c801f0062124406d87090e2e51e475691a51839008650384e6803f207406d8491003e009c33e8f2d04d6318a00fc0db28fe3cb424880db103a15c433e839d297e354c631401180d6004402c8f06802301ac161801f1ea604f47e5803d081617641ea88c511824414465884f1f8a004401d86e700623f240108f95007200f420585d907aa232c4318c0f02a500e67a9818b04c23eea010c93b0bb200f43208827226e00e4731852327721994350818900420b0201dcf53007a3f2c2ec83d5118e24147e6803b1f2a209c7318fe310ce1bb428e403b84c228aa008c13d003e102c7e5801100d60b0c7a985d9007a0f544608fcd14023eec88282d507ae50ca008c13d00d60b0c1fb801f1ea600f42058fcb0bb20f5446088f31f8a00ec2688fc30226484c0c58fbb00223e9c29584311f7d004617780df00220d4c4138f94807702947a98fcb0bb23f1c4d081050a35007e7e2806b058604f4205804107c217649f293e300ba3df47df83cf1182231c46288cd1286245c49d8993003e3f0c26c8fcd00f600ec4cd8fbb14860bb42698fa704d23f1a03dc26b13363eea00fc04127c6017400f93e500d60b0c1e68fc50592274422b8a43030601ec40d90d1209a138c16c81c5041215543d5858d1d9d0f8609e8fca8523193414840f18bae03c212bc25721e10f5e13a802487a313ac74d43c788ea0eae226825885c715d4171845108e90ea633086630b521bb430e411593160092055cbad176e53e408a80aa871f4fb41f588b285af0ebc1c0400b80160b5a119c00b04650586005816080f3002c03c40ab801602aa113c00b044d04560058114846b002c11a40078016001a1c3c00b16f500fe005803e8117002c045438380165532026c00b0099076e00581da8703002c58d4379801614021b9c00b0fe50dbe00584ce86db002c25f436b80160de21afc00b0b490d6600584ae8677002c23d4337801612b2195c00b09550c9600584888627002c23f430980161ff2183c00b081d0b6e005862c858f002c90142ab80160aaa15ec00b29c90ae60059110852f002c41c4291801659f2137c00b095109960058bd484bf002ca59425980160b1a11bc00b104508c600582bc845f002c63642218016336a10ac00b1745084e0058b9c83f3002c10a418f80162f920acc00b168105360058b8e824f002c672411b80162e5a071c00b1a6102de0058b6c813f002c5d2409d801633ba02bc00b1a6500160029672804b002c14b402384d603342b9802500fa02ecae58351017e015c25e802500fa1f34ae592cd04c602ec04f80b7013a008c071906313c5038eb2b8f8d040e36ca011c0bb00ae009403e92cd2b961f3425e8263013e02dc3c683d91a7601fc7ca8fbd1f961904011409d9d0602748d28f5315e23f1c0c78fba816f138426c886f029a24c408d86070656450c20c409f80fa1f3437395cb259a02ec09b86cb163a07e409391a51d32027c01780b7013a046c1f98fc4816f1414612850710e2308a04fc931013a2c2202bc02500fa50947228057001615cc3f3847e804b09bc87b803125561dec3898569259247842b8881d0176036c24f83511a7648e40128e931c1208c4305402585723eea011c5d922660f5a010c0d701a650c2009c207060d003612587668017128435e923901c600348e08025079a004c04f8021094a25b44d482c303721c0c080800b0045009691c809f046d004e009809f0042129401287a68027056400980e3001b00346334013a472084c010801321421194a3c402582be1ce4285809f016d004e91c84a50442004c012802121420964109c09f1a9d004e110809f09263ab4009947908b21f4c10984a50042027c7a58c4700262c7434e829129f2201461b8d671afa550419d8bad14122834344421384421294249809f1d5a004ca3c84590fa6008458e8217052253e44028359186e359c1178c53187a306c91a8891042622e4aef422f901255043df4221813e129401084931d5a53c469b4023813e008a0dac3812b21027e010809f069d05668e080e2824b273c3cd9590813f038c01084a5001a1adc24986bf0d66027c1bd8273024a34fc92291c106324bbc6f64125894a004c198802104963a8c080c1012b421002080c07302e2072c95e81a2813f004c35e824b040a004c24980e304960cc401084a505ce34fc200809f1d45038e0718291020200842528a770831040607181011f8a008469d4101894a038c91c80210d7a0c92071c02106a1008e5bf911300a63a62010c021001a1adc139923901c61af408080210046003409281590d7a0a0411084932c2a48e435b81b51479088640f86b31dc207c401080230d7a003423281c309c230520dac021004648e435e820509260564b0a800d036a1e743d0947908ca070c270836e836b008c91c81590502296c252822106920c540da80531d4506d61d585aa82b30084011923914b6038c35e86b3103e12947498159036a088419b83490fda097ca4585ab1c2908860108023001a54aa0dac6b72dd6119419141598d7a008c91c80e3004200347498125802654ac1a4402180460e6c01192390d7a207c3598493072a05640928337069206d48c880210de106d635e81592472124cb0a86f082b31af4009923901c60d24080409f80e6068c48781ca81070e8c41740238d7a056491c83230d7a) (ReplayFast.packedGroup 6 0x1f6c4af8751214200f4775401b8036127c5b1803d961e01cc0d1401b893e159c91c8ea5161e02dc00d84910ace579c0eb8041269a07d401e801f16ca020c05a4041a69a07d400f85f72be201041f1923d16d2094466e40838fe248f41f2880719c100f600d849f010602dc00f849f16fe201c11581ad148e006c01e83bd010a176432c80e10a8a152c66683cf092217dc4608cc919961a148cd923d07ce214449488e90e46495419a843d0fa632aa070c49f016e021400f849f16fe02dc32c801b007a1764403822b035a291c1de873d0b1a159c1e7849124723ba46ad88c1118e33244828685233648f428b885509ea0f9c99d81d0810b007c5bf8807045606b48ab84911991020e9a68bda80372dbc24f9239093e0c24a9780b71dd62d8c289801b16cd01060c2817d0a9606ba01ec2a903ae0214410803d1b9a30c4af8403d810a2c3c24f828300820aa41ef846908b2119c2ce820303b2075c410801f026e00f41c287110dfa020c16696c301c23a62166c75506920c541664083810600941f681f2859b0d2419781e9804a0584113893714da086c53c403d89aa3054a44803d073104de0f48961026e139c16689e90b92045418042cd822623ec76c41378dce09c409b42a9810a1194af34085850602dc24f8b0f059a010491d80311a55010691d849f00822084141801f03ae07642ce808508b207a461889610bc2011c26b806911ca106c2ed81f3ad560092042c49f050601042ce87b71da200c476b8821003e021476a879b16e1021644b867b03b90106169820303aa07cc4108283016e127c00f8b0f0b3a021415484e10ece462460a804105e600d41ba8d2e85530a0c05b849f003e2c3c7698ed10c3200945bf8bdb237e152c74c8ccd069203fc17983d0810b04bc410801f230e462c37384e105ee225c76981131daa186415484d90d422dfc5ed8e9b06aa021466642d3893e2c3c05b82832bce1374166ced30c322d8a161c68521e90b06315836707da4a12156c39b02250806067820084ff22fc089427b873a044a134c4650875099e49b802484630bd417982e720323d841f88fb48433002420442018aea4b0a0fbc77d075649d201cc73d007107ae8378fbc83cb237415341cb890609620e0c711022506fe17e90d1022506a60a4811283173e8412c417f881a044a09fc2ff059a044a085c3010225041e5158303022503b65d3801f173d039609d8112816b068c07680b5035203948e08267071a041c94d81ca820f03948e0813f04cd039608381a3074a02d40fa80ed01ca05fc0d4823102260e2408581cb003e2084133849104f61a1495286db071e49e2085c0b50352068c089838901da4a6a083c2310346205407680b5035203940bf81bf0216044c17d8389076e041c133801f242e072a085c10b2382099a085c1bf034602d4072817f0352041c93c40ed81ca05fc05a81a90a92152c0e5801f04cd039608582670efa068c118801f00fa03b40df81cb01ca123c13d87a3040103960858267003e072c03e877d016a06a410c80ed037e068c0728159a382044a085c10b039604fe24f82310216072c248827b0d0a02d40d4821903460e349f686190401042e05a81a92552068a05ac23102b2062c05a813f0216296c13388bf0226068c1c581cb266209fc247827b0d0a158c409807d24b6550445d88b311de0cd4060825b038210f4b4c418b816a042c0ac8a5b04ce22fc08981a3071604fc0e5807d03d6496c45d855f11de123c12d948f04f50566085815914b6099a0acc17f027e072c2a3813f039622fc08985c10345042e45f8113037e042c13386ed027e072c0d182fb0e0e4fac0e0817f019705d42af92b503ae032c169410b827e072c0df823110260e7c0d18449113622dc4af810b03820f2499686e72bad042e1cf813f037e11240d1889b116622a445f81130aee042c13f837d24ba05fc8a882992b920c5a05ac13f0346112405a815904cd02d610c813f039608c41cf8a5b016a06fa0acc13f0432072c45f811307165b64aa0929b037e143c2a381c1018205fa09fc01f04ce22fc089823103460e2c9a681bf05f64fbc45c894b093e086428c849104f504e607584a7027d044e59a813916120ab40fd811302b220542488159055a2cdc3f88b388273127c089c2ad004a2cd40c58545167e01f40fb81130a9204e459f92a9168904e62e6804b02723242089c1f7031615140f2804b022507960f28b3d03150796578933111862cd40fb80c10582056459f81fd2a82498c0f288bb0ffe23bc13442c182b22cfcb739547117607944778b3704d3062c2a2815900fa123c12d843d24aa2ce20fbcb3f166a05645a18d3b1612551cb6d87a3091e2ce20c5c159167e467449388bd166a5b9c69d8b3f02b22cd490e919d124e22f40c596e70662230c0e2953503ed07168d180312ba5062e59f8159233a249c45e8b35243a5b9c1bd80bb1a7506262b989ba8227296c1448bc681ab01b406a40c381b2204c0614105887a4b0a06fc53d09ae11d206dc0111d3101ee74c8011247101762608c2103be14f202cc1e703920cb2020d0db29120f0a01ec3590ca900ee3fa8285298100e630d82d6803f127c00f87090e2e0d4400f8031268e19f406d87090e2e15c43c680390dbe0d0c91c95731f7609ac13084cb00760f547de403b918a24ec7ca96671f95)) (q (ReplayFast.packedGroup 6 0x305202ecb71007b010400d803d008202ec1d08105009602ec1cb805d037a0e1a02ec04b01760dec3848813037a2f6c65587450eee04bc0c496a8805b006c016804101760e84a7c810500ba01bc2a4859502d20dec48e916d032e04bc384807d156214dc22c8c3106d901be02581bd17b50176020802d003600f603e870910321dc45b4402d80ba2da405b803d020a09bc00d802d29f201745c885971242215448d88e900fa01bc23b80a704b101be0378b71007a0414137801b005a53e402e8b910b2e24844a588551236242448f88d9161e01c405795390c3201cc21391a1013a2304634926e80e30f8c082826f003600b4a7c805d1722165c4908855161e00f406a807111a2233447088c1161e0414137801b005a53e402e8b910b2e24844a5805f016200941e7909907b208d2058c07d08ca11b422d83cf21264274223943b1e7101c61f789350be60ff2037cb71003600b4a7c810504de2c3c02e8b910b2e00f448d88e900fa34840378071214e42ac232846d0cb2116c8468f3d214a0794a1d4071961e041400d802d29f200f4037826f00ba2e442cb891b11d234845b892ad121201c46648bdb18d654cc2588bd71f42294412496e080e3041400d802d29f200f4137805d1722165c48d88e91a422dc4484848f17ba54cc2589679161e10c42178e1480df01cc995403d805a06bc082826f003653e402e8b910b2e246c484817d030a54cc258926f087a07e4490894b123a45b40208b0f00de11dc247822b0e6a54e413e87cf07c64cac03895fb007901be01681af020a09bc00d94f900ba2e442cb891b121205f40c29533096249bc58780411242252c0fc805f123a45b413c832b0d0a11044fe93ff0c1e009413a803d25da38ac07d8877115e40dc1298286807b05a44e28195080a04bc3888384805b00f40c1805d020a09bc00d807d016e01bc15a818502fa10cc2c9891b124223a4484894b019e035c21e848f04f21a1422086a702ce51bc2328437064a3d0c77490a7016200cc01640d7a4da0734939848f04f101be5b8805d020a503402e8b69016e0414137803d020a2c3c247806f01b22d92037d3411236242447481fd030604d4502806f137a2d9452289fd14e63484220802d272100f65b1801b030601740828b0f007a0b1c21993410c3201cc48f8921026a236442a894b01a6109c0578bfb2a7100f65b1818300ba04141378b0f0b26247c49088d910aa252c01e812719ce05f430c805f00e602bc09a842701a6054a01ec1050856041413785931242252c42a8b6303062c3c04e80af03f21cd4067827d007a006c58781f9020a4cac1f1833b1e8502be03980f8813b041413785931242215448f88d9161e02bc0fc809d00e61dcc8cd80fd044203440e680d701a65a3c117843d0d3212341f184250846184c0a940af820a09bc2c989211296246c4848b0f0c321cd4a9c8c290d0a02bc15b82b5030a02c413e827900be2114884850d088e14a498f84b109660a1c0ce860714a102be30c8c290d021a142c9892112961f4448f88d900e604d421381cd01a65a3c95c911b054d017e308865b0d490176587805d00be02bc060c07316c502be02f805d007a08aa02fc05d020a010400d8b0f015e046402f81af089207e4035807d0ac6033c24782790d0a30a4306823b07b203049618f1d10d210ea02fc105015e09bc00d805f040504665b88025020a02bc08c931d0a9a123c0c1826f03a228140e6916e8233060c0d840af804a123c00d811929f209d402e851f020a09bc2cd891b11d206c407a8af716e202dc5b29273087a409445780af16b106c612f81048233017428f810504de006c58781830362112415b82b503f206149988287074e1dd424780b104f221142cd868513fa2334884891b1852046432d865917e623a43078929079611f20d8c1830066147c13780b7040607f4342930f13fa23dc5f9405d820a02d4128810504de02d40fe805d161e166c48f892111b2215407c80a5039e2f6c0c786190362109a0e7c0b70036096405a810504de07f42cd892110aa158c012817501fa073c068891f11fa2c3c34c927d14d212c41f1932b09fa1304665405d820a01740c1825f880e156c804405d820a09bc2f6801b06ba2c3c2cd892110aa03f406b805d013a3374637844d091e1f3c5bf83e30c32236a02ec10500ba094613785ed0407123c5b241d186f64bcc656405d80360d74020810504de166c490885501fa035c07c8b0f123e23640e8820300ba1864211822f07c60cda02ec3ab04b209bc1ae859b123622a40c18c6b0d320cdc2ad926700ba32ac27592710eea25c2101c0a503610746082854d008209bc00d835d0b36248442a80fd01ae17b40e8825906ba166c490885501fa073c068891f11fa113453483e311b60e1c61487db09fe332c2ad805c83a319fc9f982210d3208ba0d8c01b079a068e03e855b078d064e34183b1106612dc43a4157867608d41ad41378e220f64006843a820b006c5b540e182ae056c25381b0808302dc020801b00fa2c3c5b7861704be03845b580b516ca24945398187014a151408240e1891e0102053c0c314e634848cd860d07c601ac134401d803a029a042c3910225020e1298024808302dc00d92390e060c24a978b0f0082064c1b18cd28083006c5b5801b04be112491c8703061254bc2cd8c29123e) (q (ReplayFast.packedGroup 6 0x17844728c310b0a139c1048a3f0a6a4f72034d52f0eae1d7c00285e108d204ec1a387b705562394045858500ee0e442ed80890a6601a2044d52f02761d7c2f088e5000a1d5c23483470f6e0aac045858500ee0e442ed84e70a6a01a6a9787b70bc204ec3af88e5000a1d5c23483470556022c2c2807712c209840128307131607641b74017aa5e258400285e10c1a0e1c034801706621d7c3ab8091013a11a41a387b705562394618808b001a161403b837b07220e6c2ed81f508ca125404495e703b212444c58cc11ae231c2044cb7f070e045c66089f3046a31ca03bc897060209cc012825300ee4e24044409d81222dfc1e68113013a00341c5828e813b0274048952f002e1d5c3af80050bc2239404585850b020d94095829507450276089952f002e1d7c00285e11202098401288e50b0a46541a44091803e00946188234802f54bc0028107027e574c5dd801716fe206409d839714e21cfa00bc387000a2d8c40a80b5035a041c1bd83b91176248c45b88a5027e0a64a97878d002e02445bc934308b211940bc8b76812304b41a58b7516963a0497d4017827e0a6400b810680d327bc4b08069001a0cc41c3860d016a1dbc9fb8b7909222dca034ca171621005e9d98391012100164b0952f1862009411a806909c2022c01280170eae011c002934d06921d1c23c40698bc2138461887b7004a0c349a88234800b178426b8491000a1374af381d703b227bc04e840d2a4e01a204ec46908b212442f084dd2bce07640ea80a30da6549c03cc017004901be5ab8b5125522bca02ec38d23dd014e0da956a80833e647f48fed1d6a3c2a01cc2811d2500b605a802d007201c403783af163a0034406801f03f6014c020803d13d649e46ac805e80834fdc02f4039881648e4020803900b9017e2488b12807300e42059239008354bc753402d881648e402f802d007254bc0398d7d008101ce0068515257a55041988d3b12da0d144f5838d06fe2c7c1c98b0c80e301cc05a406f84660e0202fc02d0072102ca97803d247201060808ea6805b0104016805d875e0852016c03d163a102ca97923902e200b475e4041801a102c0208b1d2a5e48e40b881b9248a08541d78b9f255201745d3855d03ed01769548b99174e15242b98ef08083009402080e3001a0ae4aa340418816017c02e8041031635f410b83af163a51ec48f8881016a01cc121405d8816017c58e805d050254bcada405f8a062e7a02ec3af163a003440a83bb2a8e22dc11c888100e6091a020c3af163a010440a83bb2a8e35c445b82391a36220403982451f4100f6006813304fd00b645f83508037006c1c083870a2a143c05a8073029a0e0400682152472296c04f88bf022600f419f83491a724bbc2a3811a803702d4006802d00ba0cc469c85450b1a205c02f8f6926920294068883506924484981806f0386135c00d406f8692057c9819121022601f405292390cd60e548bc8ed909aa072a02fc00d066234e42c688bf01960d4452d866680bb003425e92390b1a22fc08980cb007a199c69c805d243900f608984bd001a3a6401e805d867e0b4201ece9b1d320e54a8e8b0a805b00340ff858d247249144f88a5b0b5600b445f811329260e2c19f803d0262487474c80cf0aea199c03994550a82068c59183df096a0fb410e898b0c120cda01ec58d248a296c2d592390716487474d8259038a4a74333402d8b1a491452d85ab2472003403e83311a72151406788bf02260e2c0168e9b0e1e199c0ba83ab01bd00b62c6800d248a296c2d58331117e0d244f896e7019e34e42a38545026201f40168141028e06ac0d0837903de0a9401e8b770a1e2e2a01ec45501bd00b61ca88bf06921cbc067800d066234e42a28a5b247216340c18473005a199c03994550a82068c59183df07da08744c5860900f100b61988d390a8a163403e88171ed24d2406280d304b200b427684750dfa1d6c22781a3004f0fa40138485126500b622c90cf016621148829109088a3b94a1982611d5d006e03e81ca801b041405a81fd007a09bc00d807d161e00b42a2800d0b32246c49088e910aa017405b80a716c901760fe80c123362d92006c02d0aea15140068105016a07f401e826f161e11dc24780c10b32246c490890910aa252c06a80fd01f207345b88b69016e26f44e08b6315ee23e4936805f0c3254e405493f30cb2064c223402d801a041401e802500ba123c1628b0f016a030400d810503fa00f413785991242215407c80a5247200b403e80b716c618640ab8ef11862072a02ec01b04b2006c00680b5007a041403e82c5016e030c5b2400d8082156c006805d0e5a4bbc632834903890176006805d0226156c08280b503fa00f4137802d003601f458791d5091e2d9405b89bd1382030c2a68af704b610f492a818711d623c4474860f004a228442c8945266201bc308919b25ae4ccc13b8b590dce08f432c82e105ca0a7c081887480df2c3c0208105016a02dc00d807d005a475424783d916ca156c02e80c30a9a2bdc0678ddb0a824a04a6184c706ce10843b391f904960492006c0b5007a00b4082804100362c3c388806f23aa2dc42478b650ab61c4494084c700fa123ca6188bf001a04dc306836708a64b0c052931d124a063a006d1f7085e1c44572800d05e65baa037c55b0e5a4ca4a2f8c651862) (ReplayFast.packedGroup 6 0x102c00382c9004a09d404f828906920c541138225006a016ca5f81212d8a329202dc2c9006a01fc81a845f008a031c0cd40459fba3e5c4158fd2806b011402d803480eb099c205800705920cc41bd8261001a0d0445b88811142027c1448075025e0b7c172820f05321b9c3638c1509f6002c08e8047011901d600382c9013e009413a826106920c5439780750eb61c340f440758592462403a409f958e001a046c6e709963bdc10b823f0482027c8068f171fda3e8c3a1829d011a3dec9548152813f1b9c77b809f077a223446088c512760ea43078617125219647bd409f8dce3f9c5208fe901ee3e6203ad4851f3a01d4044c40b01ba3e747fc9433111623544648e8f290e10a47ac8dc908ee0caa03ad0cf1d563a2c73d8e9701e23a92029cf650f363d7a00cc2af04a603bc0ef8e84800f001c005400f9dbe0c02003c24b0226006400782e905ee01d413180072b22561c5308053139e1b1c37b956d000e55ac0128253011202ec0a48d2e81130094003825504a60524023956b05ee0ba41a780891a5d01d6089800f05ee0ba400c80752b2255ac4298a610536273a03ac00f0032044c13980cf05ee0ba401280750e7a0d1c05d8c1521c625d43788d2f01330a3c74d8da91fbd01d60078019022609cc02180cf05ee0ba4016834f013e0c140bd8075004634ba03ac293051e3f7c43f8fa8801f003c0898019000e0094129956b238222fc697400f8226006400782eb013255cc191807504e6009406780a3017632c469780c7088608a447340a384e6033c17580a3238234ba051c0cd017e0f4c1a780c7013e03ba03ac28f1eaa47fc7d4400f803201d40078e9a80eb044c04c807f06460064180802501460c540b08a35182a01d2051d56d2afe014ca8b8852813300642348272801f3aa47538ea31d163aac74a87430f3a1bcc4a9895b220a21841eb8641049e0934880800f1cde003200cc11305ce0bcc17a802504d6098477b8275001a433c05580a300320c8c053809901524e0c32094331b2e185c44591051192241c49c8e8f2cce4aa428e8fe68033044c17382f305ea09ac130802504ea02ac198837b073600341a088b7114a0e7400c40ab9cf63aac7518ea91d4e3a5c7458f3b1d290066198807901560f6400c40ab80f2127c1c38af90156185c5be8347104258f43b08b4b02aa1c7416740ab88ca13da054cf9f1f4a3d3c9d58f92814f08c47f54099a01a026424c8f62814b04441df82dc81473bec78c8f051e2a4eac788409fab06009202cc3f927ee016204ec32f03ae48ea048d1950435022e95880eb101d0226279847880f301c40054065905a13a42ad903e807f11640a083d9065600fc03c80e900c9021e01c800a80fb0d7c1dd4079808e0daa03bc345002d01d617482eb227613a41ab938901fe490c03a84cd03be45d4af84073852e0084155406996c64a6c5bc405f893a096200ac331001a0094189834506721fd4084801516a901365be848f1711012e157865d03be0dc200dc02115c9002e02f8b19016a0e04006804d1622002cab18b1d1c2200f4039400b809a2c44006805f163201f40258b1f25522bb400d954106f643cc168802504a654d40bb87ef0272002c146404d801a017c58c804d06f601a405d8b1f05a24aa48d68aec80d30134006805f163201a458f82d1255222fc5764069809a0dec00681db02260d441c484bd15d9013602f8b19070202d4006807d091e0134589405f893e0e0405a8b11001a01a4aed805e80d3003400f8b1f071a05ba02bcae50225013692d921d26ba22ec2a280a511de4a5496140218062008402b804d07362eec089839504c206840d581b3004a060c002813d18b6102c0a2814725060a3451c9179010e1ccc0a881ea80af01340188625177610bc01280572be233fc0f3898a80af001409e862b0062008402681c504c2127c224800d04d62eec1bd86250c1a123c034836703ba0ddc40183b9116e22ec45c88a51162252c02b84750a8a4a6c3a7800d05320bb408983a3057630ac1c18d711a224bec6534057806207744018bbb06ee00341bd80050c1a10f422d84e3098e015c57e929a80af015c10982c317fa49bc68a40579a3a06440c3805680d304f42e2865508a6116c9f09280809b009402682810c4a18ac09e8069009a009409e893680d307140188bbb000a117c23681bf0caa537a02ccc8717a501360e28031177601d42178005087201a405d813d009a127c247805880eb00940f981e126350166012827500b234bc74c904b2082410c80f85d9184e10fa02cc00d098a444c03a826f255247bc055404d887200c45dd8069004a003405d86250c561cbc1a58059009a095c0f9829929520d9c159819b2502309c2a2929b186901a60348021004a00c40e28bbb2a6a01e40df811f00ee0afc39781470d9501a6012813d00d101de0a4802080d3033c49b4021804200c40028107027e0e442178bab2caa4c0c9c44021806204fc002842f02b9005e5b78b03174e22ac5af4005886a00c4232952f002e2eecae98005020e1784010882103ba116423386008043001400b8077020e0e44a978021177625842e58f4b03ce056c9bb806880ef54bc00b8bbb000a04fc4b08ac90b963d2c39781e702b64ddc9a880698896096200bc017000a27bc034811300ee30c45e1407788ca01a4a97875f000a)))) (q (q (ReplayFast.packedGroup 6 0x92046d5350049022e1648d7e810f3a1401240758562044a036c285004901ae0a1811280c70ba4089405b85e6044a02ac3470225014e12a8024809b052c08940158012001c006802500160134008803d13d6005414082531c0e0dfc795401587ee002c01284a323a23914a12828b002901360038025001600e400484a3019e002c704800d009a27ac4b6834506fe29ec24d8b5e809b128c13a840b1f2a3f2c0268fbd240a20ac22f8fc0809b11a42514047812e011200bc007004a004400480870945002600480070022005c0898041801a0cfc00540278022006e099800c802f001c00d8009000e0984135819f073a0044035837b081607d4006800b07fe0dcc1a288bb10ae466c02640098012001c130826b073a1e349178007004a34ec13a8fc91f963e5478385d11d12599a004c26104d6002400b95730816001c0068025001609d4108833f1f7a3f2c0138f94802f005c130826b0012001c3b384d5001a0094005827504220cfc7ff8e991f923f2c7ca8fc3286610a44458fbf11aa597200bc26104d600242058007002e55cc01fc00d004a04cc13a802b9f963e547838fbd004f50cc44180b8802f10a400b82370012098413582c9000e009469d800b04ea3a647e48fcb1f2a3c1c7df8e930ba20834a19864100660efc02885ef110e0b74496810d0542018c7d3401786f600241358261004a1634205800704ea00341af81331d323f247e58f951f8a3c1c1da85d1041a50cc01988b71116228446a88c91d1e3ef42148fbf077e01442f7965d05ba451c7e182a109aa0b841d686e901d90026089800700360984135811300120be417790cf004a001c05a800b1d26084400b912f0b66089464d401780163a4c13a896d21c63a647e58f951f4e3d4c7df806d041a0292004c26104d60e6c1c88025000e0eb458e8e93042200241768017225e16cc11283db029613e422c9148802f3bdc13a896d21c63f247e58f951f9a3e9c7df86c7143d002609f8299002d001e12580470aea001c1648009008e009c0158323013e4d34020820501161e8452d834900f2033c387872f1d4601542d5402b813e00240138047000e0b2401f8fdb029e00ac0678266807f296c5bf838b0019009e02385750012011c04f934d04d6009c1918261007e11cc378825902e602f426f89df0229009e004805b04d6011c04f8261004e00fc0db81ab0342096417180e910ba01d201fc1b703421384a44803e804f011c1ca826104d6016c004809f14b62dfc0c1800706621ecc2ba90cd00a602343aa875b0dfa072c23a81a32be2292c013408d84d6011c8668007066200240c1809f14b62dfc02d8261072a1ecc02984d50eaa142412c84591df20092029c387100e0b242739179290a3e747fc80dd1db2298c32c80531b2e20f45b18b79026211ba02dc09f269a011e023809f0176001c02d8205001a002c03c85eb0579016e023809f0176002400382c9070e39045bf8e9b051e3f7432d80370056099c131802508be09d40224047800e0b2402d809f011a0c8c270874709ba011c60a833d023a13ea046c09f0a6e027c04880a080b702341bd805b0136002402fc05f0049026e1988217001a002c03c92090681023602d80070592007c1d18261011a00b202dc09f013602843c688190e1257f4004800705920094135834904c2433c02f8061062a08d402d40a18012001c1c38b7f100e0b2413083a306f60cc4006802500160d24237805f116e085c18a8881047e2b0c18f80688137027c048c0070592007c1d18261011b20840128349231229342c38afb0e1a0242015c28f1d3600dc015408ba0123a9420f901080833aa480b841f201900261258008806b0b243d784e901ce0222017c0411fdd002601a80cf001200d42ba83d908ea123c21d808b011a051c0a08007059225bc78d80a10ca605d401783fb07ba179c26c8333242a322c1a687ed0301002601a83d90876022c0468007059206840d581b7001210842478475013602843358025051a29342169506811b051c00382c923f2438c18592f920aa06ac49b408b811a0f6421d80350aea52eca61848f219a001c1648261072a5464012808b069102361ec843b006a001c871860906160c6c164835102c2099c0d384ed14920ccc327820080eb01d4012402b9fb600ac147408985920374a438f9d1ff2016c747878d11820e8c882933680573a6c7bf802b07a9016ea438f9d2a2e3fe201ac00d006a001c04f805b0176002c044956a80b7009413a805b006a102c135826100165644ac388532866222c4648e8f2ada136c005840b2b2209acac3802504ea0984429943311162324747956d093a001c1649189064a09a203aca4d1315016e02d8035000e0b241a882890016003400396eb00ea55aa02dc025001a00d400382c906620dec1308341116e228402d812f05ca0b7c373829906a20a24a448c15061e0a3202dc26104d6009413a8035219e002cac895852b0e214c32094331b2e221427b818d10f63a2c10f8f4c806b00d402d84dd0876134c247967880b700d420580070592003401282750502016c133809f01764f7c48084db00fe40d422f804501130e2c03ac3891609016e012828102c200d400382c904d6027c9ef805b0eaa292426d8a7908761e1c304833280b7009413a80070592521476c9189011100d603a826304d6) (q (ReplayFast.packedGroup 6 0x22dc440824700f213b42ba82070049000e0048897000e0004a9780550006098c22f830704b1000e0048003112e001c000952f01ca003e155800504e601b4041836103464562004c009035200240078263112e001c000952f00aa0aac86f800301ca092c306833108be004491d81d5010d00461eb800d060e009c74d828f00f200a2007c003112e001c000952f01ca00c4155800504e601b4041836122b2155c271853508e900260088897000e00c4001810b000a0004a9780550012003c06182588023225c0038031000a20b2004c897000e0014018952f0eae17fc03386f91755000e44b8007000254bc072800b001a00c4002860d06620dec156805b068222dc440824700f2019404d4001800210e400440018002005400b400180320024018800100060084002813d00220034005803d12da27ac6138345015e474a00cc009006200040018021000a04f400e800d001606fc1338299019e00444b680af00ed00462058fbd240a004200bc009006200040018106802b00040018009006206fc0108005027a102c006801b00e63f2c7dd8fbd01160e2c9028083226a19047ca40119f763f2c7e6879d025100060048031002209ac1308009000a04f462d8001025e0dec0018021055a021413d81f5081600341eb8373117621ac015800b001a27ac795834523da1cec24f8d7c80030004008c00900060084002813d0816006c7e5803104c209ac0b6803e80030024018800d074a09ec04282ad0012000c01080050c1a04f409f8299001601dc05280bf0816036c7a98fcb1f7a3e540008f068007002421c80150012001409e80110006033c4b782670916014c00b875703524eb40a38478802f000c3d480108007002400880170eae00640118003008603549d64029806e0112001c023003200241388015002e078c39e800d00220cc4002813d081609cc26580b9091601b474d8fdd1fbe0a3c7bf83411e123ea47eb80ad06c22f34105804f11761b1c7ea876d118222c47bd83271b9e1e6c001808f0a5d008e00c8009002e189400a8011027a099c0e48043093e004a00cc00904e2005400b81e30e7a003400883310c1a04f420580630032008c13180a9078a0264013c05904c9008e00b800904e200540f1873d027a102c139808305220d9c3608d2f1d363f7cab7828e80330154315875f0c4a09c4002826702c22f9c1b0832108da024a00bcac707ae005c00a8011069e0064031813d081601ac0268379004e098c0118d2f01223a6c14783d3006e011a013c011009a00240358379002e005409e827300a601340bf83d303d9005e004800d0662183410b801d03ea002c03e95ab04810056008805b06f60024002813d04e2316c09783310c1a102c130826b07ae00342658015030606840db839503564eb4371800b26960c143128449005e0ecc1ea88b71182231444088a110f224ec12082e50446085c05980d304323fdc7f98d4d1f350056004800d0022016c1bd812f04e20cc409e8341116e228416f8299002a1d5c312862b002e1fbc0b082f1275a134c01d84630cdd005e31586250eae0b2c1b083c10cdd005618e801180120054138801112022b1c3af80348023005400b800904e2004405e8005019200541a7829700ea038418c80d70012001409e84ed181a06942838053018d005600480050022032413582ad030609c409e8261275a1b8c312862b004e3e74a4380dd1cc63fe2008c00904e20054014875f0022240401ac0090c5600141ab913b01a202dc1e080cc805300241388005002a01fc3158625002204f4205826104d6022402493ad004f0c54274913b01a2027ca544015958e00460068011002a005e00482710216015431586250eae001409e84e9001e029ca5483c10c96036200ac00904e20014072837b09da13a424f84b10a8a0cc490b855b038d004600a834f001209c408580750142002c0fa8005027a316c00683a50662183420584ed0a8a005c16d88b711762204123801102b234ba008c86b1eaa0a3c00880b50ff6058c087819901ea074a00bc005052e40ec2179302802b0024138834f0016001414b800d0662183409e837b04c209ac13d8341116e220412082170052012400684ed09d21514258816b040e362c1bc84c91a72071a008cf5523ba0a3a004c009027a001c0088041027a001c02b80148013005409e80090176001c0058e93007238241338017019e02ac02b4017827a0024003800b1c12003400a80bb038a005c1c5838904ee02345824017827a002400381070382005600a803d002a033c09e8016802b04f400a8007004e04f400a8009000e002c00683d70036382401c837d1f963f241c4838b1f2a1744320824d220a24e432f86171605005600a811280270b240094025806a009200cc0250032044a007c00f0225037e4518024807300e401240d985820092025c04b022500ee01d802481af044c09c802481ab0b2407940d385924642068c2c92a190336164822c819700940848112818f067c08940298052044a062c2c91299030e5288024818327a408940bf9312044a05ec76b022502e601282c90f9102de1f680248167127401240b18fd6044a057d6ed02250186030802481570b2437f40a99f420092053ceff022502968e3811281470b241a140a1a39a044a04fc25d0049026e8d78112812f0da40894091a562) (ReplayFast.packedGroup 4 0x3a6c00780c1269a0174889400f80160034001807100f60ce4002800124723a6c05880e51a5e01bc041804a800b0f5c00680e50016000c000837b04d609841368085055a07d4002838716fe498c45b88b9114a252c0e280cb00122de4410812d069607c403091bf02aa1c747df807b1f963c1c7ca83bf00a200cc5a5820d05ba0b3c18882c30546124465a400982ca0032002c2ad04da09841bd800d01ca002c0009239000601c403d83391d4600240968061289e00147624009819607140fa806f0b0e037c4018217044e09641dc8c9d116e025c44087670c1a090a003cfcb1f9a1e6c7e34003912e001c000952f0eae000c9d68011002a0024067804301aa5a5c0094009802a225c00380012a5e002405d800e802b00440018897000e00c40028015018a11b40dd40158022225c00380012a5e002405d8003275a1d5c155826704e6122c0368083065e0d840eb8ced22b1004644b8007000254bc00480bb0006092c0068031000a025403c8b7f09da0e2c2a2882d00d1002644b80070002000c9d6800b2a5e0034306833106f600240088329076622dc4408241042e017a008c75f28a204bc1bd87570c1a0cc41a088b71102228412082df042e0a6404e400984d609841bd8003112e001c005824b001a00c4002860d0662012441683290766))) (q (ReplayFast.packedGroup 2 0x365c23289a109c2001a007c25908ee11640404005801600040018005005a374c004c3872a5e002c6f88fc8800b03940018001001a00140078b7f001200447dd838d269a2be2008c0090002003c06091be80130004007800500062de400080e516fe02c4004400f800a0034072800b000248e4001807100f6) (q (ReplayFast.packedGroup 1 0x1c400380bb1f760e2c5bf40078002002c0018005008201ec03881231f960f5c13582611e0e3e5401994330c82222c46488331d1e3ef4007801f16fe) (ReplayFast.packedGroup 0 0x18001000a001c01680a30011001e002800b00060004006804100f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36091 : (runProg 6 (evenMask 217) (s36091,get4 s36091 0) p36091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h76 h82 h84 h86 h88 h96 h102 h104 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36091 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3263 127),(R (R Z7270 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4182,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1812,Z5178,Z1812,Z1812⟩,⟨(R u113 Z2632 113),Z6343,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3510,(R Z7723 u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),Z4720,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2002 u40 40),Z5528,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2808 63),Z6722,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3726,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1339 u82 82),(R (R Z4918 u12 12) u76 76),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2229,Z5779,Z2229,Z2229⟩,⟨(R u106 Z2997 106),Z6899,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z669,Z3923,Z669,Z669⟩,⟨Z1504,(R (R Z5030 u12 12) u76 76),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6120,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3162 127),(R (R Z7178 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u127 Z3296 127),(R Z7338 u108 108),(R u65 Z25 65)⟩,⟨Z941,Z4374,Z941,Z941⟩,⟨(R Z1839 u40 40),(R (R Z5224 u84 84) u96 96),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2678,Z6527,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3566,Z7766,(R u65 Z239 65)⟩,⟨Z1245,(R (R Z4749 u12 12) u76 76),Z1245,Z1245⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5609,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2870,(R (R Z6758 u18 18) u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z441 65),Z3761,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R (R (R Z4955 u12 12) u76 76) u96 96),Z1381,Z1381⟩,⟨Z2300,Z5854,Z2300,Z2300⟩,⟨(R u63 Z3025 63),Z6935,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z703,Z4034,Z703,Z703⟩,⟨(R u86 Z1546 86),(R (R Z5053 u12 12) u76 76),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2509 49),Z6164,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3197,(R (R Z7199 u18 18) u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,Z7633,(R u65 Z63 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z4502,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1886,(R (R Z5266 u84 84) u96 96),Z1886,Z1886⟩,⟨(R u49 Z2707 49),(R Z6584 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3632,(R Z7846 u108 108),(R u86 Z285 86)⟩,⟨Z1283,Z4822,Z1283,Z1283⟩,⟨(R u106 Z2110 106),Z5698,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2912,Z6829,Z2912,Z2912⟩⟩,⟨⟨(R u106 Z492 106),Z3817,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1407,(R (R Z4976 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2345,(R (R Z5962 u18 18) u82 82),Z2345,Z2345⟩,⟨Z3083,Z7007,Z3083,Z3083⟩⟩,⟨⟨Z721,(R (R (R Z4079 u12 12) u76 76) u96 96),Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5101,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3221,(R (R Z7230 u18 18) u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3418,(R Z7679 u108 108),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4632,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u102 Z1958 102),(R Z5306 u84 84),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6667,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3665,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1310 u18 18),Z4890,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 Z2182 106),(R Z5742 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2956 113),Z6855,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,⟨Z1478,(R (R Z5001 u12 12) u76 76),Z1478,Z1478⟩,⟨(R u102 Z2382 102),Z6031,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3118 u108 108),(R (R Z7050 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4118 u12 12) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5143 u96 96),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2570 113),(R (R Z6222 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3247 63),(R (R Z7248 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3267 63),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u1 Z7 1)⟩,⟨Z811,(R (R Z4209 u84 84) u96 96),Z811,Z811⟩,⟨Z1817,Z5187,Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6416,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3522,Z7727,(R u1 Z195 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z4734 u12 12) u76 76) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2010 104),(R Z5537 u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2824 63),Z6729,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3733,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1355,(R (R (R Z4923 u12 12) u76 76) u84 84),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z5784,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u106 Z3003 106),(R (R Z6906 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z682,(R (R Z3976 u12 12) u76 76),Z682,Z682⟩,⟨Z1512,(R (R Z5034 u12 12) u76 76),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6135,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3166 127),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3320,(R Z7389 u108 108),(R u65 Z29 65)⟩,⟨Z962,Z4418,Z962,Z962⟩,⟨(R u104 Z1845 104),(R Z5237 u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2685,Z6548,Z2685,Z2685⟩⟩,⟨⟨Z258,Z3589,(R Z7788 u108 108),Z258⟩,⟨Z1259,Z4756,Z1259,Z1259⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5647,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6762 u18 18) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3765,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,(R (R Z4962 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2316,Z5859,Z2316,Z2316⟩,⟨(R u127 Z3045 127),Z6974,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z708,(R (R Z4052 u12 12) u76 76),Z708,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5059 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z6174 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3203,(R (R Z7216 u18 18) u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3375,Z7639,(R Z87 u82 82)⟩,⟨Z1023,(R Z4514 u96 96),Z1023,Z1023⟩,⟨(R Z1896 u38 38),(R Z5272 u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2733 113),Z6595,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3639,Z7850,(R u86 Z290 86)⟩,⟨Z1288,Z4848,Z1288,Z1288⟩,⟨(R u106 Z2116 106),(R Z5709 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2926 49),Z6836,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u106 Z504 106),Z3828,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z4980 u12 12) u76 76) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2352,Z5991,Z2352,Z2352⟩,⟨Z3088,Z7032,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4084 u12 12) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5109,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),(R (R Z6202 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3226,(R (R Z7235 u18 18) u82 82),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z139,Z3455,Z7685,Z139⟩,⟨(R u86 Z1111 86),Z4648,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5444,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2781,(R Z6676 u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z341 79),Z3680,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1317,Z4899,Z1317,Z1317⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5747 u96 96),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z2972,(R Z6874 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z622 15),Z3873,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,(R (R (R Z5007 u12 12) u76 76) u96 96),Z1490,Z1490⟩,⟨(R u106 Z2386 106),Z6063,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3122 u108 108),Z7107,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z752 79),Z4138,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,(R Z5147 u96 96),Z1783,Z1783⟩,⟨Z2594,(R (R Z6227 u18 18) u82 82),Z2594,Z2594⟩,⟨(R u127 Z3251 127),(R (R Z7253 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z3271 63),(R (R Z7287 u18 18) u82 82),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4222 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1822,Z5191,Z1822,Z1822⟩,⟨Z2660,Z6436,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z213 1),Z3540,Z7739,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4739 u12 12) u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5546,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2846 127),Z6746,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3741,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,(R (R (R Z4927 u12 12) u76 76) u84 84),Z1364,Z1364⟩,⟨Z2248,Z5824,Z2248,Z2248⟩,⟨(R u106 Z3007 106),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z691,Z3998,Z691,Z691⟩,⟨(R u86 Z1531 86),(R (R Z5045 u12 12) u76 76),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2467,Z6147,Z2467,Z2467⟩,⟨Z3183,(R (R Z7187 u18 18) u82 82),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3325,(R Z7429 u108 108),Z35⟩,⟨(R Z966 u84 84),Z4450,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1851 104),(R Z5250 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2695 u84 84),Z6555,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3613,Z7793,(R (R Z271 u22 22) u38 38)⟩,⟨Z1264,Z4766,Z1264,Z1264⟩,⟨Z2083,(R Z5660 u96 96),Z2083,Z2083⟩,⟨(R u88 Z2892 88),Z6789,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z465,Z3773,Z465,Z465⟩,⟨Z1394,(R (R Z4966 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2327,Z5869,Z2327,Z2327⟩,⟨(R u127 Z3056 127),Z6984,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z713,(R (R Z4066 u12 12) u76 76),Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5065 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3213,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3392,(R Z7647 u108 108),(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),(R Z4542 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u102 Z1901 102),(R Z5276 u84 84),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2744 113),Z6615,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3645,Z300,Z300⟩,⟨Z1294,(R Z4854 u96 96),Z1294,Z1294⟩,⟨(R u106 Z2168 106),(R Z5714 u96 96),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u49 Z2932 49),Z6844,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z525 15),Z3832,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z4987 u12 12) u76 76),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5999,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3096,(R (R Z7040 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4100 u12 12) u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5128,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2542 49),(R (R Z6211 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3232 63),(R (R Z7239 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z157,Z3462,Z7693,Z157⟩,⟨(R u86 Z1122 86),Z4696,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u102 Z1967 102),Z5465,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6688 u108 108),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨Z349,Z3688,Z349,Z349⟩,⟨Z1324,(R (R Z4907 u12 12) u76 76),Z1324,Z1324⟩,⟨Z2191,(R Z5752 u96 96),Z2191,Z2191⟩,⟨(R Z2986 u42 42),Z6878,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z646 79),Z3879,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,(R (R (R Z5011 u12 12) u76 76) u96 96),Z1494,Z1494⟩,⟨Z2390,(R Z6084 u108 108),Z2390,Z2390⟩,⟨(R u63 Z3126 63),Z7143,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4158,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1789,Z5153,Z1789,Z1789⟩,⟨(R u49 Z2598 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3291 127),(R (R Z7291 u18 18) u82 82),(R u65 Z21 65)⟩,⟨Z922,(R Z4250 u84 84),Z922,Z922⟩,⟨Z1832,(R Z5212 u84 84),Z1832,Z1832⟩,⟨Z2666,(R Z6475 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z232 65),Z3559,(R Z7759 u108 108),(R u65 Z232 65)⟩,⟨Z1235,(R (R Z4745 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u104 Z2063 104),Z5577,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2852 127),(R (R Z6752 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3756,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R (R (R Z4933 u12 12) u76 76) u84 84),Z1371,Z1371⟩,⟨(R (R Z2264 u12 12) u42 42),Z5832,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u106 Z3011 106),(R (R Z6916 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z695,(R Z4007 u96 96),Z695,Z695⟩,⟨Z1536,(R (R Z5049 u12 12) u76 76),Z1536,Z1536⟩,⟨(R Z2478 u40 40),Z6155,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3191,(R (R Z7192 u18 18) u82 82),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,Z7449,(R u1 Z40 1)⟩,⟨Z979,(R Z4470 u96 96),Z979,Z979⟩,⟨(R u104 Z1863 104),(R (R Z5258 u84 84) u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2699 u84 84),Z6568,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u102 Z277 102),Z3617,Z7812,(R u102 Z277 102)⟩,⟨Z1273,(R Z4780 u84 84),Z1273,Z1273⟩,⟨(R Z2104 u42 42),Z5669,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u104 Z2902 104),Z6820,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3810,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1399,(R (R Z4971 u12 12) u76 76),Z1399,Z1399⟩,⟨Z2341,Z5930,Z2341,Z2341⟩,⟨(R u127 Z3063 127),(R Z6996 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z717,(R (R Z4074 u12 12) u76 76),Z717,Z717⟩,⟨(R Z1630 u24 24),(R Z5070 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2528 113),(R (R Z6191 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3217,(R (R Z7226 u18 18) u82 82),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3399,Z7657,(R u65 Z116 65)⟩,⟨(R u86 Z1057 86),Z4578,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5299 u84 84),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2755,(R Z6656 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z309 15),Z3654,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1301,(R Z4858 u96 96),Z1301,Z1301⟩,⟨(R u106 Z2172 106),(R Z5727 u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2947 113),(R Z6851 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3847,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,(R (R (R Z4991 u12 12) u76 76) u96 96),Z1464,Z1464⟩,⟨Z2378,(R Z6012 u108 108),Z2378,Z2378⟩,⟨Z3108,(R (R Z7044 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4110 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5137,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u49 Z2547 49),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3240 63),(R (R Z7244 u18 18) u82 82),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3498,(R Z7707 u108 108),(R Z165 u12 12)⟩,⟨Z1142,Z4710,Z1142,Z1142⟩,⟨Z1989,Z5503,Z1989,Z1989⟩,⟨(R u86 Z2797 86),Z6713,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3703,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1333,(R (R Z4911 u12 12) u76 76),Z1333,Z1333⟩,⟨Z2203,Z5774,Z2203,Z2203⟩,⟨(R Z2991 u42 42),Z6882,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z657 79),Z3884,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,(R (R Z5017 u12 12) u76 76),Z1499,Z1499⟩,⟨(R u102 Z2394 102),(R (R Z6103 u18 18) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3151 127),(R (R Z7173 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4172,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1800,Z5166,Z1800,Z1800⟩,⟨(R u113 Z2621 113),(R Z6275 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3259 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3264,(R (R Z7271 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),Z4186,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1813,Z5179,Z1813,Z1813⟩,⟨(R u113 Z2633 113),Z6348,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3517,(R Z7724 u108 108),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),Z4722,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2004 104),Z5531,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2811 63),(R Z6726 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3727,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1340 u82 82),(R (R Z4919 u12 12) u76 76),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2230,Z5781,Z2230,Z2230⟩,⟨Z2998,(R (R Z6901 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨Z671,Z3927,Z671,Z671⟩,⟨Z1506,(R (R Z5031 u12 12) u76 76),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6128,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3163 127),(R (R Z7179 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3316 u96 96),Z7345,(R u65 Z26 65)⟩,⟨Z943,(R Z4378 u96 96),Z943,Z943⟩,⟨(R Z1840 u40 40),(R Z5229 u84 84),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2679,Z6536,Z2679,Z2679⟩⟩,⟨⟨Z244,Z3574,Z7767,Z244⟩,⟨Z1247,(R (R Z4750 u12 12) u76 76),Z1247,Z1247⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5613,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z2881 u24 24),(R (R (R Z6759 u18 18) u82 82) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3762,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R (R Z4956 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2301,Z5855,Z2301,Z2301⟩,⟨(R u63 Z3030 63),Z6960,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z704,Z4042,Z704,Z704⟩,⟨(R Z1549 u96 96),(R (R Z5054 u12 12) u76 76),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2510 49),Z6168,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3199,(R (R Z7200 u18 18) u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,Z7634,(R u65 Z66 65)⟩,⟨(R (R Z993 u18 18) u24 24),Z4506,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R Z1892 u38 38),(R (R Z5267 u84 84) u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),Z6587,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3633,(R Z7847 u108 108),(R u86 Z287 86)⟩,⟨Z1285,Z4825,Z1285,Z1285⟩,⟨(R u106 Z2112 106),Z5704,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2914 49),Z6830,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u106 Z495 106),Z3823,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1409,(R (R Z4977 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2347,(R (R Z5963 u18 18) u82 82),Z2347,Z2347⟩,⟨Z3085,(R Z7027 u108 108),Z3085,Z3085⟩⟩,⟨⟨Z722,(R (R (R Z4080 u12 12) u76 76) u96 96),Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5103,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3222,(R (R Z7232 u18 18) u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3420,(R Z7680 u108 108),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4634,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u102 Z1960 102),(R Z5307 u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6670,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3666,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1311,Z4894,Z1311,Z1311⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5743 u96 96),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u113 Z2958 113),Z6859,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3864,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1479,(R (R (R Z5002 u12 12) u76 76) u96 96),Z1479,Z1479⟩,⟨(R u102 Z2383 102),(R (R Z6034 u18 18) u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3119,(R (R Z7051 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4120 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R Z5144 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2572 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3248 127),(R (R Z7249 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3268 63),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4210 u84 84) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1818,Z5188,Z1818,Z1818⟩,⟨Z2645,Z6428,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z199 1),Z3524,Z7728,(R u1 Z199 1)⟩,⟨(R u88 Z1165 88),(R (R Z4736 u12 12) u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2013 104),(R Z5538 u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2826 63),(R (R Z6731 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3735,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1356,(R (R (R Z4924 u12 12) u76 76) u84 84),Z1356,Z1356⟩,⟨(R Z2240 u108 108),Z5785,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3004,(R (R Z6907 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨Z688,Z3978,Z688,Z688⟩,⟨Z1513,(R (R Z5042 u12 12) u76 76),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6136,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3175,(R (R Z7184 u18 18) u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,Z7421,(R u65 Z31 65)⟩,⟨Z963,Z4422,Z963,Z963⟩,⟨Z1847,(R Z5243 u84 84),Z1847,Z1847⟩,⟨Z2687,(R Z6549 u108 108),Z2687,Z2687⟩⟩,⟨⟨(R Z268 u22 22),Z3591,(R Z7789 u108 108),(R Z268 u22 22)⟩,⟨Z1260,(R Z4757 u96 96),Z1260,Z1260⟩,⟨(R u104 Z2073 104),(R Z5653 u96 96),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6763 u18 18) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3767,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R (R Z4963 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2317,Z5862,Z2317,Z2317⟩,⟨(R u127 Z3049 127),(R Z6977 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z709,(R (R (R Z4054 u12 12) u76 76) u84 84),Z709,Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5061 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z6175 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3208,(R (R Z7217 u18 18) u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z88,Z3376,Z7641,Z88⟩,⟨(R Z1044 u22 22),(R Z4522 u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1897,(R Z5273 u84 84),Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6607,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3641,Z7852,(R u102 Z291 102)⟩,⟨Z1289,(R Z4849 u96 96),Z1289,Z1289⟩,⟨Z2121,(R Z5711 u96 96),Z2121,Z2121⟩,⟨(R u49 Z2927 49),Z6838,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u106 Z505 106),Z3829,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z4981 u12 12) u76 76),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2358,Z5992,Z2358,Z2358⟩,⟨Z3091,Z7034,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4090 u12 12) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5111,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3227,(R (R Z7236 u18 18) u82 82),Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z141,Z3456,Z7687,Z141⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4678,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5454 u96 96),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2782 102),(R Z6679 u108 108),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3683,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1318,Z4900,Z1318,Z1318⟩,⟨(R u106 Z2187 106),(R Z5749 u96 96),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2976,(R Z6875 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z631 15),Z3874,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1491,(R (R (R Z5008 u12 12) u76 76) u96 96),Z1491,Z1491⟩,⟨(R u106 Z2387 106),Z6071,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3123 u108 108),Z7114,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z753 79),Z4142,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1786,Z5149,Z1786,Z1786⟩,⟨(R u49 Z2595 49),(R (R Z6228 u18 18) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3252 127),(R (R Z7254 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3272 63),(R (R Z7288 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4234 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1826,Z5192,Z1826,Z1826⟩,⟨Z2663,Z6448,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z221 65),Z3542,(R Z7743 u108 108),(R u65 Z221 65)⟩,⟨(R u88 Z1218 88),(R (R (R Z4740 u12 12) u76 76) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5547,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2847 127),(R (R Z6748 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3742,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,(R (R (R Z4929 u12 12) u76 76) u84 84),Z1366,Z1366⟩,⟨Z2250,Z5825,Z2250,Z2250⟩,⟨(R u106 Z3008 106),(R (R Z6913 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z692,Z4002,Z692,Z692⟩,⟨Z1533,(R (R Z5046 u12 12) u76 76),Z1533,Z1533⟩,⟨(R Z2475 u40 40),Z6148,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3185,(R (R Z7189 u18 18) u82 82),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,Z7436,(R u1 Z36 1)⟩,⟨(R Z967 u84 84),Z4454,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1854,(R Z5252 u84 84),Z1854,Z1854⟩,⟨(R Z2696 u84 84),Z6556,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3614,Z7794,(R (R Z272 u22 22) u38 38)⟩,⟨Z1265,Z4767,Z1265,Z1265⟩,⟨Z2095,(R Z5661 u96 96),Z2095,Z2095⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6814,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z476,Z3774,Z476,Z476⟩,⟨Z1395,(R (R Z4967 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2329,Z5870,Z2329,Z2329⟩,⟨(R u127 Z3057 127),Z6986,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z714,(R (R Z4068 u12 12) u76 76),Z714,Z714⟩,⟨(R Z1627 u24 24),(R Z5067 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2525 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3214,(R (R Z7223 u18 18) u82 82),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3393,Z7649,(R u1 Z101 1)⟩,⟨(R u86 Z1051 86),(R Z4546 u96 96),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u102 Z1905 102),(R Z5288 u84 84),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2745 113),Z6616,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3647,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1295,(R Z4855 u96 96),Z1295,Z1295⟩,⟨(R u106 Z2169 106),(R Z5715 u96 96),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2940 113),Z6845,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3842,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1447,(R (R Z4988 u12 12) u76 76),Z1447,Z1447⟩,⟨(R (R Z2373 u38 38) u42 42),Z6000,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3099,(R (R Z7041 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4104 u12 12) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1735 u38 38),Z5130,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2543 49),(R (R Z6212 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3234 63),(R (R Z7240 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z160,Z3464,Z7694,Z160⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4701,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u102 Z1970 102),Z5469,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u86 Z2794 86),Z6695,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z353,Z3697,Z353,Z353⟩,⟨Z1326,(R (R Z4908 u12 12) u76 76),Z1326,Z1326⟩,⟨Z2193,Z5762,Z2193,Z2193⟩,⟨(R Z2988 u42 42),Z6879,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z647 79),Z3880,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1495,(R (R Z5013 u12 12) u76 76),Z1495,Z1495⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6087,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3127 63),Z7150,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z758,Z4160,Z758,Z758⟩,⟨Z1791,Z5154,Z1791,Z1791⟩,⟨(R u49 Z2606 49),Z6255,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3256 127),(R (R Z7261 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3292 127),(R (R Z7292 u18 18) u82 82),(R u65 Z22 65)⟩,⟨Z923,Z4332,Z923,Z923⟩,⟨Z1833,(R Z5218 u84 84),Z1833,Z1833⟩,⟨Z2667,Z6482,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z233 65),Z3560,(R Z7760 u108 108),(R u65 Z233 65)⟩,⟨Z1236,(R (R Z4746 u12 12) u76 76),Z1236,Z1236⟩,⟨(R u104 Z2064 104),Z5583,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2855,(R (R Z6753 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),Z3758,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R (R (R Z4934 u12 12) u76 76) u84 84),Z1375,Z1375⟩,⟨(R (R Z2266 u12 12) u42 42),Z5833,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3013,Z6921,Z3013,Z3013⟩⟩,⟨⟨Z696,Z4018,Z696,Z696⟩,⟨(R u86 Z1543 86),(R (R Z5050 u12 12) u76 76),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R Z2479 u40 40),Z6156,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3194,(R (R Z7193 u18 18) u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3352,Z7488,(R u1 Z42 1)⟩,⟨Z980,Z4482,Z980,Z980⟩,⟨(R Z1868 u108 108),(R (R Z5260 u84 84) u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2700,Z6572,Z2700,Z2700⟩⟩,⟨⟨(R u86 Z281 86),Z3618,Z7838,(R u86 Z281 86)⟩,⟨Z1274,(R Z4783 u84 84),Z1274,Z1274⟩,⟨(R Z2105 u42 42),Z5671,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u88 Z2903 88),(R Z6824 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z484 u42 42),Z3813,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1401,(R (R Z4973 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2342,(R Z5934 u108 108),Z2342,Z2342⟩,⟨Z3068,Z6997,Z3068,Z3068⟩⟩,⟨⟨Z718,(R (R Z4076 u12 12) u76 76),Z718,Z718⟩,⟨(R Z1631 u24 24),(R Z5071 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2529 113),(R (R Z6192 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3218,(R (R Z7227 u18 18) u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3412,(R Z7662 u108 108),(R u65 Z117 65)⟩,⟨(R u86 Z1058 86),Z4582,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5301 u84 84),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2764,Z6659,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z315 15),Z3656,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1304,Z4863,Z1304,Z1304⟩,⟨(R u106 Z2179 106),(R Z5729 u96 96),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2952 113),Z6852,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3848,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1465,(R (R Z4992 u12 12) u76 76),Z1465,Z1465⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6013,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3110,(R (R Z7045 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4112 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z1752 106),(R Z5138 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2549 49),(R (R Z6218 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3241 63),(R (R Z7245 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3500,Z7710,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1151 u24 24),Z4713,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1990,Z5505,Z1990,Z1990⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R Z6714 u18 18) u82 82),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3704,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1335 u82 82),(R (R Z4915 u12 12) u76 76),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2204,Z5775,Z2204,Z2204⟩,⟨Z2992,(R (R Z6884 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z658 79),Z3885,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,(R (R Z5018 u12 12) u76 76),Z1500,Z1500⟩,⟨Z2401,(R (R Z6104 u18 18) u82 82),Z2401,Z2401⟩,⟨(R u127 Z3152 127),(R (R Z7175 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4174,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1801,Z5167,Z1801,Z1801⟩,⟨(R u113 Z2622 113),(R Z6276 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3265 63),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4188,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1814,Z5182,Z1814,Z1814⟩,⟨(R u113 Z2634 113),Z6411,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3519,(R Z7725 u108 108),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),Z4726,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2006 104),(R Z5532 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2814 63),Z6727,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u104 Z392 104),Z3729,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1341,(R (R Z4920 u12 12) u76 76),Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z5782,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z3001 106),(R (R Z6904 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z676,(R Z3931 u96 96),Z676,Z676⟩,⟨Z1507,(R (R Z5032 u12 12) u76 76),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6131,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3164 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3317,Z7356,(R u65 Z27 65)⟩,⟨Z960,Z4402,Z960,Z960⟩,⟨(R Z1843 u40 40),(R Z5231 u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2681,Z6539,Z2681,Z2681⟩⟩,⟨⟨Z247,Z3575,(R Z7771 u108 108),Z247⟩,⟨Z1248,(R Z4751 u84 84),Z1248,Z1248⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5615,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6760 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3763,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,(R (R Z4958 u12 12) u76 76),Z1387,Z1387⟩,⟨Z2303,Z5856,Z2303,Z2303⟩,⟨(R u63 Z3036 63),Z6971,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z706,Z4046,Z706,Z706⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5055 u12 12) u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),(R (R Z6170 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3200,(R (R Z7201 u18 18) u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3372,Z7637,(R u65 Z68 65)⟩,⟨(R Z995 u24 24),Z4510,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1893 u38 38),(R Z5269 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2727 113),Z6588,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3635,(R Z7848 u108 108),(R u102 Z288 102)⟩,⟨Z1286,(R Z4838 u96 96),Z1286,Z1286⟩,⟨(R u106 Z2113 106),Z5706,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2920 49),(R Z6834 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z502,Z3826,Z502,Z502⟩,⟨Z1412,(R (R Z4978 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2348,(R (R Z5964 u18 18) u82 82),Z2348,Z2348⟩,⟨Z3086,(R Z7028 u108 108),Z3086,Z3086⟩⟩,⟨⟨Z723,(R (R Z4081 u12 12) u76 76),Z723,Z723⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5104 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3224,(R (R (R Z7233 u18 18) u82 82) u108 108),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3451,Z7683,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4642,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5308 u84 84),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6672,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3668,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1314 u18 18),Z4896,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5744 u96 96),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z2961,Z6861,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z620 15),Z3866,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1480,(R (R (R Z5004 u12 12) u76 76) u96 96),Z1480,Z1480⟩,⟨Z2384,(R (R Z6035 u18 18) u82 82),Z2384,Z2384⟩,⟨(R Z3120 u108 108),(R (R Z7052 u18 18) u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4122 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1770,(R Z5145 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2575 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3249 127),(R (R Z7251 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3269 63),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4211 u84 84) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1820,Z5189,Z1820,Z1820⟩,⟨Z2647,(R Z6431 u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z200 1),Z3525,(R Z7736 u108 108),(R u1 Z200 1)⟩,⟨Z1181,(R (R Z4737 u12 12) u76 76),Z1181,Z1181⟩,⟨Z2029,(R Z5539 u96 96),Z2029,Z2029⟩,⟨(R u127 Z2834 127),Z6737,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z3738,Z406,Z406⟩,⟨Z1361,(R (R (R Z4925 u12 12) u76 76) u84 84),Z1361,Z1361⟩,⟨Z2241,Z5788,Z2241,Z2241⟩,⟨(R u106 Z3005 106),(R (R Z6909 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z689,(R Z3982 u84 84),Z689,Z689⟩,⟨Z1516,(R (R Z5043 u12 12) u76 76),Z1516,Z1516⟩,⟨Z2454,Z6139,Z2454,Z2454⟩,⟨Z3177,(R (R Z7185 u18 18) u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,Z7425,(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z4426 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,(R (R Z5247 u84 84) u96 96),Z1848,Z1848⟩,⟨Z2690,(R Z6551 u108 108),Z2690,Z2690⟩⟩,⟨⟨(R Z269 u38 38),Z3595,Z7791,(R Z269 u38 38)⟩,⟨Z1261,Z4763,Z1261,Z1261⟩,⟨(R u104 Z2074 104),(R Z5655 u96 96),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2886,(R Z6774 u108 108),Z2886,Z2886⟩⟩,⟨⟨Z455,Z3769,Z455,Z455⟩,⟨Z1392,(R (R Z4964 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2318,Z5863,Z2318,Z2318⟩,⟨(R u127 Z3050 127),Z6978,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z710,(R (R (R Z4056 u12 12) u76 76) u84 84),Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5062 u84 84) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R (R Z6176 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3209,(R (R Z7218 u18 18) u82 82),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3378,Z7642,(R u1 Z90 1)⟩,⟨(R Z1045 u22 22),(R Z4534 u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u102 Z1899 102),(R Z5274 u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2739 113),(R Z6611 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3642,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1291,(R Z4851 u96 96),Z1291,Z1291⟩,⟨Z2135,(R Z5712 u96 96),Z2135,Z2135⟩,⟨(R u49 Z2929 49),Z6839,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3830,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z4983 u12 12) u76 76),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2364,Z5994,Z2364,Z2364⟩,⟨Z3093,(R (R Z7037 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4092 u12 12) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,Z5114,Z1712,Z1712⟩,⟨(R u113 Z2538 113),(R (R Z6204 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3228,(R (R Z7237 u18 18) u82 82),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z147,Z3458,Z7688,Z147⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4690,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5461 u96 96),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2787 102),(R Z6683 u108 108),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3684,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1320,(R (R (R Z4904 u12 12) u76 76) u84 84),Z1320,Z1320⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5750 u96 96),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z2978,(R Z6876 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z634 15),Z3875,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1492,(R (R (R Z5009 u12 12) u76 76) u96 96),Z1492,Z1492⟩,⟨(R u102 Z2388 102),Z6079,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3124,Z7126,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z754 79),(R Z4146 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1787,Z5151,Z1787,Z1787⟩,⟨(R u49 Z2596 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3253 127),(R (R Z7255 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3273 63),(R (R Z7289 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4238 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1827,(R Z5210 u84 84),Z1827,Z1827⟩,⟨Z2664,Z6472,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z226 65),Z3553,Z7744,(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4741 u12 12) u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5550,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2849 127),(R (R Z6749 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3745,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1369,(R (R (R Z4931 u12 12) u76 76) u84 84),Z1369,Z1369⟩,⟨Z2259,Z5828,Z2259,Z2259⟩,⟨Z3009,(R (R Z6914 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z693,(R Z4005 u96 96),Z693,Z693⟩,⟨(R u86 Z1534 86),(R (R Z5047 u12 12) u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2476 u40 40),(R Z6151 u108 108),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3186,(R (R Z7190 u18 18) u82 82),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,Z7440,(R u1 Z37 1)⟩,⟨Z969,Z4458,Z969,Z969⟩,⟨(R u104 Z1856 104),(R Z5254 u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2697 u84 84),Z6559,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3615,Z7795,(R (R Z273 u22 22) u38 38)⟩,⟨Z1267,(R (R Z4773 u84 84) u96 96),Z1267,Z1267⟩,⟨Z2099,Z5664,Z2099,Z2099⟩,⟨(R u88 Z2898 88),Z6818,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3794,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1396,(R (R (R Z4968 u12 12) u76 76) u96 96),Z1396,Z1396⟩,⟨Z2338,Z5872,Z2338,Z2338⟩,⟨(R u127 Z3061 127),Z6989,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z715,(R (R Z4070 u12 12) u76 76),Z715,Z715⟩,⟨(R Z1628 u24 24),(R Z5068 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2526 113),(R (R Z6188 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3215,(R (R Z7224 u18 18) u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,(R Z7655 u108 108),(R u1 Z104 1)⟩,⟨(R u86 Z1052 86),(R Z4550 u96 96),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z1906 102),(R Z5291 u84 84),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2750,Z6623,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z305 15),Z3649,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1298,(R Z4856 u96 96),Z1298,Z1298⟩,⟨(R u106 Z2170 106),(R Z5716 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2943 113),Z6846,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3843,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,(R (R Z4989 u12 12) u76 76),Z1452,Z1452⟩,⟨(R (R Z2374 u38 38) u42 42),Z6008,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3101,(R (R Z7042 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4106 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u42 42),Z5135,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2544 49),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3235 63),(R (R Z7242 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3465,(R Z7700 u108 108),(R Z163 u12 12)⟩,⟨Z1129,Z4706,Z1129,Z1129⟩,⟨(R u102 Z1975 102),Z5484,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6703,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨Z354,Z3699,Z354,Z354⟩,⟨Z1327,(R (R Z4909 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2197,Z5763,Z2197,Z2197⟩,⟨(R Z2989 u42 42),Z6880,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z648 79),Z3881,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1496,(R (R Z5015 u12 12) u76 76),Z1496,Z1496⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6095,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3128 63),Z7168,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4166,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1796,Z5155,Z1796,Z1796⟩,⟨(R u49 Z2608 49),Z6256,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3257 127),(R (R Z7262 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3293 127),Z7299,(R u65 Z23 65)⟩,⟨Z924,Z4340,Z924,Z924⟩,⟨Z1834,(R Z5222 u84 84),Z1834,Z1834⟩,⟨Z2668,Z6503,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z237 65),Z3561,(R Z7761 u108 108),(R u65 Z237 65)⟩,⟨Z1241,(R (R Z4747 u12 12) u76 76),Z1241,Z1241⟩,⟨(R u104 Z2065 104),Z5588,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2859,(R (R Z6754 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),Z3759,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,(R (R (R Z4935 u12 12) u76 76) u84 84),Z1376,Z1376⟩,⟨(R (R Z2268 u12 12) u42 42),Z5834,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3018,(R Z6927 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z697,Z4026,Z697,Z697⟩,⟨(R u86 Z1544 86),(R (R Z5051 u12 12) u76 76),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u104 Z2495 104),Z6159,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3195,(R (R Z7194 u18 18) u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,Z7567,(R u1 Z44 1)⟩,⟨Z990,Z4494,Z990,Z990⟩,⟨Z1871,(R (R Z5264 u84 84) u96 96),Z1871,Z1871⟩,⟨(R u49 Z2701 49),Z6579,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3619,(R Z7843 u108 108),(R u102 Z282 102)⟩,⟨Z1280,(R Z4802 u96 96),Z1280,Z1280⟩,⟨(R Z2107 u42 42),Z5686,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6826,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3814,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1403,(R (R Z4974 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2343,Z5959,Z2343,Z2343⟩,⟨Z3071,(R Z7004 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z719,(R (R (R Z4077 u12 12) u76 76) u96 96),Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3219,(R (R Z7228 u18 18) u82 82),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3413,(R Z7673 u108 108),(R u65 Z118 65)⟩,⟨Z1064,Z4585,Z1064,Z1064⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5302 u84 84),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2774 u38 38),Z6660,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z317 15),Z3661,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1307,Z4879,Z1307,Z1307⟩,⟨(R u106 Z2180 106),(R Z5731 u96 96),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2953 113),Z6853,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3854,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,(R (R Z4996 u12 12) u76 76),Z1470,Z1470⟩,⟨(R u106 Z2380 106),Z6019,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3112,(R (R (R Z7048 u18 18) u82 82) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4114 u12 12) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z1753 106),(R Z5140 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2568 113),(R (R Z6219 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3244 63),(R (R Z7246 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3505,Z7711,(R Z189 u76 76)⟩,⟨(R Z1153 u24 24),Z4714,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1998 u40 40),(R Z5521 u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6719,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3719,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1336 u82 82),(R (R Z4916 u12 12) u76 76),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2211,Z5777,Z2211,Z2211⟩,⟨(R u106 Z2994 106),Z6889,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z659 79),Z3886,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1501,(R (R Z5019 u12 12) u76 76),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6108,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3153 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4176,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,Z5168,Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6311,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3261 127),(R (R Z7268 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3266 63),(R (R Z7281 u18 18) u82 82),(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4206 u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1815,Z5185,Z1815,Z1815⟩,⟨(R u113 Z2635 113),Z6412,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z194,Z3521,(R Z7726 u108 108),Z194⟩,⟨(R u88 Z1161 88),(R (R Z4733 u12 12) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2009 104),(R Z5534 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2815 63),Z6728,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3730,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1343,(R (R (R Z4922 u12 12) u76 76) u84 84),Z1343,Z1343⟩,⟨(R Z2237 u108 108),Z5783,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3002,(R (R Z6905 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z680,(R (R Z3974 u12 12) u76 76),Z680,Z680⟩,⟨Z1510,(R (R Z5033 u12 12) u76 76),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6132,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3165 127),(R (R Z7182 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3318,Z7368,(R u65 Z28 65)⟩,⟨Z961,Z4406,Z961,Z961⟩,⟨(R Z1844 u40 40),(R Z5234 u84 84),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2684,Z6540,Z2684,Z2684⟩⟩,⟨⟨Z249,Z3579,(R Z7787 u108 108),Z249⟩,⟨Z1254,Z4754,Z1254,Z1254⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5628,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6761 u18 18) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3764,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,(R (R Z4960 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2313,Z5857,Z2313,Z2313⟩,⟨(R u63 Z3037 63),Z6973,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z707,(R (R Z4050 u12 12) u76 76),Z707,Z707⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5056 u12 12) u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2512 49),(R (R Z6172 u18 18) u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3201,(R (R Z7215 u18 18) u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,(R Z7638 u108 108),(R u65 Z70 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4513 u96 96),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z1894 u38 38),(R Z5271 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2731 113),Z6591,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3637,Z7849,(R u102 (R u86 Z289 86) 102)⟩,⟨Z1287,Z4839,Z1287,Z1287⟩,⟨(R u106 Z2115 106),Z5707,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2921 49),Z6835,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3827,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1424,(R (R Z4979 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2351,Z5982,Z2351,Z2351⟩,⟨Z3087,(R Z7029 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4082 u12 12) u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5105,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3225,(R (R Z7234 u18 18) u82 82),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,Z7684,(R u65 Z130 65)⟩,⟨(R u86 Z1110 86),Z4646,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5309 u84 84),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6675 u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3670,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1315,Z4897,Z1315,Z1315⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5746 u96 96),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z2965,Z6870,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z621 15),Z3868,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,(R (R (R Z5006 u12 12) u76 76) u96 96),Z1482,Z1482⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6036 u18 18) u82 82),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R Z3121 u108 108),Z7080,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z751 79),Z4134,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1782,(R Z5146 u96 96),Z1782,Z1782⟩,⟨(R Z2593 u82 82),(R (R Z6226 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3250 127),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3270 63),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4214 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1821,Z5190,Z1821,Z1821⟩,⟨Z2654,(R Z6432 u108 108),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z201 1),Z3536,Z7738,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4738 u12 12) u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5541 u96 96),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z2837 127),Z6744,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3739,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1363,(R (R (R (R Z4926 u12 12) u76 76) u84 84) u96 96),Z1363,Z1363⟩,⟨Z2247,Z5823,Z2247,Z2247⟩,⟨Z3006,(R (R Z6911 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨Z690,Z3994,Z690,Z690⟩,⟨Z1519,(R (R Z5044 u12 12) u76 76),Z1519,Z1519⟩,⟨Z2466,Z6140,Z2466,Z2466⟩,⟨Z3182,(R (R Z7186 u18 18) u82 82),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3324,Z7426,(R u65 Z34 65)⟩,⟨(R Z965 u84 84),Z4430,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z1850 104),(R Z5248 u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2694,(R Z6552 u108 108),Z2694,Z2694⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3596,Z7792,(R (R Z270 u22 22) u38 38)⟩,⟨Z1262,Z4764,Z1262,Z1262⟩,⟨(R u104 Z2081 104),(R Z5659 u96 96),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u104 Z2891 104),Z6785,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z459,Z3771,Z459,Z459⟩,⟨Z1393,(R (R Z4965 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2319,Z5864,Z2319,Z2319⟩,⟨(R u127 Z3051 127),Z6980,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z712,(R (R Z4062 u12 12) u76 76),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5063 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2522 49),(R (R Z6182 u18 18) u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3210,(R (R Z7219 u18 18) u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3380,Z7643,(R u1 Z91 1)⟩,⟨(R Z1046 u22 22),(R Z4538 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 Z1900 102),(R Z5275 u84 84),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2743 113),(R Z6612 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3644,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1292,(R Z4853 u96 96),Z1292,Z1292⟩,⟨(R u106 Z2167 106),(R Z5713 u96 96),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u49 Z2930 49),(R Z6843 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z512,Z3831,Z512,Z512⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z4985 u12 12) u76 76),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2369 u38 38) u42 42),Z5996,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3094,(R (R Z7038 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4098 u12 12) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5127 u96 96),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2540 113),(R (R Z6210 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3229,(R (R Z7238 u18 18) u82 82),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z153,Z3460,(R Z7692 u108 108),Z153⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4694,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5463 u96 96),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u86 Z2788 86),(R Z6684 u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3686,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1321,(R (R Z4906 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2189,(R Z5751 u96 96),Z2189,Z2189⟩,⟨Z2983,(R Z6877 u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z645 79),Z3878,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1493,(R (R (R Z5010 u12 12) u76 76) u96 96),Z1493,Z1493⟩,⟨(R u102 Z2389 102),Z6080,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3125 63),Z7133,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4150,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1788,Z5152,Z1788,Z1788⟩,⟨(R u49 Z2597 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3254 127),(R (R Z7256 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3274 63),(R (R Z7290 u18 18) u82 82),(R u65 Z20 65)⟩,⟨Z917,(R Z4242 u84 84),Z917,Z917⟩,⟨Z1828,(R (R Z5211 u84 84) u96 96),Z1828,Z1828⟩,⟨Z2665,(R Z6473 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z227 65),Z3557,Z7755,(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4743 u12 12) u76 76),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u104 Z2061 104),Z5560,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2850 127),(R (R Z6751 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3746,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1370,(R (R (R Z4932 u12 12) u76 76) u84 84),Z1370,Z1370⟩,⟨(R Z2263 u42 42),Z5829,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u106 Z3010 106),(R (R Z6915 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z694,(R Z4006 u96 96),Z694,Z694⟩,⟨(R u86 Z1535 86),(R (R Z5048 u12 12) u76 76),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2477,(R Z6152 u108 108),Z2477,Z2477⟩,⟨Z3189,(R (R Z7191 u18 18) u82 82),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,(R Z7448 u108 108),(R u1 Z39 1)⟩,⟨Z978,Z4466,Z978,Z978⟩,⟨(R u104 Z1857 104),(R Z5257 u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2698 u84 84),Z6563,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u86 Z276 86),Z3616,(R Z7809 u108 108),(R u86 Z276 86)⟩,⟨Z1268,(R Z4774 u84 84),Z1268,Z1268⟩,⟨Z2102,Z5668,Z2102,Z2102⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6819,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3799,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1398,(R (R Z4969 u12 12) u76 76),Z1398,Z1398⟩,⟨Z2339,(R (R Z5886 u18 18) u82 82),Z2339,Z2339⟩,⟨(R u127 Z3062 127),Z6990,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z716,(R (R Z4072 u12 12) u76 76),Z716,Z716⟩,⟨Z1629,(R Z5069 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2527 113),(R (R Z6190 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3216,(R (R Z7225 u18 18) u82 82),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3397,Z7656,(R u65 Z115 65)⟩,⟨(R u86 Z1053 86),Z4575,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1923,(R Z5298 u84 84),Z1923,Z1923⟩,⟨Z2753,Z6628,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z308 15),Z3651,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1300,(R Z4857 u96 96),Z1300,Z1300⟩,⟨(R u106 Z2171 106),(R Z5726 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2946 113),Z6847,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3845,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1456,(R (R Z4990 u12 12) u76 76),Z1456,Z1456⟩,⟨(R u106 Z2375 106),(R Z6011 u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3106,(R (R Z7043 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4108 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5136,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2546 49),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3238 63),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z164,Z3467,Z7702,Z164⟩,⟨Z1141,Z4708,Z1141,Z1141⟩,⟨Z1977,Z5487,Z1977,Z1977⟩,⟨(R u102 Z2796 102),Z6712,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z374 u24 24),Z3701,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1330,(R (R (R Z4910 u12 12) u76 76) u96 96),Z1330,Z1330⟩,⟨Z2198,Z5765,Z2198,Z2198⟩,⟨(R Z2990 u42 42),Z6881,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z656 79),Z3883,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1497,(R (R Z5016 u12 12) u76 76),Z1497,Z1497⟩,⟨(R u106 Z2393 106),(R (R Z6102 u18 18) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3140 63),Z7170,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4170,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1799,Z5156,Z1799,Z1799⟩,⟨(R u49 Z2610 49),Z6263,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3258 127),(R (R Z7263 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3295 127),Z7332,(R u65 Z24 65)⟩,⟨Z940,Z4370,Z940,Z940⟩,⟨Z1838,(R Z5223 u84 84),Z1838,Z1838⟩,⟨Z2671,Z6519,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z238 65),Z3564,(R Z7762 u108 108),(R u65 Z238 65)⟩,⟨Z1242,(R (R Z4748 u12 12) u76 76),Z1242,Z1242⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5598 u96 96),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2860,(R (R Z6755 u18 18) u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z440 65),Z3760,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,(R (R (R Z4936 u12 12) u76 76) u84 84),Z1377,Z1377⟩,⟨Z2295,Z5853,Z2295,Z2295⟩,⟨(R u63 Z3024 63),Z6934,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z702,Z4030,Z702,Z702⟩,⟨Z1545,(R (R Z5052 u12 12) u76 76),Z1545,Z1545⟩,⟨(R Z2503 u108 108),Z6163,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3196,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3355,Z7593,(R u65 Z62 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z4498,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1885,(R (R Z5265 u84 84) u96 96),Z1885,Z1885⟩,⟨(R u49 Z2706 49),Z6580,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3620,(R Z7844 u108 108),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1282,(R Z4815 u96 96),Z1282,Z1282⟩,⟨(R Z2108 u42 42),Z5694,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6827,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z491,Z3816,Z491,Z491⟩,⟨Z1405,(R (R Z4975 u12 12) u76 76),Z1405,Z1405⟩,⟨Z2344,Z5960,Z2344,Z2344⟩,⟨Z3079,Z7006,Z3079,Z3079⟩⟩,⟨⟨Z720,(R (R (R Z4078 u12 12) u76 76) u96 96),Z720,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5094,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3220,(R (R Z7229 u18 18) u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,(R Z7678 u108 108),(R u65 Z126 65)⟩,⟨Z1075,Z4586,Z1075,Z1075⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5303 u84 84),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2775 u22 22),Z6663,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z318 15),Z3663,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1309 u18 18),Z4881,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u106 Z2181 106),(R Z5739 u96 96),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u113 Z2955 113),Z6854,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3860,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,(R (R Z5000 u12 12) u76 76),Z1471,Z1471⟩,⟨(R u106 Z2381 106),Z6023,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3115,(R (R Z7049 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4116 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5142 u96 96),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2569 113),(R (R Z6220 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3245 63),(R (R Z7247 u18 18) u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3506,Z7722,(R Z190 u84 84)⟩,⟨(R Z1154 u24 24),Z4718,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2001 u40 40),Z5522,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2806,Z6720,Z2806,Z2806⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3725,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1338 u82 82),(R (R Z4917 u12 12) u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2214,Z5778,Z2214,Z2214⟩,⟨Z2995,Z6891,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z3899 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,(R (R Z5020 u12 12) u76 76),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6112,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3154 127),(R (R Z7177 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4178,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1811,Z5171,Z1811,Z1811⟩,⟨(R u113 Z2624 113),Z6335,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3262 127),(R (R Z7269 u18 18) u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36091 ok36091)
