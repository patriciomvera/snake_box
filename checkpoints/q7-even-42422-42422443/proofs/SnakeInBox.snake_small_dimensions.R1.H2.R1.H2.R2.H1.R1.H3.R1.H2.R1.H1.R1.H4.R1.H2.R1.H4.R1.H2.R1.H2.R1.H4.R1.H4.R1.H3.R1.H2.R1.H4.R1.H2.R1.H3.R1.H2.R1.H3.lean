import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s32285 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939121688) (lf 8707664920497642422284) (lf 57349)) (node (lf 1053944578863022218) (lf 109955994976280) (lf 9002920942854914785348) (lf 1053944578863022218)) (node (lf 66526426882073) (lf 1008923970718318638) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672121417788) (lf 122609103093796) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2885804043) (lf 10939187246) (lf 891794094777925652) (lf 2885804043)) (node (lf 68723570860061) (lf 113257751363608) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 123152819290166) (lf 876645) (lf 876645)) (node (lf 3490073) (lf 14966030396) (lf 3490073) (lf 3490073))) (node (node (lf 10403094675) (lf 117660831318102) (lf 107759119400996) (lf 10403094675)) (node (lf 13490512069) (lf 8043699236229295472668) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 963883577471844430) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 1062972122102333528) (lf 3293511) (lf 3293511))) (node (node (lf 33537050976269) (lf 8053440528) (lf 972875381952970802) (lf 33537050976269)) (node (lf 15101173961) (lf 963882476215304236) (lf 15101173961) (lf 15101173961)) (node (lf 16309182643) (lf 122604942032908) (lf 16309182643) (lf 16309182643)) (node (lf 3260781) (lf 115454224334856) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1204359) (lf 7516479512) (lf 8707745985290935238668) (lf 1204359)) (node (lf 32439284441139) (lf 119852807602200) (lf 1062958370959097926) (lf 32439284441139)) (node (lf 67626206978123) (lf 900822184887795764) (lf 67626206978123) (lf 67626206978123)) (node (lf 909407) (lf 107758515421222) (lf 909407) (lf 909407))) (node (node (lf 42332338626571) (lf 107214866432052) (lf 9002902902068126203924) (lf 42332338626571)) (node (lf 1728707) (lf 138546787581976) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1008908579166224442) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 107758515617860) (lf 3227941) (lf 3227941))) (node (node (lf 10182836931262867980292) (lf 85763786211344) (lf 1062968266563715108) (lf 10182836931262867980292)) (node (lf 129207314784459) (lf 981870488727535644) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930605) (lf 1135024762164019286) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490127) (lf 76968229961736) (lf 3490127) (lf 3490127))) (node (node (lf 270363) (lf 8053506064) (lf 909824987438334002) (lf 270363)) (node (lf 14430134419) (lf 119854284357676) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 1004421473555382284) (lf 8121147447) (lf 8121147447)) (node (lf 3342709) (lf 108858631045128) (lf 3342709) (lf 3342709)))) (node (node (node (lf 2483200005) (lf 900809546141335580) (lf 1062926485121990668) (lf 2483200005)) (node (lf 33538661720085) (lf 112155286749208) (lf 1098997064119582808) (lf 33538661720085)) (node (lf 68725718605901) (lf 981897974504865844) (lf 68725718605901) (lf 68725718605901)) (node (lf 3219847) (lf 909820589593149482) (lf 3219847) (lf 3219847))) (node (node (lf 112160656171146) (lf 13087211574) (lf 4026843172) (lf 112160656171146)) (node (lf 56630687883271) (lf 1008892084880785436) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315693605) (lf 8265105225299742343240) (lf 7315693605) (lf 7315693605)) (node (lf 3408175) (lf 108858631249990) (lf 3408175) (lf 3408175))) (node (node (lf 13745439023113) (lf 85764994203664) (lf 129749620326438) (lf 13745439023113)) (node (lf 51132458639373) (lf 7516569644) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 122610042732607) (lf 7584211023) (lf 7584211023)) (node (lf 3293529) (lf 81370034634760) (lf 3293529) (lf 3293529))) (node (node (lf 122056126677134) (lf 1008919572671741968) (lf 972885277557686332) (lf 122056126677134)) (node (lf 118761350267028) (lf 8053489710) (lf 118761350267028) (lf 118761350267028)) (node (lf 13872496543863466164312) (lf 1004400583371014164) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 3473789) (lf 6567707499954620760076) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13355901063) (lf 10939187244) (lf 81367887298580) (lf 13355901063)) (node (lf 94905178124558541550665770) (lf 927851479636181016) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778327) (lf 138546787582004) (lf 778327) (lf 778327)) (node (lf 3293453) (lf 972875382422962226) (lf 3293453) (lf 3293453))) (node (node (lf 10035172900632860393480) (lf 1008916280780783688) (lf 97862709297188) (lf 10035172900632860393480)) (node (lf 8486430125394151096454) (lf 1008892084880850972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135255904018630) (lf 8265069198701746569292) (lf 135255904018630) (lf 135255904018630)) (node (lf 3506491) (lf 1099000918181838922) (lf 3506491) (lf 3506491))) (node (node (lf 10537361555) (lf 112155286667280) (lf 882798992432857130) (lf 10537361555)) (node (lf 1695823) (lf 117653515976748) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 111057050353672) (lf 7852679251) (lf 7852679251)) (node (lf 3490145) (lf 93462515236872) (lf 3490145) (lf 3490145))) (node (node (lf 10773348923200854310916) (lf 85764859985944) (lf 6980075580) (lf 10773348923200854310916)) (node (lf 119311441748119) (lf 918844280247222318) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315707) (lf 81370840555540) (lf 16846315707) (lf 16846315707)) (node (lf 102265520603152) (lf 76972793561100) (lf 102265520603152) (lf 102265520603152))))) (node (node (node (node (lf 548869) (lf 13086654488) (lf 945832893065166860) (lf 548869)) (node (lf 33538124898317) (lf 119852807585816) (lf 972885278631592004) (lf 33538124898317)) (node (lf 66526426767385) (lf 119854821228590) (lf 66526426767385) (lf 66526426767385)) (node (lf 139105000128748) (lf 122610042732580) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 9597722763) (lf 109964249595950) (lf 81370034962452) (lf 9597722763)) (node (lf 68723570745373) (lf 117655261069336) (lf 68723570745373) (lf 68723570745373)) (node (lf 843843) (lf 900822187572265018) (lf 843843) (lf 843843)) (node (lf 3440925) (lf 129749620351036) (lf 3440925) (lf 3440925))) (node (node (lf 14161207443) (lf 119859854573658) (lf 108857825738788) (lf 14161207443)) (node (lf 118760746303684) (lf 9298077833243826683932) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943819) (lf 981897975981359182) (lf 16040943819) (lf 16040943819)) (node (lf 3490121) (lf 14966128732) (lf 3490121) (lf 3490121))) (node (node (lf 85835946946058649289785356) (lf 109955995041808) (lf 1098976173398392882) (lf 85835946946058649289785356)) (node (lf 15034073292) (lf 112158239719468) (lf 15034073292) (lf 15034073292)) (node (lf 66528306159669) (lf 801717705861644300) (lf 66528306159669) (lf 66528306159669)) (node (lf 3375473) (lf 129749620326408) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597579) (lf 10939727896) (lf 7748542315054057996300) (lf 1597579)) (node (lf 92487031301390908245950482) (lf 138546786975768) (lf 972888576361168970) (lf 92487031301390908245950482)) (node (lf 104576584825608357357895706) (lf 918844280247222324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056415) (lf 115455096930342) (lf 2056415) (lf 2056415))) (node (node (lf 24740957921293) (lf 10939662388) (lf 8707773011286746021908) (lf 24740957921293)) (node (lf 97926681079912863791333380) (lf 900805692213264412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 7896125307828606435400) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 1062957271447494724) (lf 3162407) (lf 3162407))) (node (node (lf 85771907383428) (lf 3624075280) (lf 134148203970596) (lf 85771907383428)) (node (lf 8043708269824413548682) (lf 9298167905236374257692) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016382146554406048989228) (lf 1135026961187274842) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3227987) (lf 882782497342062600) (lf 3227987) (lf 3227987))) (node (node (lf 778273) (lf 1135009369000722448) (lf 972875382221635634) (lf 778273)) (node (lf 8929206034056095482002) (lf 1135030259721961516) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113038991888536552793096246) (lf 122604942589964) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 3408249) (lf 111057654333448) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221601413) (lf 981891931620196380) (lf 801722100888141844) (lf 13221601413)) (node (lf 11363716799950764785700) (lf 7516635160) (lf 134148204068956) (lf 11363716799950764785700)) (node (lf 53332555702301) (lf 1135020364117164084) (lf 53332555702301) (lf 53332555702301)) (node (lf 3318163) (lf 972870984376451114) (lf 3318163) (lf 3318163))) (node (node (lf 1140973579) (lf 918836589504331834) (lf 93462515236900) (lf 1140973579)) (node (lf 98531217821732469624815622) (lf 85765531271196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 8265123239698251857992) (lf 16443613413) (lf 16443613413)) (node (lf 3162419) (lf 1098987168514957382) (lf 3162419) (lf 3162419))) (node (node (lf 48930482233353) (lf 918820090991050768) (lf 7453286339975785627690) (lf 48930482233353)) (node (lf 12249124504285601103884) (lf 109955995041836) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449731119) (lf 122604941836296) (lf 7449731119) (lf 7449731119)) (node (lf 3440987) (lf 93461307228168) (lf 3440987) (lf 3440987))) (node (node (lf 2214797329) (lf 1008923970718318608) (lf 1098986069003108412) (lf 2214797329)) (node (lf 134154915709076) (lf 113254932594734) (lf 134154915709076) (lf 134154915709076)) (node (lf 8389615731) (lf 882786897200971796) (lf 8389615731) (lf 8389615731)) (node (lf 3383707) (lf 8707529812508821061644) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133852209159) (lf 119857706909740) (lf 7453250299084138692628) (lf 40133852209159)) (node (lf 138001260109995) (lf 109959216431128) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 109959216431158) (lf 1827031) (lf 1827031)) (node (lf 3457297) (lf 122607492726834) (lf 3457297) (lf 3457297))) (node (node (lf 1224996691971768328) (lf 109959216431139) (lf 108856349261860) (lf 1224996691971768328)) (node (lf 48933166964805) (lf 8264979100320919928860) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738633) (lf 9298122895628379537484) (lf 66527500738633) (lf 66527500738633)) (node (lf 3350935) (lf 122609640112210) (lf 3350935) (lf 3350935))) (node (node (lf 12550627475) (lf 123151745122320) (lf 8707773023381373927466) (lf 12550627475)) (node (lf 12322920488879339913230) (lf 138546787041324) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332435) (lf 118753631862792) (lf 8255332435) (lf 8255332435)) (node (lf 3195235) (lf 1062942977795899400) (lf 3195235) (lf 3195235))) (node (node (lf 10847144912192639614982) (lf 900805692213133336) (lf 134148204068924) (lf 10847144912192639614982)) (node (lf 135804116066455) (lf 109958679560238) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 1098959680724262932) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 119859854393360) (lf 76969840787468) (lf 119859854393360) (lf 119859854393360))))) (node (node (node (node (lf 286739) (lf 109964249595928) (lf 1062926485121630220) (lf 286739)) (node (lf 59927477723173) (lf 138546786959384) (lf 1062957271447470148) (lf 59927477723173)) (node (lf 14564384969) (lf 8053981230) (lf 14564384969) (lf 14564384969)) (node (lf 1056887) (lf 14966128676) (lf 1056887) (lf 1056887))) (node (node (lf 11476787339) (lf 123158389325870) (lf 7305793440084505690132) (lf 11476787339)) (node (lf 516143) (lf 119854284357656) (lf 516143) (lf 516143)) (node (lf 942115) (lf 918836586081779770) (lf 942115) (lf 942115)) (node (lf 3359007) (lf 134155384815676) (lf 3359007) (lf 3359007))) (node (node (lf 7748434236364146507923) (lf 1135026965952036954) (lf 111056849027108) (lf 7748434236364146507923)) (node (lf 58829979639883) (lf 9298086840443081441308) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 1135020364117442638) (lf 15772246187) (lf 15772246187)) (node (lf 3260747) (lf 134155384815708) (lf 3260747) (lf 3260747))) (node (node (lf 85837127663780156267462668) (lf 119852807651344) (lf 882803390479368242) (lf 85837127663780156267462668)) (node (lf 50033618214931) (lf 113257214492716) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936101522781798452) (lf 882782499154460684) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3482023) (lf 107758314094600) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 107212853051420) (lf 8707773006888699510796) (lf 1089541)) (node (lf 133052920774802) (lf 113254932578328) (lf 111057654480970) (lf 133052920774802)) (node (lf 1126021967331868874) (lf 109958679560244) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658067569) (lf 14966128678) (lf 8658067569) (lf 8658067569))) (node (node (lf 81000833945388945089052676) (lf 138546787147828) (lf 972858889547218964) (lf 81000833945388945089052676)) (node (lf 15369576645) (lf 85769960390684) (lf 15369576645) (lf 15369576645)) (node (lf 8929278100447367282850) (lf 918844283200045128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 909835982755938374) (lf 3326247) (lf 3326247))) (node (node (lf 3691192343) (lf 113254932348944) (lf 93462515236902) (lf 3691192343)) (node (lf 1679437) (lf 3490037804) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 138546787582064) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3359063) (lf 76972793364488) (lf 3359063) (lf 3359063))) (node (node (lf 188431) (lf 109959216431120) (lf 97863514947634) (lf 188431)) (node (lf 16443400389) (lf 3624304686) (lf 16443400389) (lf 16443400389)) (node (lf 66528440393833) (lf 1099000914021089292) (lf 66528440393833) (lf 66528440393833)) (node (lf 3506553) (lf 118754235842568) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1543577607) (lf 3087368227) (lf 909808493555646484) (lf 1543577607)) (node (lf 65424633258007) (lf 927843783054671896) (lf 65424633258007) (lf 65424633258007)) (node (lf 12839366271999406604316) (lf 1008926169741606964) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3383707) (lf 1062942977796333610) (lf 3383707) (lf 3383707))) (node (node (lf 5301723147) (lf 107214866874426) (lf 972870983906312228) (lf 5301723147)) (node (lf 113812943986823) (lf 927827290380206108) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892455) (lf 1008916275210747976) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 972888576562495562) (lf 3408183) (lf 3408183))) (node (node (lf 10330573015638421454856) (lf 1008892084880637968) (lf 882798990016872490) (lf 10330573015638421454856)) (node (lf 130305886871749) (lf 123151745187884) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946281) (lf 14965571592) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244381) (lf 108856349065224) (lf 3244381) (lf 3244381))) (node (node (lf 319523) (lf 1008926169741606928) (lf 111057654333500) (lf 319523)) (node (lf 48934106587159) (lf 138546787041326) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255332411) (lf 909808494965243924) (lf 8255332411) (lf 8255332411)) (node (lf 3539327) (lf 801717702841630732) (lf 3539327) (lf 3539327)))) (node (node (node (lf 79791760533807327459983364) (lf 10939662380) (lf 7231925398996240449556) (lf 79791760533807327459983364)) (node (lf 137451504287898) (lf 1008918473160097816) (lf 137451504287898) (lf 137451504287898)) (node (lf 53332555800609) (lf 112157702848566) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178773) (lf 1099000916571226162) (lf 3178773) (lf 3178773))) (node (node (lf 3422724115) (lf 1008918477656555596) (lf 6174507044) (lf 3422724115)) (node (lf 48933166964745) (lf 7896107269240841109532) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196222757368004680) (lf 9298140910026889052236) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227973) (lf 1062972121699680338) (lf 3227973) (lf 3227973))) (node (node (lf 14698373275) (lf 3490037776) (lf 972870984175124522) (lf 14698373275)) (node (lf 16040714439) (lf 918844280247222316) (lf 16040714439) (lf 16040714439)) (node (lf 16577896691) (lf 6980100104) (lf 16577896691) (lf 16577896691)) (node (lf 3342691) (lf 972875381952888840) (lf 3342691) (lf 3342691))) (node (node (lf 58827026571307) (lf 1008892084880637976) (lf 891820484533469252) (lf 58827026571307)) (node (lf 9076798002144061472918) (lf 1008918473160097838) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889492573) (lf 122606955348004) (lf 70926889492573) (lf 70926889492573)) (node (lf 10939727888) (lf 7453250294686092181516) (lf 10939727888) (lf 10939727888))))) (node (node (node (node (lf 1204357) (lf 117658683621400) (lf 7748515293456293724172) (lf 1204357)) (node (lf 25841409253391) (lf 109955994992664) (lf 909835983359918150) (lf 25841409253391)) (node (lf 1794139) (lf 117653515976756) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 134155384815652) (lf 1007727) (lf 1007727))) (node (node (lf 13624500363) (lf 138549404860462) (lf 882786897804951572) (lf 13624500363)) (node (lf 680003) (lf 123153356161048) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 8265105217603160948794) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 945863680263340100) (lf 3490079) (lf 3490079))) (node (node (lf 29139004465157) (lf 10939727984) (lf 115455700910116) (lf 29139004465157)) (node (lf 99740291233316286277107722) (lf 963856090218020892) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722712109) (lf 1008923971792142422) (lf 62129722712109) (lf 62129722712109)) (node (lf 3457357) (lf 134155384815720) (lf 3457357) (lf 3457357))) (node (node (lf 86321998758028) (lf 138546787024912) (lf 891810588928819250) (lf 86321998758028)) (node (lf 12470512451469747699730) (lf 117655261069356) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 138554908754148) (lf 1004413776973873164) (lf 138554908754148) (lf 138554908754148)) (node (lf 3178869) (lf 909835981346619400) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4630585349) (lf 107212853116956) (lf 972854492306014220) (lf 4630585349)) (node (lf 64325524299827) (lf 7516618776) (lf 9002984000946279481426) (lf 64325524299827)) (node (lf 9224371956382669815962) (lf 1008918473160097844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969249) (lf 882798991828877354) (lf 8657969249) (lf 8657969249))) (node (node (lf 112710479093893) (lf 119857706909750) (lf 1098959680724238356) (lf 112710479093893)) (node (lf 1630279) (lf 837755296490569756) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 8265069196502723313736) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 972886377539240006) (lf 3309867) (lf 3309867))) (node (node (lf 5838921751) (lf 7516389392) (lf 1098976173398310950) (lf 5838921751)) (node (lf 59929625469003) (lf 112155286683692) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135037413930598604) (lf 14965792806) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3539287) (lf 81367887151112) (lf 3539287) (lf 3539287))) (node (node (lf 1269911) (lf 112157702848528) (lf 9003074055346641010738) (lf 1269911)) (node (lf 14564237461) (lf 117653515960366) (lf 14564237461) (lf 14564237461)) (node (lf 70926621024345) (lf 122605478920212) (lf 70926621024345) (lf 70926621024345)) (node (lf 3375485) (lf 129749620588552) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4764852231) (lf 3490021411) (lf 81370840072212) (lf 4764852231)) (node (lf 1531963) (lf 102262098051096) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441746460) (lf 123153356161076) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3293449) (lf 97862910705714) (lf 3293449) (lf 3293449))) (node (node (lf 13892706439) (lf 1135014320964337722) (lf 97860561813540) (lf 13892706439)) (node (lf 118211393151111) (lf 85769960456220) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 1135017065582559304) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 111057654505546) (lf 3522871) (lf 3522871))) (node (node (lf 3959660571) (lf 3087368208) (lf 93465468174378) (lf 3959660571)) (node (lf 13758931085) (lf 102258474139692) (lf 13758931085) (lf 13758931085)) (node (lf 1657395039200723052) (lf 14965768200) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3375457) (lf 6979616776) (lf 3375457) (lf 3375457))) (node (node (lf 1466531) (lf 1135030259721961488) (lf 1098993765584617532) (lf 1466531)) (node (lf 103367511432038939215151174) (lf 1008908577555300398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980599019) (lf 972858889748545556) (lf 16980599019) (lf 16980599019)) (node (lf 13086588944) (lf 909804095509135372) (lf 13086588944) (lf 13086588944)))) (node (node (node (lf 1138699) (lf 138549404860460) (lf 801722104512135188) (lf 1138699)) (node (lf 33539064504349) (lf 963883575726948376) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450695200) (lf 1008923970718318646) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375385) (lf 115455096930364) (lf 3375385) (lf 3375385))) (node (node (lf 5570256915) (lf 113262784806990) (lf 891820483057057828) (lf 5570256915)) (node (lf 57729259970569) (lf 900805695434719260) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 112158240014412) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 122610042765400) (lf 3162439) (lf 3162439))) (node (node (lf 51129237069845) (lf 113254932529168) (lf 1098971775352143914) (lf 51129237069845)) (node (lf 8781650092016033906830) (lf 1008916274136809516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 134155384815624) (lf 16577880275) (lf 16577880275)) (node (lf 3309929) (lf 1098976173398310920) (lf 3309929) (lf 3309929))) (node (node (lf 102266058326154) (lf 3087368216) (lf 7969903274725300846660) (lf 102266058326154)) (node (lf 66526963769431) (lf 1008919572671741998) (lf 66526963769431) (lf 66526963769431)) (node (lf 68726792364093) (lf 107758515421220) (lf 68726792364093) (lf 68726792364093)) (node (lf 10939105304) (lf 8707628891700623392780) (lf 10939105304) (lf 10939105304)))))) (node (node (node (node (node (lf 90117) (lf 4496670744) (lf 9002812825677532119052) (lf 90117)) (node (lf 33538124898341) (lf 112155286667288) (lf 7969939303522319876164) (lf 33538124898341)) (node (lf 66526963769417) (lf 117655261069358) (lf 66526963769417) (lf 66526963769417)) (node (lf 114852675792886373586534460) (lf 115455096930340) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2885902347) (lf 13086670894) (lf 909808493555843092) (lf 2885902347)) (node (lf 33538661785629) (lf 1135020364117164056) (lf 33538661785629) (lf 33538661785629)) (node (lf 942181) (lf 7527172404258653405242) (lf 942181) (lf 942181)) (node (lf 3522841) (lf 6979838012) (lf 3522841) (lf 3522841))) (node (node (lf 12013707411) (lf 117660831383638) (lf 1062957271447273508) (lf 12013707411)) (node (lf 119310502125765) (lf 8265060165114212745244) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846266603) (lf 963883578008715342) (lf 16846266603) (lf 16846266603)) (node (lf 3342663) (lf 1098997064119607384) (lf 3342663) (lf 3342663))) (node (node (lf 51129237020685) (lf 138546786975760) (lf 97862709379122) (lf 51129237020685)) (node (lf 123159128408264) (lf 981896874993221676) (lf 123159128408264) (lf 123159128408264)) (node (lf 9224480056519836713138) (lf 122604942049292) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309933) (lf 118753161871368) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1597575) (lf 10939662360) (lf 9002893890470824935436) (lf 1597575)) (node (lf 30240126951443) (lf 123151745138712) (lf 1062958370959196230) (lf 30240126951443)) (node (lf 51133398212635) (lf 1008908577555300404) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138689183988937637950) (lf 122608700391462) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 42333143932939) (lf 109964249595956) (lf 7969903248337021779988) (lf 42333143932939)) (node (lf 1613893) (lf 85764994334748) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 9298167921729048674362) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 122608700588100) (lf 3260709) (lf 3260709))) (node (node (lf 10182836931263069331460) (lf 2952986640) (lf 1098997064119549988) (lf 10182836931263069331460)) (node (lf 120410282221707) (lf 9298140883638609985564) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722466349) (lf 1008926170815397978) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539279) (lf 765688905285599240) (lf 3539279) (lf 3539279))) (node (node (lf 270359) (lf 918836583665713168) (lf 9002920932959310135346) (lf 270359)) (node (lf 16309248211) (lf 1135026961187029036) (lf 16309248211) (lf 16309248211)) (node (lf 7986896951) (lf 76972190040076) (lf 7986896951) (lf 7986896951)) (node (lf 3252619) (lf 1062958370958917640) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 900827138327379996) (lf 9003074034455920082956) (lf 4630683653)) (node (lf 64325524299813) (lf 113254932594712) (lf 1062968266563846232) (lf 64325524299813)) (node (lf 51133398229021) (lf 1008919572671742004) (lf 51133398229021) (lf 51133398229021)) (node (lf 3260675) (lf 1004413778987139114) (lf 3260675) (lf 3260675))) (node (node (lf 918820095354028164) (lf 138549404860470) (lf 107756703236132) (lf 918820095354028164)) (node (lf 98531217821735768226848834) (lf 85769423536156) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 963880278936961096) (lf 7852564549) (lf 7852564549)) (node (lf 3440943) (lf 122608834904134) (lf 3440943) (lf 3440943))) (node (node (lf 48929945346057) (lf 85765396856848) (lf 134148203708454) (lf 48929945346057)) (node (lf 59928551661581) (lf 8053440556) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 14966128703) (lf 7584210991) (lf 7584210991)) (node (lf 3342681) (lf 81370839941128) (lf 3342681) (lf 3342681))) (node (node (lf 2214830105) (lf 113257214492688) (lf 107758314094652) (lf 2214830105)) (node (lf 134154915823764) (lf 138546787024942) (lf 134154915823764) (lf 134154915823764)) (node (lf 13872528070710259417176) (lf 81368088805396) (lf 13872528070710259417176) (lf 13872528070710259417176)) (node (lf 3506557) (lf 666609714691473420) (lf 3506557) (lf 3506557)))) (node (node (node (lf 108861718642823) (lf 102265520603180) (lf 1098959680723795988) (lf 108861718642823)) (node (lf 94905178124558541550665754) (lf 963880277192015896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 918844280247222326) (lf 778319) (lf 778319)) (node (lf 3326221) (lf 1004421476105519154) (lf 3326221) (lf 3326221))) (node (node (lf 1224988445433233416) (lf 109958679560227) (lf 97863514603556) (lf 1224988445433233416)) (node (lf 8486466154191170060422) (lf 1134992876326273052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 8043744298613848326220) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522875) (lf 972892974609006674) (lf 3522875) (lf 3522875))) (node (node (lf 10537361547) (lf 113254932512784) (lf 8707746001783609655338) (lf 10537361547)) (node (lf 61028197556295) (lf 123151745204268) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 122609103093768) (lf 7852679219) (lf 7852679219)) (node (lf 3514795) (lf 882798990016725000) (lf 3514795) (lf 3514795))) (node (node (lf 10773348927598900822020) (lf 85764994203672) (lf 129749620588604) (lf 10773348927598900822020)) (node (lf 135804250415303) (lf 927851479636181038) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 122605479460884) (lf 16846250203) (lf 16846250203)) (node (lf 109964249595920) (lf 1062926485121433612) (lf 109964249595920) (lf 109964249595920))))) (node (node (node (node (lf 90119) (lf 13086670872) (lf 972854491232043020) (lf 90119)) (node (lf 59927477723179) (lf 123151745122328) (lf 8707836088069808390212) (lf 59927477723179)) (node (lf 12691900407449987498056) (lf 123152819290158) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980590836) (lf 6376095780) (lf 16980590836) (lf 16980590836))) (node (node (lf 10403029131) (lf 113262784528430) (lf 81370840268820) (lf 10403029131)) (node (lf 95509714816837451367415836) (lf 117655797940248) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 843811) (lf 900822188109135930) (lf 843811) (lf 843811)) (node (lf 3473693) (lf 129749620613180) (lf 3473693) (lf 3473693))) (node (node (lf 12013756563) (lf 119854821228579) (lf 108858631045156) (lf 12013756563)) (node (lf 1663051) (lf 7896134290838605381660) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 9298140911126400680014) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 129749620613212) (lf 3162443) (lf 3162443))) (node (node (lf 85837127537679366701088780) (lf 112155286732816) (lf 7305793456577180106802) (lf 85837127537679366701088780)) (node (lf 15034073288) (lf 1135019264605519916) (lf 15034073288) (lf 15034073288)) (node (lf 68727597867061) (lf 1004400582834143244) (lf 68727597867061) (lf 68727597867061)) (node (lf 3408241) (lf 134148203708424) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335443) (lf 13087211544) (lf 7969903243938975268876) (lf 1335443)) (node (lf 92487031319405306755432466) (lf 102258474123288) (lf 972888577166475338) (lf 92487031319405306755432466)) (node (lf 120410684874907) (lf 927851479636181044) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 122609640030246) (lf 2023663) (lf 2023663))) (node (node (lf 42333143965709) (lf 13087146036) (lf 9002920916466635718676) (lf 42333143965709)) (node (lf 11953940559313576148996) (lf 981870486713892892) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925283) (lf 8043699260418551283784) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 1062972120760156228) (lf 3211559) (lf 3211559))) (node (node (lf 1237015) (lf 102258473893904) (lf 129749620686884) (lf 1237015)) (node (lf 8634004080183119200394) (lf 85769960947740) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824868412175078228012) (lf 123153356292192) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3277139) (lf 891789696731021320) (lf 3277139) (lf 3277139))) (node (node (lf 221207) (lf 918844280247222288) (lf 972875383026942002) (lf 221207)) (node (lf 14564352197) (lf 8053981228) (lf 14564352197) (lf 14564352197)) (node (lf 16577880279) (lf 1062926485121916940) (lf 16577880279) (lf 16577880279)) (node (lf 3424633) (lf 972892974139195400) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221666949) (lf 1008913529384468508) (lf 81367887282196) (lf 13221666949)) (node (lf 11363716799950764785684) (lf 8053506072) (lf 1099008059235991644) (lf 11363716799950764785684)) (node (lf 68725987057693) (lf 1008923970718318644) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326211) (lf 122606955757610) (lf 3326211) (lf 3326211))) (node (node (lf 1140973575) (lf 1008908582051905594) (lf 882798990016725028) (lf 1140973575)) (node (lf 98531217821735768159698950) (lf 837755296490618908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 981894677446475848) (lf 15906676933) (lf 15906676933)) (node (lf 3375413) (lf 1099000917913403462) (lf 3375413) (lf 3375413))) (node (node (lf 10330320810210796666888) (lf 927827290380009488) (lf 7748434245155675324458) (lf 10330320810210796666888)) (node (lf 13758980293) (lf 112155286732844) (lf 13758980293) (lf 13758980293)) (node (lf 16040943823) (lf 81370235961352) (lf 16040943823) (lf 16040943823)) (node (lf 3490139) (lf 97859890610184) (lf 3490139) (lf 3490139))) (node (node (lf 6509830169) (lf 117655261069328) (lf 108858631045180) (lf 6509830169)) (node (lf 1761367) (lf 117653515976750) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 1004410478975811604) (lf 8389615707) (lf 8389615707)) (node (lf 3441023) (lf 9002677717688710758412) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13745036271621) (lf 119859854393388) (lf 8707628896098669903892) (lf 13745036271621)) (node (lf 138001260044443) (lf 1135017065582231576) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827023) (lf 1135017065582231606) (lf 1827023) (lf 1827023)) (node (lf 3490065) (lf 1062972119552196658) (lf 3490065) (lf 3490065))) (node (node (lf 1204243) (lf 109959216431171) (lf 111055640952868) (lf 1204243)) (node (lf 57729259987013) (lf 837755300114546716) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 8265123241897275113548) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 115455701016658) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 7516553232) (lf 9002920928561263624234) (lf 14698111123)) (node (lf 13893198023) (lf 900822184887795756) (lf 13893198023) (lf 13893198023)) (node (lf 8255332403) (lf 122610042732552) (lf 8255332403) (lf 8255332403)) (node (lf 3228003) (lf 97860561813512) (lf 3228003) (lf 3228003))) (node (node (lf 88859811120685952352403462) (lf 918820090991050776) (lf 1099008059235991612) (lf 88859811120685952352403462)) (node (lf 9076798002144061571270) (lf 109959216431150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 1099000914557960212) (lf 2072701) (lf 2072701)) (node (lf 123158389325840) (lf 1062926485121449996) (lf 123158389325840) (lf 123158389325840))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112161125400600) (lf 1098955282677465100) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 3490037784) (lf 1062957271447568452) (lf 59926403915789)) (node (lf 123709622509769) (lf 138546787516462) (lf 123709622509769) (lf 123709622509769)) (node (lf 1056879) (lf 129749620613156) (lf 1056879) (lf 1056879))) (node (node (lf 13624270987) (lf 13087146030) (lf 7453367392674450538516) (lf 13624270987)) (node (lf 565315) (lf 119854821228568) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 918836586618650682) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 891820484734795844) (lf 3408159) (lf 3408159))) (node (node (lf 1220629) (lf 123158389456992) (lf 111057654333476) (lf 1220629)) (node (lf 99740291233317385855918146) (lf 8043744272225569259548) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9224444023324234301610) (lf 8265123247394833252438) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293515) (lf 129749620686943) (lf 3293515) (lf 3293515))) (node (node (lf 85837127663781805736230924) (lf 123151745187856) (lf 8707746006181656166450) (lf 85837127663781805736230924)) (node (lf 63228026183699) (lf 1135020364117164076) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936103172250566708) (lf 1004410478438940684) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3506545) (lf 107759119400968) (lf 3506545) (lf 3506545)))) (node (node (node (lf 872488965) (lf 89620667023388) (lf 9002920912068589207564) (lf 872488965)) (node (lf 1089973376418857106) (lf 117653515960344) (lf 1062960569982353482) (lf 1089973376418857106)) (node (lf 999919527894007962) (lf 109959216431156) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8658067553) (lf 129757338239014) (lf 8658067553) (lf 8658067553))) (node (node (lf 81000834017446539126980612) (lf 138551552344116) (lf 9002983966861419020308) (lf 81000834017446539126980612)) (node (lf 13490495621) (lf 1134992876326191132) (lf 13490495621) (lf 13490495621)) (node (lf 1876069) (lf 9298077857433082495048) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 1004413780866187334) (lf 3162411) (lf 3162411))) (node (node (lf 5838675991) (lf 117653515730960) (lf 1062942977795899430) (lf 5838675991)) (node (lf 51132458688581) (lf 3624255532) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554371817700) (lf 14965792776) (lf 138554371817700) (lf 138554371817700)) (node (lf 3424599) (lf 1062926485121237000) (lf 3424599) (lf 3424599))) (node (node (lf 778263) (lf 1135017065582231568) (lf 1098976173398655026) (lf 778263)) (node (lf 14161584277) (lf 109955995041838) (lf 14161584277) (lf 14161584277)) (node (lf 66528440295513) (lf 81370236092436) (lf 66528440295513) (lf 66528440295513)) (node (lf 3539321) (lf 1062968266563715080) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2617319431) (lf 10939121708) (lf 945837291111481364) (lf 2617319431)) (node (lf 11437512784544503578662) (lf 963872580610506776) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12839492374438441861148) (lf 119854821228596) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3178761) (lf 1062972119015325738) (lf 3178761) (lf 3178761))) (node (node (lf 5301723143) (lf 102265521111098) (lf 93464662720548) (lf 5301723143)) (node (lf 127008023060679) (lf 981870486713958428) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 1008916275747618888) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 1004421477716131914) (lf 3424567) (lf 3424567))) (node (node (lf 10330573015638421438472) (lf 85769423388688) (lf 909820588183748650) (lf 10330573015638421438472)) (node (lf 112713566560397) (lf 7516618796) (lf 112713566560397) (lf 112713566560397)) (node (lf 70926084186217) (lf 14965587976) (lf 70926084186217) (lf 70926084186217)) (node (lf 3277149) (lf 115454224138248) (lf 3277149) (lf 3277149))) (node (node (lf 352291) (lf 1135026961187029008) (lf 1062960569982206012) (lf 352291)) (node (lf 65426915254343) (lf 900822184887795758) (lf 65426915254343) (lf 65426915254343)) (node (lf 8255266907) (lf 1004413777510744084) (lf 8255266907) (lf 8255266907)) (node (lf 13086425104) (lf 76969840771084) (lf 13086425104) (lf 13086425104)))) (node (node (node (lf 9740205138888510980100) (lf 13087146028) (lf 7748434233061047418900) (lf 9740205138888510980100)) (node (lf 137451504222362) (lf 112157702848536) (lf 137451504222362) (lf 137451504222362)) (node (lf 12987084341976450695256) (lf 112158239719478) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3277077) (lf 107758515421244) (lf 3277077) (lf 3277077))) (node (node (lf 5570207763) (lf 963883583041880142) (lf 6979813412) (lf 5570207763)) (node (lf 57729259986953) (lf 8043681221830785957916) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 1008918474234003532) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 1098993765584724050) (lf 3260741) (lf 3260741))) (node (node (lf 8043618171440365453450) (lf 102258474074128) (lf 8707836073776157229098) (lf 8043618171440365453450)) (node (lf 13893165199) (lf 927851479636181036) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 14966128648) (lf 16846332147) (lf 16846332147)) (node (lf 3178857) (lf 97862709297160) (lf 3178857) (lf 3178857))) (node (node (lf 90068884478223274941366282) (lf 85769423388696) (lf 891820485338775620) (lf 90068884478223274941366282)) (node (lf 9076798001593970114710) (lf 112157702848558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 97862910623780) (lf 68727329366109) (lf 68727329366109)) (node (lf 13087211536) (lf 7969759128750899150860) (lf 13087211536) (lf 13087211536))))) (node (node (node (node (lf 1335429) (lf 117660831105048) (lf 7969876222341210996748) (lf 1335429)) (node (lf 11142328850567594852366) (lf 112155286683672) (lf 945864780378947654) (lf 11142328850567594852366)) (node (lf 51133398278219) (lf 123151745204276) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 122606955348006) (lf 1007711) (lf 1007711))) (node (node (lf 7453250302387237781643) (lf 138551552344110) (lf 8707745989688981749780) (lf 7453250302387237781643)) (node (lf 1614019) (lf 1135030259721961496) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 8265123232001670463546) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 1004418178778546244) (lf 3522847) (lf 3522847))) (node (node (lf 10182728842672787832836) (lf 13087211632) (lf 1062964968028782628) (lf 10182728842672787832836)) (node (lf 99740291233317385788735498) (lf 9298122869240100470812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930661) (lf 1008923972329013334) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359055) (lf 1099008059235991647) (lf 3359055) (lf 3359055))) (node (node (lf 10537353364) (lf 112155286749200) (lf 891810589734125618) (lf 10537353364)) (node (lf 12470512453668770955282) (lf 117655797940268) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023543) (lf 945832893937762316) (lf 2023543) (lf 2023543)) (node (lf 3195253) (lf 945864778902454280) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1409392645) (lf 89620667088924) (lf 8707836057283482812428) (lf 1409392645)) (node (lf 29140480991253) (lf 8053489688) (lf 115455700992082) (lf 29140480991253)) (node (lf 53332555817037) (lf 112157702848564) (lf 53332555817037) (lf 53332555817037)) (node (lf 3162371) (lf 1004410480452206634) (lf 3162371) (lf 3162371))) (node (node (lf 85771370446980) (lf 123158389325878) (lf 1098959680724336660) (lf 85771370446980)) (node (lf 47834058006599) (lf 900805692213280796) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 927851481917931592) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 1004421477447696454) (lf 3326251) (lf 3326251))) (node (node (lf 14429642899) (lf 8053260304) (lf 107756703416358) (lf 14429642899)) (node (lf 51132458688525) (lf 113254932529196) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554371768524) (lf 122608700391487) (lf 138554371768524) (lf 138554371768524)) (node (lf 3178841) (lf 882786895388639240) (lf 3178841) (lf 3178841))) (node (node (lf 1269903) (lf 112158239719440) (lf 891820483057057852) (lf 1269903)) (node (lf 16443449493) (lf 119852807651374) (lf 16443449493) (lf 16443449493)) (node (lf 113643749955258445950943320) (lf 765693306889125908) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 3391869) (lf 129749620686856) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4764917767) (lf 10939170860) (lf 1062930883167944724) (lf 4764917767)) (node (lf 33539064487979) (lf 102262634922008) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 1135030259721961524) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 122607492366386) (lf 3326217) (lf 3326217))) (node (node (lf 113259295359110) (lf 963880284506996808) (lf 882803388063301668) (lf 113259295359110)) (node (lf 127008023044231) (lf 1134992876326256668) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 1135017065582624840) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 122609103339594) (lf 3359035) (lf 3359035))) (node (node (lf 6107144219) (lf 3490021392) (lf 1062942977796046890) (lf 6107144219)) (node (lf 15906480269) (lf 109955995058220) (lf 15906480269) (lf 15906480269)) (node (lf 1657395039200723048) (lf 107758515421192) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3408225) (lf 129749620129800) (lf 3408225) (lf 3408225))) (node (node (lf 29140078338053) (lf 8053981200) (lf 118754235842620) (lf 29140078338053)) (node (lf 103367511432038939215151126) (lf 102262098051118) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 1004421474092253204) (lf 16980599003) (lf 16980599003)) (node (lf 10939170832) (lf 945832893064970252) (lf 10939170832) (lf 10939170832)))) (node (node (node (lf 1812045835) (lf 138551552344108) (lf 8707664924895688933396) (lf 1812045835)) (node (lf 68723570860085) (lf 981897974504865816) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450662432) (lf 117655261069366) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3408153) (lf 122609640030268) (lf 3408153) (lf 3408153))) (node (node (lf 5570453523) (lf 113262784872526) (lf 909834881834975268) (lf 5570453523)) (node (lf 57730333745161) (lf 9298059818845317169180) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960523) (lf 1135019264605814860) (lf 7449960523) (lf 7449960523)) (node (lf 3211591) (lf 118754235899992) (lf 3211591) (lf 3211591))) (node (node (lf 33537051025421) (lf 117653515911184) (lf 1062942977796407338) (lf 33537051025421)) (node (lf 13893214409) (lf 109958679560236) (lf 13893214409) (lf 13893214409)) (node (lf 16577880243) (lf 666609717040283660) (lf 16577880243) (lf 16577880243)) (node (lf 3342697) (lf 107756703416328) (lf 3342697) (lf 3342697))) (node (node (lf 128655344099490) (lf 3490021400) (lf 909834883042984004) (lf 128655344099490)) (node (lf 53332287348761) (lf 113257214492718) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672658419804) (lf 122608700391460) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 4496654360) (lf 801717703512834060) (lf 4496654360) (lf 4496654360)))))) (node (node (node (node (node (lf 155653) (lf 13086605336) (lf 882782497342455820) (lf 155653)) (node (lf 24741897609229) (lf 113254932512792) (lf 9002956971651933814852) (lf 24741897609229)) (node (lf 53332287234073) (lf 117655797940270) (lf 53332287234073) (lf 53332287234073)) (node (lf 139105067245805) (lf 122609640030244) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5033385995) (lf 102265520603182) (lf 945837291111677972) (lf 5033385995)) (node (lf 68723570810925) (lf 981902372551442456) (lf 68723570810925) (lf 68723570810925)) (node (lf 876647) (lf 8043681238323460374586) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 6980100156) (lf 3375389) (lf 3375389))) (node (node (lf 14161191059) (lf 1008926176385433690) (lf 1098986069003108388) (lf 14161191059)) (node (lf 14564270279) (lf 918820093407363100) (lf 14564270279) (lf 14564270279)) (node (lf 15906726091) (lf 9298122896727891165262) (lf 15906726091) (lf 15906726091)) (node (lf 3375433) (lf 1099000919121363032) (lf 3375433) (lf 3375433))) (node (node (lf 51131384569877) (lf 3624304656) (lf 97863514685490) (lf 51131384569877)) (node (lf 123159128408264) (lf 1008918473160097836) (lf 123159128408264) (lf 123159128408264)) (node (lf 2007157) (lf 765688908842614796) (lf 2007157) (lf 2007157)) (node (lf 3342701) (lf 6174507016) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1204363) (lf 7516741656) (lf 891789699013197836) (lf 1204363)) (node (lf 63225610018867) (lf 7516569624) (lf 1098987168515031110) (lf 63225610018867)) (node (lf 50033349713947) (lf 102262634922036) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056439) (lf 122608834625574) (lf 2056439) (lf 2056439))) (node (node (lf 42334217674763) (lf 119857706909748) (lf 909808494763917332) (lf 42334217674763)) (node (lf 11953940561512800755778) (lf 85765396987932) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892515) (lf 1135009369001164858) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 107759119622212) (lf 3309861) (lf 3309861))) (node (node (lf 10537312403) (lf 3087204368) (lf 6980075556) (lf 10537312403)) (node (lf 129207314800843) (lf 1008892085954936860) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792233005) (lf 1008926171352268890) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162451) (lf 801717702841434120) (lf 3162451) (lf 3162451))) (node (node (lf 270351) (lf 1008908577555300368) (lf 945853784457363506) (lf 270351)) (node (lf 14698569875) (lf 123152819290156) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 122604942491660) (lf 7986798647) (lf 7986798647)) (node (lf 3277175) (lf 1098987168514752520) (lf 3277175) (lf 3277175)))) (node (node (node (lf 4630814725) (lf 927848736091652124) (lf 81366410887188) (lf 4630814725)) (node (lf 64325524299797) (lf 117653515976728) (lf 1098997064119681112) (lf 64325524299797)) (node (lf 68725718605853) (lf 113257214492724) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 945849386612178986) (lf 3285391) (lf 3285391))) (node (node (lf 112160656171140) (lf 900822190994817082) (lf 129749620146212) (lf 112160656171140)) (node (lf 98530627489893313900199942) (lf 85769960407068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 963880279473832008) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 1062958370959122502) (lf 3457327) (lf 3457327))) (node (node (lf 18143619751945) (lf 837755296490422288) (lf 1098986069003108390) (lf 18143619751945)) (node (lf 59929625468941) (lf 138546786975788) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449960527) (lf 134155384815679) (lf 7449960527) (lf 7449960527)) (node (lf 3359067) (lf 1098959680723648520) (lf 3359067) (lf 3359067))) (node (node (lf 2214830097) (lf 113257751363600) (lf 107759119401020) (lf 2214830097)) (node (lf 1098997070428668052) (lf 109955995058222) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13872528070710125199448) (lf 81370236289044) (lf 13872528070710125199448) (lf 13872528070710125199448)) (node (lf 3539325) (lf 7231790286609372577804) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13745036271623) (lf 107214866432044) (lf 765693304540315668) (lf 13745036271623)) (node (lf 94905178124558541550600218) (lf 1008916274136809496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 963880277192015926) (lf 1843423) (lf 1843423)) (node (lf 3375377) (lf 122607492628530) (lf 3375377) (lf 3375377))) (node (node (lf 1224996691971784716) (lf 109958679560259) (lf 1098976173398310948) (lf 1224996691971784716)) (node (lf 8486466157489704943750) (lf 7379535384781250838556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755017) (lf 8265105227498765598796) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178813) (lf 1004421478253002834) (lf 3178813) (lf 3178813))) (node (node (lf 12550643867) (lf 117653515894800) (lf 891806191687614506) (lf 12550643867)) (node (lf 43435743043599) (lf 7516635180) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896979) (lf 115455096930312) (lf 7986896979) (lf 7986896979)) (node (lf 3539297) (lf 891806189405683720) (lf 3539297) (lf 3539297))) (node (node (lf 88255274414894044026257412) (lf 85765396856856) (lf 134148203970620) (lf 88255274414894044026257412)) (node (lf 119311441649815) (lf 963880277192015918) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250171) (lf 1062930883168428052) (lf 16846250171) (lf 16846250171)) (node (lf 117660831105040) (lf 1098955282677268492) (lf 117660831105040) (lf 117660831105040))))) (node (node (node (node (lf 155655) (lf 102265520603160) (lf 76971988451340) (lf 155655)) (node (lf 59926403964941) (lf 7516553240) (lf 9002983993249698086980) (lf 59926403964941)) (node (lf 12691792317210438467608) (lf 123153356161070) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980590828) (lf 14966030372) (lf 16980590828) (lf 16980590828))) (node (node (lf 11476770955) (lf 117660831105070) (lf 1062930883168141332) (lf 11476770955)) (node (lf 516155) (lf 1135024762163740696) (lf 516155) (lf 516155)) (node (lf 942187) (lf 9298059835337991585850) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 129757338239036) (lf 3490077) (lf 3490077))) (node (node (lf 14161240211) (lf 119859854639194) (lf 1098987168514752548) (lf 14161240211)) (node (lf 50033081294923) (lf 8265069172313467502620) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 1008919574282502222) (lf 16846250187) (lf 16846250187)) (node (lf 3195211) (lf 129757338239068) (lf 3195211) (lf 3195211))) (node (node (lf 85837127663781805736280084) (lf 113254932578320) (lf 7969876243231931924530) (lf 85837127663781805736280084)) (node (lf 15034056904) (lf 963883575726948396) (lf 15034056904) (lf 15034056904)) (node (lf 13724936103172250681444) (lf 76972189777932) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3441009) (lf 891820483057057800) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597587) (lf 138549404860440) (lf 909804096717406220) (lf 1597587)) (node (lf 102266595197074) (lf 109955995041816) (lf 8707836091368343273546) (lf 102266595197074)) (node (lf 138003407855771) (lf 981894675969933364) (lf 138003407855771) (lf 138003407855771)) (node (lf 137455464202462) (lf 122610042732582) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 42334217707533) (lf 138546787024931) (lf 7969939277134040809492) (lf 42334217707533)) (node (lf 11953940561512599404548) (lf 1008892084880769052) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990851) (lf 8265060189303468556360) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 1098986069003329604) (lf 3227943) (lf 3227943))) (node (node (lf 1677910035) (lf 109955994812432) (lf 134148204068900) (lf 1677910035)) (node (lf 8634058123378647646346) (lf 1134992876326748188) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104127639757) (lf 1135030259722092640) (lf 139104127639757) (lf 139104127639757)) (node (lf 3293523) (lf 972854491231649800) (lf 3293523) (lf 3293523))) (node (node (lf 221199) (lf 963880277192015888) (lf 8707836078174203740210) (lf 221199)) (node (lf 16443449555) (lf 138546787516460) (lf 16443449555) (lf 16443449555)) (node (lf 16577781975) (lf 1062972117002059788) (lf 16577781975) (lf 16577781975)) (node (lf 3449251) (lf 115455700910088) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 89620667564060) (lf 882786895388770324) (lf 1105927)) (node (lf 11363716796102272647188) (lf 900822184887795736) (lf 1099008059235991656) (lf 11363716796102272647188)) (node (lf 68725718491165) (lf 117655261069364) (lf 68725718491165) (lf 68725718491165)) (node (lf 3350935) (lf 93465468461098) (lf 3350935) (lf 3350935))) (node (node (lf 3154255887) (lf 1008913531397734458) (lf 909820588183601188) (lf 3154255887)) (node (lf 118211393167559) (lf 900805692213329948) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 981894677983346760) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 945866978798223434) (lf 3391797) (lf 3391797))) (node (node (lf 84628054144109948558278664) (lf 963856087935844368) (lf 801734198334734378) (lf 84628054144109948558278664)) (node (lf 15906480331) (lf 113254932578348) (lf 15906480331) (lf 15906480331)) (node (lf 16040911055) (lf 122605478772744) (lf 16040911055) (lf 16040911055)) (node (lf 3539291) (lf 4026826760) (lf 3539291) (lf 3539291))) (node (node (lf 6509830161) (lf 117655797940240) (lf 1062958370958917692) (lf 6509830161)) (node (lf 48934106587207) (lf 123151745204270) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 891794096455729172) (lf 8389615675) (lf 8389615675)) (node (lf 3473791) (lf 76968364376076) (lf 3473791) (lf 3473791)))) (node (node (node (lf 40133315338245) (lf 123156241842220) (lf 9002776801278559600660) (lf 40133315338245)) (node (lf 102816283967642) (lf 963882476215304216) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843297) (lf 963882476215304246) (lf 1843297) (lf 1843297)) (node (lf 3522833) (lf 1098976173398417458) (lf 3522833) (lf 3522833))) (node (node (lf 1543675923) (lf 109964249989192) (lf 115454224334884) (lf 1543675923)) (node (lf 40136939708425) (lf 7527172387765978988572) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820872) (lf 981896876469731404) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178821) (lf 122609640210514) (lf 3178821) (lf 3178821))) (node (node (lf 12550627467) (lf 8053424144) (lf 945849387216158762) (lf 12550627467)) (node (lf 16040714443) (lf 1008908577555300396) (lf 16040714443) (lf 16040714443)) (node (lf 7718199347) (lf 6376095752) (lf 7718199347) (lf 7718199347)) (node (lf 3260771) (lf 882803388063301640) (lf 3260771) (lf 3260771))) (node (node (lf 1400875) (lf 963856087935844376) (lf 7453376426261984362564) (lf 1400875)) (node (lf 8191327264458147414166) (lf 1135017065582231598) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732084829) (lf 14965588004) (lf 68727732084829) (lf 68727732084829)) (node (lf 10939662352) (lf 765688906493804556) (lf 10939662352) (lf 10939662352))))) (node (node (node (node (lf 1106053) (lf 112163272884248) (lf 7305793435686459179020) (lf 1106053)) (node (lf 59927477723149) (lf 3624255512) (lf 1098986069003403332) (lf 59927477723149)) (node (lf 15101272265) (lf 138546787581998) (lf 15101272265) (lf 15101272265)) (node (lf 1056863) (lf 129757338239012) (lf 1056863) (lf 1056863))) (node (node (lf 11476885643) (lf 10939727918) (lf 7969876226739257507860) (lf 11476885643)) (node (lf 581699) (lf 1135026961187029016) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 9298077849736501100602) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 909834883244310596) (lf 3440927) (lf 3440927))) (node (node (lf 29138736029715) (lf 123158389522528) (lf 1062960569982205988) (lf 29138736029715)) (node (lf 99739700883462732043010058) (lf 8265105201110486532124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 981902374027870294) (lf 1941613) (lf 1941613)) (node (lf 3342667) (lf 129757338239080) (lf 3342667) (lf 3342667))) (node (node (lf 86322065875085) (lf 7516618768) (lf 9002893911361545863218) (lf 86322065875085)) (node (lf 12470512453668972421186) (lf 981902372551442476) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549875) (lf 891789698409218060) (lf 16980549875) (lf 16980549875)) (node (lf 3539313) (lf 1062957271447273480) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1409359877) (lf 107212853067804) (lf 945832894541742092) (lf 1409359877)) (node (lf 33538661834789) (lf 119852807651352) (lf 1098989367538286666) (lf 33538661834789)) (node (lf 1126021967331868826) (lf 1135017065582231604) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658034801) (lf 134155384815654) (lf 8658034801) (lf 8658034801))) (node (node (lf 81000834017453136196747268) (lf 102265520603190) (lf 81370840530964) (lf 81000834017453136196747268)) (node (lf 15369609413) (lf 85765397004316) (lf 15369609413) (lf 15369609413)) (node (lf 7315726437) (lf 7896134315027861192776) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 945864779774967878) (lf 3195179) (lf 3195179))) (node (node (lf 3691175955) (lf 119852807421968) (lf 97860561813542) (lf 3691175955)) (node (lf 59928551710789) (lf 102258474074156) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307833233612) (lf 122605479125012) (lf 130307833233612) (lf 130307833233612)) (node (lf 3473751) (lf 81366276538376) (lf 3473751) (lf 3473751))) (node (node (lf 778255) (lf 963882476215304208) (lf 1062947375842918450) (lf 778255)) (node (lf 16443400341) (lf 112155286732846) (lf 16443400341) (lf 16443400341)) (node (lf 70926621122665) (lf 122605478903828) (lf 70926621122665) (lf 70926621122665)) (node (lf 3187075) (lf 1098997064119549960) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 4496670764) (lf 972858889278357524) (lf 4764803079)) (node (lf 11437512784544503578646) (lf 981886979388424216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105181121531399715726917660) (lf 1135026961187029044) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3211529) (lf 1098971775352168490) (lf 3211529) (lf 3211529))) (node (node (lf 5301985295) (lf 107214866939962) (lf 93465468026916) (lf 5301985295)) (node (lf 118210990497927) (lf 1008892084880834588) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 9298167929425630068808) (lf 7986815079) (lf 7986815079)) (node (lf 3473719) (lf 111057050501194) (lf 3473719) (lf 3473719))) (node (node (lf 1269787) (lf 85769960259600) (lf 972870983906459690) (lf 1269787)) (node (lf 130305886871693) (lf 8053489708) (lf 130305886871693) (lf 130305886871693)) (node (lf 13577380161132323242088) (lf 97862910623752) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342685) (lf 118753161674760) (lf 3342685) (lf 3342685))) (node (node (lf 417827) (lf 123152819290128) (lf 1098989367538040892) (lf 417827)) (node (lf 65426781003847) (lf 918836583665713198) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255135803) (lf 945837291984273428) (lf 8255135803) (lf 8255135803)) (node (lf 107212852920336) (lf 882782497342259212) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 9740205143286557491204) (lf 10939727916) (lf 7969795161945964691476) (lf 9740205143286557491204)) (node (lf 1126002723126591642) (lf 112158239719448) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600517664) (lf 963883575726948406) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293461) (lf 122608700391484) (lf 3293461) (lf 3293461))) (node (node (lf 5570224147) (lf 1008919577168183374) (lf 129749620326436) (lf 5570224147)) (node (lf 57730333745221) (lf 8265042150715703230492) (lf 57730333745221) (lf 57730333745221)) (node (lf 8255283307) (lf 1008918474770874444) (lf 8255283307) (lf 8255283307)) (node (lf 3293509) (lf 1099000918718709842) (lf 3293509) (lf 3293509))) (node (node (lf 1286173) (lf 109955994992656) (lf 93465468436522) (lf 1286173)) (node (lf 16040714383) (lf 963880277192015916) (lf 16040714383) (lf 16040714383)) (node (lf 16443662547) (lf 129749620613128) (lf 16443662547) (lf 16443662547)) (node (lf 3211625) (lf 97863514603528) (lf 3211625) (lf 3211625))) (node (node (lf 90068884532266470469812234) (lf 85769960259608) (lf 8707755023276515573828) (lf 90068884532266470469812234)) (node (lf 1777753) (lf 112158239719470) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 122607492284452) (lf 68727329366077) (lf 68727329366077)) (node (lf 138549404860432) (lf 765688908641288204) (lf 138549404860432) (lf 138549404860432))))) (node (node (node (node (lf 1597573) (lf 119859854393368) (lf 882782498953134092) (lf 1597573)) (node (lf 11142328850567594819598) (lf 113254932529176) (lf 972886378143219782) (lf 11142328850567594819598)) (node (lf 67626206978131) (lf 7516635188) (lf 67626206978131) (lf 67626206978131)) (node (lf 974959) (lf 122607492284454) (lf 974959) (lf 974959))) (node (node (lf 1155085) (lf 10939187252) (lf 9002893894868871446548) (lf 1155085)) (node (lf 1630403) (lf 8053981208) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 981886980865081402) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 972885278027612228) (lf 3178789) (lf 3178789))) (node (node (lf 10182836931263069331474) (lf 138549404860528) (lf 118753430536228) (lf 10182836931263069331474)) (node (lf 120410416455883) (lf 8265123215508996046876) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722662957) (lf 9298167937122211463254) (lf 62129722662957) (lf 62129722662957)) (node (lf 3440975) (lf 1099008066416705644) (lf 3440975) (lf 3440975))) (node (node (lf 10537353356) (lf 123151745204240) (lf 9002902918560800620594) (lf 10537353356)) (node (lf 14698602707) (lf 1135024762163740716) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 1004418175020449804) (lf 8121147495) (lf 8121147495)) (node (lf 3277173) (lf 972886377069330440) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2483134469) (lf 837759151358033948) (lf 76972794019852) (lf 2483134469)) (node (lf 64324987412517) (lf 138546787024920) (lf 118754235875416) (lf 64324987412517)) (node (lf 68725987057755) (lf 112158239719476) (lf 68725987057755) (lf 68725987057755)) (node (lf 3187075) (lf 891806191083634730) (lf 3187075) (lf 3187075))) (node (node (lf 918820095354028164) (lf 10939662390) (lf 9003074038853966594068) (lf 918820095354028164)) (node (lf 56630687899719) (lf 918820090991198236) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852630117) (lf 927851482454802504) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 108858027245638) (lf 3391789) (lf 3391789))) (node (node (lf 14429642887) (lf 138546786795536) (lf 6174507046) (lf 14429642887)) (node (lf 59928551710733) (lf 117653515911212) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211051) (lf 122609103093823) (lf 7584211051) (lf 7584211051)) (node (lf 3211609) (lf 891794094777597960) (lf 3211609) (lf 3211609))) (node (node (lf 1826971) (lf 1135019264605519888) (lf 909834881834975292) (lf 1826971)) (node (lf 16443285653) (lf 123151745187886) (lf 16443285653) (lf 16443285653)) (node (lf 13872528070710259515496) (lf 1004396185324437524) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3416479) (lf 134148204068872) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 4496719916) (lf 1098959680723779604) (lf 4765048839)) (node (lf 32439015923739) (lf 1135009369000722456) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 8053981236) (lf 794719) (lf 794719)) (node (lf 3178765) (lf 882803389875388466) (lf 3178765) (lf 3178765))) (node (node (lf 9346855575561) (lf 981894683016511560) (lf 909824986230177828) (lf 9346855575561)) (node (lf 8486466157489772093634) (lf 900805692213346332) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911047) (lf 7896134317226884448332) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 1062960569982378058) (lf 3391803) (lf 3391803))) (node (node (lf 3959644179) (lf 3624239120) (lf 1098971775351881770) (lf 3959644179)) (node (lf 130305886822541) (lf 112155286749228) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657395039200706664) (lf 122608700391432) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3440993) (lf 134148203511816) (lf 3440993) (lf 3440993))) (node (node (lf 55528894341157) (lf 138546787516432) (lf 1062968266563715132) (lf 55528894341157)) (node (lf 103367511432038939215052822) (lf 102262634922030) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 81370236551188) (lf 16980598971) (lf 16980598971)) (node (lf 13086654480) (lf 972854491231846412) (lf 13086654480) (lf 13086654480)))) (node (node (node (lf 2885787659) (lf 10939170862) (lf 9002812830075578630164) (lf 2885787659)) (node (lf 33539064438813) (lf 1008919572671741976) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101313240) (lf 1135024762163740726) (lf 15101313240) (lf 15101313240)) (node (lf 3424537) (lf 122610042732604) (lf 3424537) (lf 3424537))) (node (node (lf 82814444134824463330082835) (lf 981902379597906006) (lf 972885277557686308) (lf 82814444134824463330082835)) (node (lf 12101532535098123534344) (lf 7600977378459460927516) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8255266891) (lf 1135019264605880396) (lf 8255266891) (lf 8255266891)) (node (lf 3227975) (lf 122610042863704) (lf 3227975) (lf 3227975))) (node (node (lf 51129505521685) (lf 123151745138704) (lf 882803388063383602) (lf 51129505521685)) (node (lf 15101190349) (lf 109959216431148) (lf 15101190349) (lf 15101190349)) (node (lf 16846315731) (lf 1004384090159480844) (lf 16846315731) (lf 16846315731)) (node (lf 3178861) (lf 108856349261832) (lf 3178861) (lf 3178861))) (node (node (lf 128654337392778) (lf 3624239128) (lf 909834883848290372) (lf 128654337392778)) (node (lf 66526426882121) (lf 113257751363630) (lf 66526426882121) (lf 66526426882121)) (node (lf 114852675792889672658419772) (lf 108858027065380) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 13086588952) (lf 7231925394598193938444) (lf 13086588952) (lf 13086588952)))))) (node (node (node (node (node (lf 286725) (lf 10939170840) (lf 909804095509331980) (lf 286725)) (node (lf 59926403964965) (lf 117653515894808) (lf 972885277826285636) (lf 59926403964965)) (node (lf 66526963769369) (lf 119854284357678) (lf 66526963769369) (lf 66526963769369)) (node (lf 139105000128748) (lf 118753631862820) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 5033517067) (lf 107214866432046) (lf 972858889278554132) (lf 5033517067)) (node (lf 68723570810909) (lf 1008923970718318616) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 8265042167208377647162) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 14966128700) (lf 3391773) (lf 3391773))) (node (node (lf 12013723795) (lf 119857707090010) (lf 972886377069330468) (lf 12013723795)) (node (lf 14564270277) (lf 918820093944234012) (lf 14564270277) (lf 14564270277)) (node (lf 15906726059) (lf 8265123242996786741326) (lf 15906726059) (lf 15906726059)) (node (lf 3424585) (lf 6980100188) (lf 3424585) (lf 3424585))) (node (node (lf 51131384569869) (lf 102258474123280) (lf 1062947375842558002) (lf 51131384569869)) (node (lf 13826097352) (lf 112157702848556) (lf 13826097352) (lf 13826097352)) (node (lf 68727597867123) (lf 1004396184787566604) (lf 68727597867123) (lf 68727597867123)) (node (lf 3285391) (lf 6979813384) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 13087146008) (lf 8707754992490189996044) (lf 1335435)) (node (lf 63225878437907) (lf 8053440536) (lf 945866979402203210) (lf 63225878437907)) (node (lf 104576584825608357357961242) (lf 1135009369000722484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 122609103093798) (lf 2056431) (lf 2056431))) (node (node (lf 15944059559941) (lf 123158389325876) (lf 909808495569223700) (lf 15944059559941)) (node (lf 11953832472922519257092) (lf 85765531205660) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990891) (lf 7600977402648716738632) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 122608700686404) (lf 3326245) (lf 3326245))) (node (node (lf 10537312389) (lf 3489857552) (lf 129749620588580) (lf 10537312389)) (node (lf 8634058124478226456770) (lf 1008892086491807772) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630630988) (lf 1135026961187209306) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195219) (lf 76969840574472) (lf 3195219) (lf 3195219))) (node (node (lf 516129) (lf 102262098051088) (lf 9002956961756329164850) (lf 516129)) (node (lf 133605361344659) (lf 123153356161068) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986667575) (lf 76972794044428) (lf 7986667575) (lf 7986667575)) (node (lf 3375481) (lf 972888576092618760) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000375941) (lf 981870486713819164) (lf 765693303332306964) (lf 10000375941)) (node (lf 64324987297813) (lf 123151745204248) (lf 129749620686940) (lf 64324987297813)) (node (lf 68725987057741) (lf 113257751363636) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293443) (lf 1004418177033715754) (lf 3293443) (lf 3293443))) (node (node (lf 1171471) (lf 900827140340645946) (lf 801734195516096548) (lf 1171471)) (node (lf 98531217785703672605851654) (lf 1134992876326207516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 9298122893429356281928) (lf 6778560549) (lf 6778560549)) (node (lf 3522863) (lf 1062972120894373958) (lf 3522863) (lf 3522863))) (node (node (lf 48929945329673) (lf 900805692213133328) (lf 801734196187250730) (lf 48929945329673)) (node (lf 12249124504285601153036) (lf 3624304684) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449927727) (lf 76972189384712) (lf 7449927727) (lf 7449927727)) (node (lf 3391835) (lf 2550431752) (lf 3391835) (lf 3391835))) (node (node (lf 6509830173) (lf 1135020364117164048) (lf 1062957271447273532) (lf 6509830173)) (node (lf 134154513055892) (lf 112155286749230) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056315) (lf 122605479100436) (lf 2056315) (lf 2056315)) (node (lf 3359103) (lf 7748299120674179547148) (lf 3359103) (lf 3359103)))) (node (node (node (lf 40133315338247) (lf 113262784528428) (lf 7231889370199221420052) (lf 40133315338247)) (node (lf 102816351084699) (lf 109958679560216) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 1008916274136809526) (lf 1827035) (lf 1827035)) (node (lf 3440913) (lf 97863514972210) (lf 3440913) (lf 3440913))) (node (node (lf 1224996691971784712) (lf 109964249923656) (lf 107756703416356) (lf 1224996691971784712)) (node (lf 1646665) (lf 7527109337371195686940) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 963882478497087564) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277117) (lf 115455097012306) (lf 3277117) (lf 3277117))) (node (node (lf 14698127515) (lf 119852807585808) (lf 909820590197129258) (lf 14698127515)) (node (lf 12322920488879339945998) (lf 8053506092) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896947) (lf 122609640030216) (lf 7986896947) (lf 7986896947)) (node (lf 3162467) (lf 93465468026888) (lf 3162467) (lf 3162467))) (node (node (lf 10847144907794593103878) (lf 837755296490422296) (lf 129749620686908) (lf 10847144907794593103878)) (node (lf 135804116164807) (lf 1008916274136809518) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 1062972117538930708) (lf 16846119099) (lf 16846119099)) (node (lf 119857706909712) (lf 765688905285812236) (lf 119857706909712) (lf 119857706909712))))) (node (node (node (node (lf 155659) (lf 107214866432024) (lf 76972793757708) (lf 155659)) (node (lf 33538124849165) (lf 8053424152) (lf 107759119597636) (lf 33538124849165)) (node (lf 15101272279) (lf 1135030259721961518) (lf 15101272279) (lf 15101272279)) (node (lf 16980541676) (lf 6980100132) (lf 16980541676) (lf 16980541676))) (node (node (lf 13624254603) (lf 119857706909742) (lf 1098959680723976212) (lf 13624254603)) (node (lf 516151) (lf 1008926169741606936) (lf 516151) (lf 516151)) (node (lf 876579) (lf 8265060181606887161914) (lf 876579) (lf 876579)) (node (lf 3522845) (lf 134148203995196) (lf 3522845) (lf 3522845))) (node (node (lf 14161436819) (lf 1135026963804553306) (lf 972888576092618788) (lf 14161436819)) (node (lf 50032947060747) (lf 927827292662120476) (lf 50032947060747) (lf 50032947060747)) (node (lf 16846250155) (lf 9298167932724164952142) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 134148203995228) (lf 3244363) (lf 3244363))) (node (node (lf 85837127663781805736280076) (lf 117653515960336) (lf 882803389674061874) (lf 85837127663781805736280076)) (node (lf 1728595) (lf 1008919572671741996) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316468) (lf 122604942229516) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3457393) (lf 972885277557686280) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7158066364012550996100) (lf 89620667007004) (lf 909804097522712588) (lf 7158066364012550996100)) (node (lf 133053390676130) (lf 112155286732824) (lf 9002983996548232970314) (lf 133053390676130)) (node (lf 138003407790235) (lf 1008916274136809524) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067577) (lf 14966030374) (lf 8658067577) (lf 8658067577))) (node (node (lf 42334217805837) (lf 138549404860468) (lf 9002956945263654748180) (lf 42334217805837)) (node (lf 13758963909) (lf 85769423519772) (lf 13758963909) (lf 13758963909)) (node (lf 1990819) (lf 918844282663174216) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 1099000917779185732) (lf 3309863) (lf 3309863))) (node (node (lf 1677910023) (lf 112155286503440) (lf 1099008059235991588) (lf 1677910023)) (node (lf 8634058124478159274122) (lf 1134992876326813724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127590605) (lf 1135030259722158176) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342675) (lf 76971988058120) (lf 3342675) (lf 3342675))) (node (node (lf 778267) (lf 109958679560208) (lf 9002983983354093436978) (lf 778267)) (node (lf 14564352149) (lf 138546787581996) (lf 14564352149) (lf 14564352149)) (node (lf 135805928259798) (lf 1098955282677751820) (lf 135805928259798) (lf 135805928259798)) (node (lf 3473785) (lf 118753430536200) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1006706695) (lf 89620667629596) (lf 891794094777729044) (lf 1006706695)) (node (lf 11363716799950764670996) (lf 918836583665713176) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12839492374438441861196) (lf 1135024762163740724) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3482023) (lf 122606955855914) (lf 3482023) (lf 3482023))) (node (node (lf 5301739535) (lf 102265521045562) (lf 945849385739436068) (lf 5301739535)) (node (lf 127007486189767) (lf 918820090991247388) (lf 127007486189767) (lf 127007486189767)) (node (lf 134156258156740) (lf 9298140907827865796680) (lf 134156258156740) (lf 134156258156740)) (node (lf 3359031) (lf 1004418179181199434) (lf 3359031) (lf 3359031))) (node (node (lf 10330573015638421454868) (lf 981870486713761808) (lf 9002812842170206535722) (lf 10330573015638421454868)) (node (lf 13758980237) (lf 117653515960364) (lf 13758980237) (lf 13758980237)) (node (lf 131407344877774) (lf 6375637000) (lf 131407344877774) (lf 131407344877774)) (node (lf 3178845) (lf 107756703219720) (lf 3178845) (lf 3178845))) (node (node (lf 303139) (lf 1135024762163740688) (lf 111056849027132) (lf 303139)) (node (lf 65426915254355) (lf 7516635182) (lf 65426915254355) (lf 65426915254355)) (node (lf 8255332443) (lf 1004411578487455764) (lf 8255332443) (lf 8255332443)) (node (lf 3506559) (lf 765688905285795852) (lf 3506559) (lf 3506559)))) (node (node (node (lf 40133852274697) (lf 123158389325868) (lf 801722101559345172) (lf 40133852274697)) (node (lf 137451504287914) (lf 981896874993221656) (lf 137451504287914) (lf 137451504287914)) (node (lf 70925010313305) (lf 1008918473160097846) (lf 70925010313305) (lf 70925010313305)) (node (lf 3522835) (lf 1098976173398679602) (lf 3522835) (lf 3522835))) (node (node (lf 1812111379) (lf 963882483530252364) (lf 118753161871396) (lf 1812111379)) (node (lf 57730333745223) (lf 7600959364060951412764) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 981896877006602316) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195205) (lf 1062964968028889170) (lf 3195205) (lf 3195205))) (node (node (lf 14698111115) (lf 138546786959376) (lf 9002956957358282653738) (lf 14698111115)) (node (lf 13893197967) (lf 102262634922028) (lf 13893197967) (lf 13893197967)) (node (lf 111830139851395719213236274) (lf 14966030344) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3309923) (lf 891810587452260360) (lf 3309923) (lf 3309923))) (node (node (lf 32438747504683) (lf 981870486713761816) (lf 7969885260326791331908) (lf 32438747504683)) (node (lf 9076798002144061571222) (lf 963882476215304238) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889558109) (lf 93464864047140) (lf 70926889558109) (lf 70926889558109)) (node (lf 13087146000) (lf 7231889365801174908940) (lf 13087146000) (lf 13087146000))))) (node (node (node (node (lf 1138821) (lf 113262784528408) (lf 7453367388276404027404) (lf 1138821)) (node (lf 11068532857727317475340) (lf 102258474074136) (lf 9003074065242245660740) (lf 11068532857727317475340)) (node (lf 123159866687688) (lf 112155286749236) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007735) (lf 134148203995172) (lf 1007735) (lf 1007735))) (node (node (lf 13624369291) (lf 13087211566) (lf 882786896999645204) (lf 13624369291)) (node (lf 614467) (lf 123152819290136) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 8265069188806141919290) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 1004413780731969604) (lf 3473695) (lf 3473695))) (node (node (lf 29139004497941) (lf 1135030264486920288) (lf 972892974139195428) (lf 29139004497941)) (node (lf 99740291179273090748661770) (lf 963856089681149980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930667) (lf 981902374564741206) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391821) (lf 134148204068959) (lf 3391821) (lf 3391821))) (node (node (lf 86321998758028) (lf 8053489680) (lf 7969885250431186681906) (lf 86321998758028)) (node (lf 12470404365078690807826) (lf 1008923970718318636) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549861) (lf 909804096918732812) (lf 16980549861) (lf 16980549861)) (node (lf 3424627) (lf 1098986069003108360) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483101701) (lf 89620667072540) (lf 972854491500707852) (lf 2483101701)) (node (lf 33538661834773) (lf 123151745187864) (lf 9003074068540780544074) (lf 33538661834773)) (node (lf 1126021967331803290) (lf 981896874993221684) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658034785) (lf 122606955495466) (lf 8658034785) (lf 8658034785))) (node (node (lf 112710479093899) (lf 109964249595958) (lf 1062930883168403476) (lf 112710479093899)) (node (lf 8412634141899923931268) (lf 85765531222044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 8043708267617806041160) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 1004418178912763974) (lf 3244331) (lf 3244331))) (node (node (lf 5838659603) (lf 123151744958480) (lf 882803388063301670) (lf 5838659603)) (node (lf 42336231399437) (lf 109955994992684) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371817676) (lf 14965792804) (lf 138554371817676) (lf 138554371817676)) (node (lf 3490135) (lf 801722100888010760) (lf 3490135) (lf 3490135))) (node (node (lf 86441664369572614215221262) (lf 1008918473160097808) (lf 1098976173398753330) (lf 86441664369572614215221262)) (node (lf 16443449541) (lf 113254932578350) (lf 16443449541) (lf 16443449541)) (node (lf 66528306077785) (lf 81370236108820) (lf 66528306077785) (lf 66528306077785)) (node (lf 3219847) (lf 6980075528) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 13086605356) (lf 81370034765844) (lf 2617368583)) (node (lf 11437512784544503480342) (lf 1008908577555300376) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12839492372788972978204) (lf 123152819290164) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3227913) (lf 1099000916034355242) (lf 3227913) (lf 3227913))) (node (node (lf 13892706443) (lf 1135009371618508858) (lf 1062942977795899428) (lf 13892706443)) (node (lf 127008023109831) (lf 85769423585308) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 109959216758856) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 122609103241290) (lf 3506487) (lf 3506487))) (node (node (lf 1946378259) (lf 1134992876326060048) (lf 93464662868010) (lf 1946378259)) (node (lf 15906480325) (lf 138546787024940) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792662171752) (lf 6375833608) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3318163) (lf 6174310408) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 123153356161040) (lf 115455700910140) (lf 1400995)) (node (lf 47834326425623) (lf 927843783054671918) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599027) (lf 1004418175557320724) (lf 16980599027) (lf 16980599027)) (node (lf 10939105296) (lf 891789696731217932) (lf 10939105296) (lf 10939105296)))) (node (node (node (lf 9740205143287027277828) (lf 13087211564) (lf 801722103706828820) (lf 9740205143287027277828)) (node (lf 33539064504365) (lf 1135019264605519896) (lf 33539064504365) (lf 33539064504365)) (node (lf 106390194929471084095537184) (lf 1008919572671742006) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326229) (lf 122609103093820) (lf 3326229) (lf 3326229))) (node (node (lf 3422773267) (lf 1008919579315667022) (lf 134148203708452) (lf 3422773267)) (node (lf 48933166948361) (lf 900805694897848348) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742795) (lf 9298167931624653324364) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 118753631895640) (lf 3342661) (lf 3342661))) (node (node (lf 15944730714125) (lf 112155286683664) (lf 1062942977796309034) (lf 15944730714125)) (node (lf 113813078204559) (lf 981894675969933356) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 134148203995144) (lf 16443662515) (lf 16443662515)) (node (lf 3260777) (lf 1062947375842476040) (lf 3260777) (lf 3260777))) (node (node (lf 90068884532267569981440010) (lf 1134992876326060056) (lf 9002902928456405270596) (lf 90068884532267569981440010)) (node (lf 53332287348809) (lf 1135019264605519918) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329235005) (lf 14965768228) (lf 68727329235005) (lf 68727329235005)) (node (lf 2953076760) (lf 765688909446594572) (lf 2953076760) (lf 2953076760))))) (node (node (node (node (lf 1138823) (lf 123158389325848) (lf 882782499758440460) (lf 1138823)) (node (lf 1466419) (lf 117653515911192) (lf 108858631225414) (lf 1466419)) (node (lf 51133398278171) (lf 8053506100) (lf 51133398278171) (lf 51133398278171)) (node (lf 974943) (lf 14965768230) (lf 974943) (lf 974943))) (node (node (lf 15944059559947) (lf 102265520603188) (lf 891794097059708948) (lf 15944059559947)) (node (lf 1663171) (lf 138546787516440) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1008908578629353530) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 1004421477313478724) (lf 3195173) (lf 3195173))) (node (node (lf 10182836929063844724740) (lf 138549404860536) (lf 118754235842596) (lf 10182836929063844724740)) (node (lf 129206509478091) (lf 981870488190664732) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930637) (lf 1135024762163953750) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457359) (lf 666609712007053320) (lf 3457359) (lf 3457359))) (node (node (lf 10537304204) (lf 7516635152) (lf 7969903264829696196658) (lf 10537304204)) (node (lf 16309215443) (lf 1008926169741606956) (lf 16309215443) (lf 16309215443)) (node (lf 8121147479) (lf 972854491702034444) (lf 8121147479) (lf 8121147479)) (node (lf 3309941) (lf 108857825738760) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4630618117) (lf 900805692213190684) (lf 1062926485121892364) (lf 4630618117)) (node (lf 64324987412501) (lf 109955995058200) (lf 1062968266563747928) (lf 64324987412501)) (node (lf 53332555816989) (lf 1135019264605519924) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195139) (lf 1004411579963850794) (lf 3195139) (lf 3195139))) (node (node (lf 112159649513604) (lf 13087146038) (lf 93461307244580) (lf 112159649513604)) (node (lf 47834057990151) (lf 927827290380156956) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 8043744296414825070664) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 122608834805830) (lf 3359023) (lf 3359023))) (node (node (lf 117657878806662) (lf 85764859985936) (lf 6979813414) (lf 117657878806662)) (node (lf 59929625468997) (lf 123151745138732) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211047) (lf 122609640030271) (lf 7584211047) (lf 7584211047)) (node (lf 3277145) (lf 909808493555515400) (lf 3277145) (lf 3277145))) (node (node (lf 1237135) (lf 963883575726948368) (lf 945863679390810172) (lf 1237135)) (node (lf 134154915823812) (lf 7516618798) (lf 134154915823812) (lf 134154915823812)) (node (lf 13872528070710259515480) (lf 801722103908155412) (lf 13872528070710259515480) (lf 13872528070710259515480)) (node (lf 3441021) (lf 666609713080860684) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13355835527) (lf 13086654508) (lf 801722100888158228) (lf 13355835527)) (node (lf 67623924883483) (lf 918844280247222296) (lf 67623924883483) (lf 67623924883483)) (node (lf 778331) (lf 138546787516468) (lf 778331) (lf 778331)) (node (lf 3244301) (lf 1004410480989077554) (lf 3244301) (lf 3244301))) (node (node (lf 18143082815497) (lf 1008916278633300040) (lf 972875381952888868) (lf 18143082815497)) (node (lf 7896134315035445444742) (lf 918820090991263772) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 8043708269816829296716) (lf 16577781959) (lf 16577781959)) (node (lf 3440955) (lf 1098989367538212938) (lf 3440955) (lf 3440955))) (node (node (lf 6107389979) (lf 109955994976272) (lf 7305793452179133595690) (lf 6107389979)) (node (lf 1062962225558880396) (lf 113254932594732) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1990771) (lf 108858027065352) (lf 1990771) (lf 1990771)) (node (lf 3473761) (lf 4026843144) (lf 3473761) (lf 3473761))) (node (node (lf 10773348927599370608674) (lf 138546787581968) (lf 1098997064119550012) (lf 10773348927599370608674)) (node (lf 119311441748167) (lf 1135009369000722478) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 122605479362580) (lf 16846315739) (lf 16846315739)) (node (lf 10939187216) (lf 76971988254732) (lf 10939187216) (lf 10939187216)))) (node (node (node (lf 5033271307) (lf 13086654510) (lf 882786895388966932) (lf 5033271307)) (node (lf 68723570860077) (lf 113257214492696) (lf 68723570860077) (lf 68723570860077)) (node (lf 843877) (lf 1008926169741606966) (lf 843877) (lf 843877)) (node (lf 3473689) (lf 6376095804) (lf 3473689) (lf 3473689))) (node (node (lf 10134659219) (lf 1008923977362178134) (lf 107758314094628) (lf 10134659219)) (node (lf 12101532535098123517960) (lf 7896125283639350624284) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7181262891) (lf 8265105228598277226574) (lf 7181262891) (lf 7181262891)) (node (lf 3260743) (lf 1062968266563772504) (lf 3260743) (lf 3260743))) (node (node (lf 51129505521677) (lf 7516569616) (lf 909824986230259762) (lf 51129505521677)) (node (lf 15101190345) (lf 1135017065582231596) (lf 15101190345) (lf 15101190345)) (node (lf 16846315699) (lf 76972189581324) (lf 16846315699) (lf 16846315699)) (node (lf 3244397) (lf 111055640952840) (lf 3244397) (lf 3244397))) (node (node (lf 1053944578863022218) (lf 102258474057752) (lf 8707773037675025088580) (lf 1053944578863022218)) (node (lf 48934106505241) (lf 1135020364117164078) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852675792889672658288700) (lf 111057050353700) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 3087294488) (lf 801717706465624076) (lf 3087294488) (lf 3087294488)))))))
set_option maxRecDepth 524288 in
private def p32285 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x446c96387358dee19de37486768d6f127c25085e88d5b118438d871f0f921e44332873501ca068c1ee4669839a18e422e85430522033412c87590ebe1f243c886910d7e1f1c334878f2606087407280e70ab2156c0f684d900a601f401984f9096a07d435c86b70eae1e8c323876b0d5a004c24981e9026a168c0db862302aa171c13953038a860a44066821aa60318c42e5851f088218042ac92ff8f761ef43c552fd8a8614842ac52fb88ba18e423c52bb897a00dc95d52f9897a17d429552f7853a11ac23482e4a5eb021c0f946c98f6a1b22979d2f30a42148c67b52f3970a147c5d452f1a5e213142609216a5e3440c25e9104a5df043c1d44255851e0952976c6550ddd4bae01c82a8a5d3023c19452e78f921afa972c45d08f2062c971c75b25c31ef434352dfa53e1c6a96ec5d90bae12c2062c43f17050306060801701894b6e047832aa5b306b407252d78bb6183296ac15b08514b4e047832ca5a3177c1d184348ec31d8c3b052cf8baa057c13152cd88ca11f2965c04b056d4b262c0810f04614ac624992b10a554b1e11f80f102414b1625d81e2a587136c02e82c8a583494c95fc073257b1a7c32ac7b70ca94aee0e78775848608440f246418dda0aaa080c6ef0c821dd408052b98efe1a8295bc7310f9219e295ac5f3068a14aa959c6f90dd90a9614982a4a5631df43da8766a55f073c01e821303c94ab627b8528a5570a4c15652a985524a9e29592a58de21dfe3d1877ea5370d4c05f528d848617d42c846b3a51a1aca94bc20724a5192637a864925231a9492946458c8a1e742c8463d83ea1acc31e86ed05591c2e385928d8f6a1bb2941c361070d49de0c180b4a4db1c2c3da869c83c300fc0e98205098e078288dc4c300860ab2886c0f302414426262824703c9441e14c856101e60e6a861c1210ce71a8c3c386729fb7012415b4fd78b861c3634087630f611bee14781310b42095c2e186cf0f921e9a358c5db08691aae04680ba87d30a7c1f446a989ee0ce429543e98a2202641954101890e13c207fc29b06b20c1c15b40c7811a07f2004c10101fe0702003c0c7019e01ac03680cd00121aac003803706b20a6c01a8031017e022c04783e90d520adc37d86b11b6a0c1c18085350a020de423e83888d630ef435846fb9c2a416c88a83bd076644bc87a860f224e446c21985f708362a52354c037006a12cc26584cd20b644bc1dc91210b6e1aa486243e986b20fa4895905907660a6c15b83011c22444c89291190a6a10cc20d850106f229ea1f4c4cb2255001e3558039006e00d40188dfb209a440c1ad80c5017e065400f80290382440437d8535093e129c28185010c5a00e401b90c3000e43e41f485ae8df700e401b84950966132488290c3007200dc00386a921f216dc87e830507ca0b8a358c5370a6a140c30546a989b24a6c27892970d511aae01c8037006600d401892771f7e3f547f1829b06ae132c15b83bd07720c047f28fdd1fae12dc2db84d725224a32004c0cd00da01ac0678fdb250600243558359006e00d401880bf011a023c823929520a21ac482246aba506002401b83590d551ad614d830106d60adc24b832a8d5700c405f808d011e0ef428a860f0d560ee418086fb13f249b495286b48df712d4385870d0c7a19043b987990df64a34884910d220e17cc2db9284a54b49b419c90f124ff082c869526da19a082c87546ab94be28042928a6a801300e401b8009000649fc198834f24da13dc18b870d0c821aac94d90c2a50700dc01a9059250600dc0188359077a02fc046808f0a2a183c896912521e6435488985f504160ce45c5528f80c200ba941c039006e4402930c1d924c149fe01c8037006202fc046808f21fe439c86590fb0672082c947927f0d6b002400192828d6312d4004800309b24a6c35486ab0c7a19043b986b50e1a13bc9478523062d193632686b0800f0024003800109b6079c16392a38d5e1c063ab87009fb7033403680cf006e00cc7e6927709b24a6c35486ab0d5e18f432086490ee61c9c380928d1fb54a86311855b0f8e4a7e3e48788a53b1ed438546f98c7a1be294dc007000213640f352998df24a5e3da87728e331e4438c529589f213dc86652938f6a1aca948c70109e219243bc528f800e000c27c81f28e571914395528d80120004945c4d7058d4a2627892878c821dd2942c4f1090e163293ec6410df53f6e01c8037006600d40188009000a3efc7ea8fd705360c0494282b707660ef41a58fdb1fbe3f947ec856124f94a1625984cd09e23f942db83b91fb94a0e27b8316a5031c3c3d18728a4ff1c4c35c527d88360e6a93dc6310ab549e63db86aaa4ef00dc0198fe08e27192438952758c6a16fa939c7b50d5149c63d186b6a4df1364278526d86b243ea935c0e924d31d7c933c7910cd114ee09d813d005d14de29d84970a6d19462ed81670869193e2a1863908be03340e684790eb21d7c328864f0e8a19a43c7842901ca0cf42ac5265820608c2931c2e306f60b92930c1030aee08c292fc1b90339497653a8cf507f6339a92dc16302ce0cb292cc3432379495e0dd819ca4ab4954808834123c549561a1833f20193e7617582f905ea3e72929c1cf03c149467fd8fd3047a404a153c293054d493e9279251006600dc7df5251a49e3cd401e8f1ea49f00d401d80411e41) (ReplayFast.packedGroup 6 0x5c42f384368aaf15743098556a6e71d6c3af87870f1e4dc630086190ab14dbe29785970c0d4db699f936ba5c6063a9b4c0cf06cd4d9e93380e6a6cb05640c740c3811e030a9b1c18f25c611e29b0c5db086d4d7e970867aa6bb4d5423d42fd85760bf29adc1ad04c94d6607380e9019e02ac623837d18794d5e23c93558ec21e4a963d2c701cd4d4e38d8664a6a3152410e534f831e03a49a6d2670d154d2e39586f2a693172c213534788ee4d1630093438f0e1d6a9a0d33f263b49a4073530b8dea1a5a984c6bb0d314c16099814ea5fb192c3ac526b839a02b49358478a5eb191c34b52d9a5b2063a975d26b267d4b960db876ea5ab03942ac92c78cda1e52962c4c326694b0616683f0a56b033c07352a98c66112c23b528d8f1e1562945c6e30ec94a160878581046544262ff84bd0c0119062618640a0630a4c95447d1896e4a12327c43b0c9d1f3e0e392e48f9b00dc96047cb8c624bf23e4c4c525191f1e25e92b488fb119423e47bd867a4c2a3ddc34326111ede01c90308f6b0a4498e42ad85260ab23d6c29325d51e9602193048f4713fc97a479d88be4b523c8c29525151d8e02091088eaf073c962474b80864b1a063c1d7018d1ad61a586b484370a4410d41f583a607d20fbc1d303ed07ce0e981f286370a5c18d447988ba11e2161c29505850b2614a82c884af0a3c12b41e983a207a20f3c1d103cd07ae0e881ea843b0a4410e4317852e0c5a129c28f04a50986146826083c7073c0f141df839e077a0f2c1cf03c908ae0ea822a85530a4c15446eb80860a9a1ccc29907310b1614a82c4858f0a5416342cb852a0b2a1cac29907290e5e14c83968853117c214436788c60d9a348c6eb0d2103f637580fc8dc71bac37146d98dd61b62363c6eb0d8d1a0e37586828cdb1bac33641b78ec606da346c7630d191c863b187208e131d8c3a5466b8ec619aa374c7630e111a063b1868080271ba400946a78dd21a9a331c6e90cc5196e374865a8c8f1d5c32347418eae1d02330c7570cc11cb63ab872c8f1f1e443c7471f8f221c7a362c7910d8915be3d6856e8e671eb439947078f5a1c1a3c3c7bd0f751d1e3de87468e2f1ef438b46dd8f7a1b72366c7bd0d991af63de86bc8ed71f243b5464b8f92192a3a2c7c90e891cc63e487308e371f2438d46db8f921b6a367c7c90d9d16a63c385a88f2f1e1c3ce47538f0e1d4a39fc7870e7d1b9e3c386e68ea31e8c3a8470f8f461c3a32fc7a30cbd1cf63db873c8d371ed434d463b8f6a18ea392c7b50e49188e3e686228ee31f44311476f8f9e188a3b6c7cb0c451dae3e386228b531e942d4456f8f2e15ba249c76d09251da63b584928ecf1da4249469b8ece124a34cc77109251a5e3b78492836f1a640db46958d2e06da348c69b036d19be34a81b68c971a440db40fd8cde03f2009c64b0025191e32380128c87190c009463f8c7e004a31dc63b00251a1e0e3845d08f21d6c3de868702b206343dd85cd0bfe1d643e486db047e098a3bac1cf097a1dd2131c28d04c509961468264884f117c21343d988c20f621edc46107b50f7623083dc86d3118c1b44315852e0c5218cc29706310c4e14b831287370a641cd447788ba11da239c45d08e511d622e8474a663075c998532d88ce4cb2358c4670d614cfe0e692faa60f13fc98352e9853e4ba2977c58125dd4b4e14f92d2a2370a4c88d52af89824aba967c28d259d4b6e14f92daa5870a5496152cb85364b2a7edc29b1fb54b4623392d081ff012407f437988d60de20fcc1d703f107f60eb81fc83f7075c0fd42b785360ada218c46708610cbe14f832e86530a7c1944327853e0c9a932c1d924c908b60ec822c8463076411843a985420ea2171c29d05c50fce23483f287e311a41f843ef88d20fba117c1d9045d08ce0ec82328403075c10042e5853a0b92170c29d05c10b7614e82dc85bf0a7416f432b853e0caa196c29f06590fae23483ea87db11a41f6443988ce10e221ac467086910ce2338432886f119c21b525b853e496a0ffc1d703fd4b260ec92c8a67b053c99dc75d0cfb1eb433e46938d2606da99cc04305554cde25085988e6f1d8c39b46d38f5a1b4a99ac58f26670aac3cfc6f50f3d4cc604881fca65f19d43cf532d82de1ac2155c293055511f620a847ca657176c3055329838e1d940c6868f8dd61a3a7a0c5dd04dd11ee22e847a9e5f1d743d5c7ad0f553c7e9948f2f030a061c78f4f2f9e82060479753299e723c9c0c18f84a64f0cd41a19032a64b189430353238526010c08f873505551aee37486ba8453075411453218bba09c2958c4f903a6082c958531f80ea4a7e3bc86598eae196235fd29f0d7d4c76066821ca6371774139531982ca06720ffc511013207fa98bc62f0b1617fa98ac4b909e148760e9807d03e94826184837105c926ae4d58aed01522dc28f7d21d24120bcc8f7463d841a18f2931d2630611487617c82ed24394c4e4eb80a9164d4c462048cc096332c645cd80a913994c3e20083fb07fe334a816c9f5127602a45075017a02e40b480e8335207d40b680b902d06664082818c2f909720aaa816c339202f40c4816833f202d4c3631885fea6170cec19b9210a61300fc156530783a6021c0fa42ad897e0ab231ec343097e13e414981d300fa00fc31e46f58eae1bd233ac7570ce94c1614983410306)) (q (ReplayFast.packedGroup 6 0x52160ac94838b9a098aa40c633087a11e262ec1cd18b951fe15783c6a8fb073423d42578b4e04e412b547b851207bc9db54798266167c1ed54778da61b7a3e2c44d0f8951d634d8640a8e70d6c29b5471898e0aaaa37d3430c051f1614087c4a8db1d743af87ab0f1e170c30e8554a8d71b643b24d21880e0fec69054698a821562a33c78f0d15518ea3192f317494dae9b58476a8cb04c42d08256a8c74bcc696852519e54c469888a9914ca0ff45435311a61e4c4468d5457974e2de42048a0aa8a7514ca2b5461880a100c4fa4ab3a8be2e8c21f8ab2a8bf10f42258aaaa8a71014a29545d8a42180a9d2c1cb2749516e21e89f6a8b3172c9c25457a8aa33142038a62a8ab0fe41fd8a68a8a7100c1fb8a8aa8a3167c2df4b61826204cc5b0544f8262510aa26c161032d47ee80b87bd23f60d0c919544b880e4972084c10d021207024f6c3f913d95126291851f175d511e223844908762c8aa22c19d2632058c10054438c6e072c20393a4a88305940e0543f82ca09ca5aac06f16a950ee0f7943aa87b1e7c2c6540182725002a1dc221228d50e60469436a7d34fa415454378a0e07f2a1ac16526414f8e2ea86c0a5b31dac9f1468d838a19ac34692d8a86302aca185433819e50c60e293bba77650be93480e498a718e40e68c52a7cb04e42d381b70dae09529cfd3e501c9054e0e2811700de4e7c0a9542d873a0fba97ec45d07f604cc97e847aa83350640b5822ca85713242cc542980a607a2a13c06f02a150669649419045d509608b81c30319508e0e393baa843172c300541f82a2507634086d68d131a240c9541ba8362c9c2268cf4a837112c2238b06a83315fc21a541786ce1c7e38f875ea82b08849675413820608b2a08c2550db21dc2a07c0cf019a2ff2a06c3a9078d502e0e48c52a70b18cc9c25409a68611e2191c323073a501e3128434a80b0a8414f84328d8307bc98186c104c9500e0f79302a803169c12a4323873a10cc1f783230a754ffe19193fd82de10da4cbc5410cca19ac38d8793132d4fee0108128a6bf4d7c0c453f98c62071429093ad81524b5238ed3ad0e394fde3488722a7eb4d4c07353f38d1e063a360c6dd0d811f160ac85cd0f8a063a9b9c52126e54fc602984d925e94fbe02380ba8d0f112c34353ed82ba098a9f5c6630ded1ae60fa80530c8e1ae29f4c4f127cf4a1c37753e1a68611da9e2c3bd0c1d4e360fe81f90a224e329e1c7330eb94ed69e2836698c349a49e047478e8e1d6a62ec0cf01c931669ce82aa98a7150406792d4988f147c9e34c3d8e621d6423d4bc182b22f02619c6bf0ab1307e0b08163005d2f0614093b496ab04c40a8499786d20bbc2ad461382ce06720a5c99727c2265c9e18c59029631745e0863118c2184c6198c3d132e2d5405680e50cca1c6c6298c4706fe307a5e0cc33187a31744cb8b55015a148c9e38bc0a7cb499c34a53e38f121562619c99718664f860e48a3a9867265c62c837d188e033c1c08c1f9866265c9668a3b183e0fd4037813127bf05449cfd39f01cd4f5e0b2931a98b34f5c62c53dd82c204940cd533b88f64cec0a953db8e160aaa9ecc3bd06bd4f5e5aa8c5d0c72265c0e68bc1019a150c9ea847b07ea28ec2028c3327924f5c61e80ad0a464f1a9ebc2af06f60c2462382b906d14f262a180cd0e461c6c33686c70f124f229eac543019a1d643af92e724ce1e3c9e4d30327920392327c15f0baa193a9e9c6250c194f4638d8366a79f16ac31653cd8bc209c42bdc57b0c594f2e2a4821aa79308342ac53bf89e23096943869e95b31d8423d414b978231744cb8ad9038a052c61e80ab019a039433292e7260607b433386d3279231845aa852327324f1c6128a3b183e18447a08131277d4f2661e8c5d0a3e17ac4cb8ad901562d540608537051240429e3c0cd0a864b529e2d35301c94f0e0668bc083e70a040f953c1819a03929dfc21f04a9052e0a58ad8a777112c9acc63308f1052e4cb81c527760e041be8c5d1866311c2318541019e28ec60f806f051e04c49ac86670cca19f438d864b029605441b4817905de3eda9ddc997277631629dec1ed26054eee0e28c5d16aa2f0431c80a9019a150c9cc92d5184a14542908c612773177430653b782b24ed62e68264a767141c0fd4c5386ce0c2c1868c532703176c9c053b183de09929d7c76d275b1ccc1ee53ab80de039a9bcc16726f14d769ae8558a75314541af53a7839a01bc20293a588f64cec0a853a38172049c0cc53a181524e629cfc67d0ccd4e7635386f6a73701bc20280e924d211ea9ccc0cd03de03949cbd303272b4b9c332539381aa0da29c8c52125a94e3e2259108a6db179c21c5109838e02a499f936d0ebe06b493380e48b4b0aec2a3c5a702720f720f9c5cd02b20a342258633038e11743ac875b0db64b843c3826504c606340c786010bfe442403e84f90ac603c405585290efa4a4c364869b03e608a42d285470ed54da62a093688d131a2433e814ea71b05c421b538ba5c21a4a3e2c6010d1f1a3c3e2538982be1754132534d831e4d340725387863a10ca9c2d34508f14e0e0998150a703059c21b537f873a10c29bec54106cd4dee2e58428a6f30c7421b52b9a57214aa9b6c1c726d94dce3189373267d4d6e2e687cb0a8607bc3c492e70db64d6c10d5377a5ce086a9bac31d0abb) (ReplayFast.packedGroup 6 0x1834adf95c1033a533476d83b51dda0eec20d8efd151e0fe454955c1ab7e18a43058a3b1d0e3c2453c83bb1dfa0ed41de8eed1d4e0f3476195c1020639a411a8e10ab8311ac2348e310252005402382df1b5235cc1738341292156fe314860b14763a1c6f182411c2156f600b832ea65f4cbc2c8545ba8b656f4547844b152956f621f8445153528ee7848a7908ca06f42338a37146a10fc4f28a3b07f23bf41dd819aa54f568c76d43e988ce11ac974832707d20ca4ad38da909e6127c727801f1e2a4bdc1068ec3052a12fcad192a70f754f2e06a93caab7756b41e355b988ca11ac1c555b7838e2a1c23c55af808a3842589c46908ce10f42258b12ab53103439e86eeab47119c23592e92b4e36a41a18f14ab433c541a28f089d77197c32b4d998c724cfc543d3550ab529e62348a071c2211a42328a8708d629e454485410c72156c3c9866b1d0e24cc1078c5c9ad70b9c1c544e988ca11a427483fd0806102454344e985ce11a4233846b1dfa35ac27284e905f20bcc74f8ebb05be0b747168015009a007c0108495093e12840e8832f07520adc7698ee506620d5c1ac82971df23c046d0841b09ee00cc03f83190e2a1c4c009869701e603ec2b08ddb1cc649847824d499b5212e4ad095af1b423664ad48d490555502e37b865b2815352628a86f70dde4a1c32d86ed24e63522a05d40b2a0535266a48da90b72360c26c805303ce13bc03a8073019a150c0a492d49b3336a4ad084b92b461de437a8d990549367623484670abe15846ce95b5820a0ea2ad9c401189556be6d495a10972363cad78d7d00860aac37b86772b6636940c2812104823602ad9c46908ce03ac07980f11b3a362c2c083a8ab6308dc09055af9b52363cad084b907760ebc6d28db11b3a17dc2b095a905561bcc3cb859104863602ad6c2a125dd56ae12381e2a8171bbc94386f70cb61bb437c84d72ad60154277940b00e556a60228d809b330cc4ad38d991b49569e233846b2b4b141419355a38972360c26c84f12b430be46a44d9986660d046cc559f8c66180aacec5e702e209ca294c4f7097e14a22b5c56b0b9a08aaacdcf2f0b7d516e4f7945b13e1566615294d9a7ce13baa6bd4d929ad530625b94c0ab2f01740f3552180fe0ceca90559584261d8aac9c2051ed1564634e9252ab1f12341cd529184261984948557b841e55ea957d0c3255d56363928670ab170e6400682c8ab1353941ca55878486083c0f255858b6e102aac1c5db086156062838538aaff141c29a557d8976494aabdc2410302430c0f255798a0a0caaabbc58d0a3e13b2abac511065955ce6129252aae34a0cab040b380fe0cf4059556f853203e403d863aaadb136402981e6aac301fc27b9560aad7135c1798055058d55a627b8316aacf13e4106921caacb1774304542989b250a2ab1c4d705e613c293cd2790c7d558619e8316aabf0d0c154555d892e12541b582e12ab7007c1955559808a0792aabc03d006e3ca2aaad34b2555554e2048b26aaa3131c02281e2aa9f1bcc955554981f65522aa6c4c7008a494aaa5c649255555262b6839aaa8f534c3b75545866a13dc2955543828e01d2aa0c00f045554fe3cb8780aa7b0cfc156405783a2020402b80128c9b193437b553b8c7619c2a9cc36b070d54de93981e6aa6b006401280beaa67007c05f553186620302294d2ab254a14a2a97c461073154b60ba80baaa5712642538538aa53014c03a55278c6a4f1a05ec019004a02f2a66c355299954961099252aa4713e43e3552188360c62a8fc2f32a055476039929f09dd546e03f8316aa33135c277551783c64e74154551580720aac9768072aa271be4a88c6ed05554c2627f9309260d028e051863aaa1f1b4c337550d893e14c2a85c495093e14d2a84c13328a2541e386814eaa0b141496d550380aa01d2a80c4a70b3153fe02294fd98b2078aa7dc6a724a553e662c9252a76b00e417986a50dea1eb41a1833509ae0bcc02a869d0d4a1a7c37c8659250e1e4403a807309de07240678551276953de39b876ea9eb00dc11e8756a9e753b4672944b14d953c600a82b6a9df13fc18b54ed879649741fc840114e153ae24f832a95b32b6436b54e9880e344aa68c4b7047e5342a73c2c9090e0e62a72c72b0dfd538e549843b1531538625b84f10eee1e5c2c6844708823492a6fc0370ead53761fd8d24a9b7131411e81e2a9b3100420389c8a9af273449d83fb13ad535695e9252a9a7118c06a81b68ce703c411d8672a9a3158ca6054cf87361cb435254cd8a0a4b4aa65c07f0d4a198405a54c986d60fa2a63c4d70585531604384ff0631530e03f80b4a98316dc2c754bf8a0a14c2a5ec35d056d52ee2bb822ea97301f405a54b785ee0aaaa5ac5b7029552ce04681f88ce7047c3398756a9630bcc26b8055059152be08f867303c552b60229470a95715b407d8398a95328dca53ca35087a28f2a52c1e30b1e528e3cb86a2a94349a4a3e549f8a861562a3cc40128f152765668c3505023082a4dc0450c920a922bdc57f0af552662e68600a92f13347ed54958b3e0ff42dd5409a81217ea214c7610e1211e40d08428a82f0734067941708f5524e17a9314a923014c01c807525da0a9a947c1c102124a3aa47c1330c6e52360e5948b829e19f4a44c75d08f5521e0b885e708694cee0e5806f2675))) (q (q (ReplayFast.packedGroup 6 0x60c53c94b88acb167475380d11b5200fc02c846f1dfa0eb41dd8eed1e12378c321841b03063b6cadf8a3b1c9e3c5410683d1a9724fac15640d18ad63bf4232846901a20afe173841681a301642b58efd1e120eb47768d731db6106c6b98edb0b3a3a9c02c856b1dfa0eec6f180431e12190c15386ed0e4a4a741e783d102660eb477680f30526350c232845b08ce0e6c24684910aca312c0688319010a0afc76183dd060a1ce466481cb0d2135ce233846b2b910afe02c856b1dfa0eb4776859d1d4e0eec6f180431e12190c15386ed0e4a03cc1cd849105261bdc1e88c4b057e004c2b48483091a0f3c6a1845b010e0214727822b1e2a13241ad957e84571bc43bf86f30ea608ac228844f038617c41b2422b839608ac1b24c4b80b215ac77e83ad1dda167475383bb1bc6010c7848643054e1bb439280f30736123494e846708d6337c189834f1db50f46233846b07a2572476d474d8f561db21e8c59d1d4e01642b58efd0776378c7848643075a3bb4079846908ce106c1cb8ce32bbe0f422b5c56b1e111d2637c872507320e5c243830d058515ae02c846708d6190c3a486ed0e4a15ac3a68c4b076a011c77683cd1d86570c0944c4b8c861d2437b867707ea1674753846908ce378c1e0804305424bbc73480f11d0e0614ad8474d879e15ac1fd86430e921bcc3a986f70cee0fd42ce8ea708d2119c0ba845108b21d346f183c100860a849778e6901e2211eae581208e9b016423383b51dda3a1c20d85f91db6533478a456b8c861d243768725253a0164233856b076a3bb4708874d299a3b6c20d8397072a003c24683188e9b3c5431484691d0e18342fc821117391d262ce8ea708de56bc15346438b3a3a9c1988333254d15ae2b583ce8b3b01641db8efd079e0ef42b5cde3028e35ca20ecebb00e508ae31c86330a4d07ae02e84db058d01a62b0932f221901660348ea700b20cc4ad18edb06663c22034c46b00b20cc423380691b524ba476d83e91ae607ac784406980d23b6c19d8f0880d30cc4ad395a080b30164753806904563bf41f4c35908ca11ac1838384845701a402c8ea7079e0fa41ac822a87d30fd402c8ea7079e119420e82af261d08ae23284690e9901a602c8ea700d23b6c11580691db6016475383cf08ca11a477e834b189508ae7848da9037a0ee46f18199030611a4235834b060e2bf457f95c515da0aec76140699b5235cc01980591d4e3c641e781bd08ce0a5c03f8f0903d60c1c1d583b91dda378c0cc8561083603cc0c1884715e60e6c03482198e56190a0f5c3cf1dfa579c0a3841b1bc60ecc7764059ab5e08ac02c8113071e0a8c1e340819e5e170a02ccf1904561584af184c325561bcc3cb86f70cc601642b5859080b31d246f18f19045615841c795e309864aac37987530dda1c9493982a305260f3c6a1862908ca11a422d846708d6162c784841b083e3b6cadf83e91c9e07ac22c817503860efc1fa80590732347407586070a5a56f4094405983a604cc2cf8391029e19e4398864b07ba020402c863a83d70f3c203948f079e101c31b81cb1a86116c1cc800d01ea053c33c86810c961ec42e1859d0b4238c410c81ea989710743a6d44b19c91d2678c822b0ac2578c26192ab0de61e5c37b86630b1a15ae784846708d6106c22285f31db63c54adf95a706aa14141978e4f1b5201e453c80b48457578c78c84c325561bcc3cb86ed0d921bdc1e78d4308d2116c2338eed05424bbc734856300ae378c1d78efd045657742c7422b9e320f3c20084072bba11942348c4a80af158c33b84c3052608fc3a580f10b22163c0e1815b0ad608ac1148445084e0a0409887490e9a1b4c371869128ca015c9db55e39e32130c95586f30f2e1bdc33b86ed0d920a4c1e78d4308d2119caf18eed05424bbc73481d50ac63c24af383af1bc608fc3a580f10b1e070c0bc82292bd2112c2c855e988ca11a422d846708d6344c683813928f20344399866eabcf0f3c232846908ce3bf4a7494dd1a2d53a6232846908ce1004a7455e3abc63c22af2c13303960fec319933d08ed578e78c838f05460efc26192ab0dda1c942b0839b01e60f3c1ca86f32bc617dc74355e387ea1d4c3cb84c3089e523c2c655e187f6523aaefc33509ee1ca4395870f0de60c6400182acabbb08f470855db89ee0ce420d8312abb3571c1df55d7866e4aaaaeac2af07fa3322ae9d2ab273a5562a91c20d2a455746234846708d60ca419380252b9f129c1d455cb84763842ae4c34f25d156fe233846b29db0264288832e94fb15dc1194a79840a384251dc34d2b4d0f560c18f0886cb0f5c1ea836506c64b92238c01f017511be17b8d7281a71194235846e81a30344069863a883b119420e446f94fa0fe4540441da9da3bf21e7c3cf2b950f461ad8f14879f28ecadf8f0908ca2a6c2338a9508d62a0cae48a791a86116c1dd83b51dfa3bb41e883cf08e211bc20f841d153e24f42a080cf25c9572eadf84651e12119ca2d81bd033528ee78495cb2b923a1c1428a3aab9b141c29955cb88ca572c21e8a0aab97119c50455c99e1256fcae48f191d0e090c70855c988ca119ca5455c788d2119cad655c588d2119c23582dd05be127c00f832eab870094010810325ee39a424f9549065e106c76d554b808a552aae0c341255556fe7848a790c5211940de84670c16) (ReplayFast.packedGroup 6 0x17bc02c83af090a03d47678ef509f613f46b38341007e12e495586ef250e1bdc32d86ed0df20ebc69f846508b611ac17c838b060a3adc02a82c909e201d42d885b529ee51e209bc2f90972013c69940f5891a0d8c06880d30bde0d0401f80590972116c95586ed0dee1be43928663026e34f47708d6305f2174c1cd800f001a03d407c87770a8a05fc4238d3381ba5452423d3f706cd05fe1a0803f02fe037c058477788ce11acab58777196d174e17c8d3d068200fc25c92ab0dde4a1c3769273090a116c2e9841f1c4e014ca1481e7292213c4a8a84ef0b42150c09885b501ba037c9724777860a3aca3abc6830ee1107624684852b1504de1b180d101a617bc1a0803f00b212e495586ed0e4a123424283f500fe106c1ca839b001a04dc6bc86ef250e1bdc32d8341007e12e417c83d709de107403a86352a1104de24680d106c6034c2f78341007e016425c92ab0dda1c9420d839b01f20e5409b800d253a01fc18a86ef250e1bcc3cb84850eee1d5c2c685f71ab20f5e25c83d68eaf12e495586f30ea61bdc353865b0b6a0fd42328469082e211c227858b0ead211e173845b08ce523c49a80cf039a11ec03a87591a66192a3bbc0d308ca11a420b80d106c6034c2f78341007e016425c92ab0dda1c943779287090a0b9c27883f500b216d42d8848d1a6e1ddc6a845ef875e0fd402c846508d23a5c7578e9b096e15842f784171896340c4238dfa9a07106c14b95210e221c4c395869700220e6a625c4d91c45211e22d8d3b09f601642d885b509fa188c3c784f7090a00f41738561096e35743bb8727250e1564277477789f6116c27e876f0e6e1d84173841b067601fc232846708d60e541cd800d026e03e41ee841d08f60d94683441d82fe037c20e80b08bdf3abc1d78e9b0ac2016425b8d3b07ea116c4238dfb039e17b424285ef25121e6a2f7c58d0bee39d22f6c41b0ac212dc14b95210e221c4c3cb872b0d2e16341ca839b09a6135426b85ed0bde04dc9d74649852e11bc07d82188b731194234841681a7034406985b91d2d190e211842125c916e602c807f052e35740198e231d3e0bec75785b7096e11a423381d109b2014c27887730eee49cc31d879728520efc15092ef14f2397c2af82230b1d034e068836300b212e401f95c10dee1a9c2dc80d30b6e38243ab823d2bb2398a069c64301a516e602c85b909b238d22dcc0591e0a0bd401f84b92b821bb494e8ee10c921bbc94386f70cb61be4149846908ce034c2dc85b3077e29e42508c4b05424bbc73881d50d3638d42328467258607ac1fc840106222a3a625cd4524e6016422d8e351d96074434d84ff09f613f43b886c725ee01346bc84ef00e64c0c0f346438972121c26c8e35077e00fc234846705424bbcae086f30f2e163c70e823d1bd9034e01f84b90526119423484670c863b8478295c10dda4a7432483bf05424bbc73881d50d36034c68b8d2507f62a4a069c46508d211ac1888d0d1a060fec0694a7988d2119cada464988d2119c246855f2a4256d477a4643807e12e4ae086f30f2e0efc1c8c4b908d2119c15092ef020a0ea42af84a7093216342c785eb0be60e4411e85331cd50e462998e1486c7034402c8ed71e2201fc25b86430c920e44751833725561bbc94383631dd20ebc77c85b729250f5e17c84f086c7119423480d11dae01fc02c8f110c920e441c783bf1d460cdc25b92ab0dde4a1c53c84170b6a211c1fa830500b2034478884b70c863b5c751833725561bbc94384ef1ade1bdc32d86ed0df2027475f80552ad60b241b183d72a2a01d455580df029e0d7c33f851525192aae232846b071129e602c88470c8612dc278484788ca11a415f439180b23c4425b83b307723ba477c85b707220bec6b743918c860a5c23284670e7238bc6b781d100a613c43b987790c7619641c894dd00e91ce6234846708d6345c6628d03055e0c346734649806635ba321c4d91c5d15969aa855881a301640688ddf1ba60cec03f85650c920ec46e584b9007e570437b86630c8602d2324cddf013a06f40cc8dd70836119c5558643830e371a2cec4bb007a07922b2c0d11b8e083c6da446f883655221eac577079f040c11940d1876a0ef404e8059037a119c0688dfb1c1a381470084b9007e0d04ae0841b00fe1bdc37986630ea606746fb8187016a115c1428ad281a301641de83b50776034404e81bd08ce06741e78e9b1d2e3a8c73a841b030e2aaa1e7c03d09760f3c15595c105ea3be21e7c03d09761922068c03d0976083c73a8e811cf639dc20d95c10dda1c94aa492611cb5016602c80d11b5238441078e8680b3167475380591c22131c1e78de307763c2477e864308de526a1e7c3d5079e159406881bd08ce066455543cf8aca167475380d11b5200fc02c83cf076a0eec7768f091dfa190c23782a70dda1bdc37987250cc61d4c05a8451001e0fec1cb43d581a20f546d4456b898e55622b2cf090b3a3a9c0688da9007e15942b58337054e1bdc33b805908d2119c20d8eed05424bbc1da8e691bc603c40c188468ad73b6c78480d11b5256fc727807d0aca1674753803f0c860a9c37b86630ad6378c39c8f15097e083427c80b5088a40c239cc64301a236a4adf8e4f00fa1674753803f08ce11ac2828a79065e02d400b802502ea04a22b5c64301a236a42ce8ea7007e)) (q (ReplayFast.packedGroup 6 0xd746a68e7b053235626a6c46508d2090c1018d4d13f62d3c5a885f72bc9356625d81cf1cee39d427f804528e93536121820316ad0c460e7862908ce361c72385611c96182c71b82430bee53341888e42908f034408181bd0a0e50e40fe8017108d35162c8804526650c4614b846708d6164462a8c490f320c4434d4d4381a2016c6c094391a8318a40de8273282534fe02d8da49a770eec0684d279a4e56cc51b4d2787f2101c5194785877a034212cc0d100b618f412c40d180b635f40688de70c7b0d6c55545ed89960124a5e44e98bd614da068c05b1afa349c02c805b1afa17b40688dcb09d20fa46ed45ed9b6a073c69d87851bd618f402c85ed09760a5c34b86f51a7e372c0228335055134fe02d8d7d1a6b1194235835907111e1602c8d3500b236d425d805b1afa1e1424b84cd1b96011469e8dd3066a0aa437b86a71a7e031c6de4d3f89764a5a69ec46708d6023c1974d3b89ee13e46e995bf1b7934d60688dcb09d20edc6ed478580b635f423484670f0a375c2ba83a9003200940de819b01751e166da805b1afa01643c28dcb0092377c6998dd30672106c1ac846908ce0adc67183b71bb60f341808dce9a67119c235835325d11e163c28d279ae6374a51dc08d017d1e1625d8045066a0aa437b86a724a608446e3463d88d2119c2b085631bae56b46e045b1839a4baa2cecf1d1e2217e4748458f8f0a2cb212ccd49077a364a02dc05b147609642c78db484b316742c7805b2b7e01646f88e0d04b237ec1d98e050b62382431e83bd1c3118f625a85b70ac2548ca9f890a8b630164adf8df11c1a09641dc8dfa84b30d1427c820d00fa12d4149803f0b6238646938e09075e38143dd863d0dda1bdc37882590e4a198c3bf83d5016a14ac6fa84452a91349e2d88e19007e0d1427c820d00fa12d417a9031055218f437686f704b21c9433183d5016a37d42229549076a3812276c51709d9345e9f39314921717cc2c6475785ea524c9f382a88bdf0a4c27c81d326161eea2d8c2932a464a943dd459d9c2a163e02d95bf053e01642348467097600f42c785b10bde1d5c6f3890b1a4e345c77892ef076657447358eab076a0cc41548f1d0dee08f4353859c9a4f13647194d1788ce11ac0e784bb2b7e16c46938d1709e60c9c198890b007a494c35286f505520d2c7554d27ab7e16c401e84bb2b21346e01281289a2f0a64949869b243a15b42b082591cd60f5478e490b85ce571476382ef05d63c041dc8eaa8f9b014c3e647578eae2aaa423c19d02511d5e2f7805b2b7e163c2d8803d00b212ec198875702ea211a3abc3310bde016cadf858f0b6200f402c84bb0eae211e94894b88eaf016c2c787570bdd1e16693843f1a591d5e02c833109f256fc2d8803d0976119423587850a561d5c1a58ea324a61a9437a8d6b05511e1601e84bb0f0a1a9ca92475788ca119c222945f173d17be02d95bf0b1e36f4adf8e5300b200f425d81cf08ce11ac72587572ba20ca41938e47003e13cc24f829925ee38fc26b85ef0d3a1a9434d86f50ac2570472b83bd1c751d5eadf80590696392c729803d097638ec2f786a50dea57022f7c03d097654922d8c213040a394a2c7ca3b00b513ee0818128891f0be43d643d98a0e08021c9c4d91bd903d6234846b29e20b7a069c63b07261a6a068c2f91a99016e04e8059037a116c06880d31bbe374c69a81991bd60a5c03f833b096e03d46e5803f2b821bb437b86ef24e64a7432d8663250e0f241fa85ed00b60c6424784fb09fa36e46a6805305f205fc31d931500ea07a409a85b10b6a1d5c0a7405b8bda12dc01f95c10de61e5c37686f9052e34d4234845b08ce106c2108dd705424bbc6e081d50ac6163c2d885b50d3613ec188876f0e6e17bc1ec83db05d6016c16345ef88ca11a42358cff087e2c2a2f6c4d91b71163e2b1858f047a36d207ac33b1bd6016423280f51bb616dc2f684e906c60abc2e9cb07087e33d2274c2fb1a990d8e57c843f19a503d625b833b08d2119c23583ab1bae106c2b0830701ea373c26b8d0309ee379c1ab8ce319be0aec65540f588d211ac16e82df092a134400a82b71a060d5c27b8de681a703441b180d301ea13a41dc833b076601642e983b308ca11a42f6841b0bde04dc3bbc2af24b917be17d8d668bdb119423484671a4a33bc68b82af07ee04da2e9c33b08b6119c6a08f051dca106c677890b0bde17b2274c36301a2034c07a833b0766016423484670772174c25b85b70b6a3b9420d856109d21ddc4238ce308f6119c423875d0cfa4c145374847839629ba3bbc0591c5a136468185ef89ee0d5c78044e988ca119c67582af09d233222e9c46508d2119c7828ef50836174c68995d519d5174e234846707f2100c65f82af19c503d602c8ee101ea16dc2e940f580b203d42e9c3b91da503d61d98ecf01ea04dc17d8d62826f11942348cd328aa331207ac46508d2119c1808eb3079a345c68d82af0876339a069c36301a2016406983af0bde0a4c25c803f068203d409b8ecf1dc2158495586ed0a8a1a6c0e78e008a8b136471341378682016425c8293075e116c03f85d31a7e3bd42a282f90f6e04dc37686f70dde49cc94e8663250e0c640bf8e2b09b2014ca1481e7292213c427785a10a8604c42da86428ba70d0401f95210e164aaa2a2c3af1acd03d61b180d101a6) (q (ReplayFast.packedGroup 6 0x13cc3398d3d1c66389c188846f1c39021602b81371a7638b202bce2f01ea0e4471182eb0f0a12e415586f70cc61bb4392929d00ae38ac1818d3908ce11ac11580851c4e56fc19495a725d2386c03c8e331b0608341a29276810b119422d846708d6106c199839719d60e6c66f848d0ad20c645378cef010a072c31b8364845703d41c88e2305d61e1425c82ab0de21dfc37b86630cee1bb4392929d00ae38ac1818d3908b60cc420e848b1c4e106c1cb839b091a15a418c8313010a0d6c719822b023605f41b285530be2149a245c0571c560e44711878501ea0bac25c82ab0dda4a7439286f70cc635cc20ec3310606360c0c183e91c4e56fc2c08e1a87d3106cac795208723015c71581371c5a047c1db8e351c5e12dc2b083e9060e360c1c8834b06ae389c71984f71a050e46232846b0705015e09b8e2d00ae0eac711405787220b9c09b8e2d01ea0a5425c878505561bcc3cb86f70cee1bb4364846908ce0a849778e1d03aa0e3c1818d3908b60eb47178e35047e158c02b4391826e16e4716413781ea119423482ef072204dc711841d1aa6051c532945514c51076234846708d6016c0688d83076634cc7158e27079a32d465f830d06b232a209bc39101ea0bbc1fa811f09721e1420e80d109ca38ac1da848b026d13961e682ab0dda1be4272441d8f0a03d417784b905561bb437c811f083a139616480551aa5107607a82ef09720e44232846908ce0f3471582a125de3874078930f150a4c8a1c8c0f505de0fd408f846908ce139471387391c4612e420e82a125de38743c282ab0dee1bcc33b879707220344a688e350aea38bc1d48333108e03c458c8d8303061d5c08d4b1988ce107423482a125de387407a82ef0e72388c25c878505561bcc3cb83f509ca0e4406894d11c6a15d41d480f1023e389c4238025003238bc19986f70cee1d5ca96811a8eaf12e42008756908f38bc15586f70cee1bb437c82c9001a211c6c189ef02ea0484542c23b1bd927be01280190175211e2328469037a02740c1819902362c542038b1887230ed47178e3509160e423c2c0451bd9107639c8e23097203d4177811f1c560f3420e87270e5649f437982c900030004155441d9c561194235841d0eef0cc41c4441d81ea1ce41e68e230972139471382ef023e0a9437686f9253a0b2420e800b0632106c71747399c5e139471380f505de0fd4157877707660ef4715848b079a1ce23bbcd5301ea11a423380d1028e1ddc1d88e2b079a106c542477787ea119423484670916538c92e44e59ae6360c02d8e2f2b7e386c07a82ef09ca388c25c8043055635cc37b8d830cc60d040c18581a97208146f644e5822638bc23281bd08ce34cc6c1819903060d2c6a9814713de27ac21d89f0891738d42db8e2c89131c0435240f581ea37b215fd5bf0c5206f4233846b0c1a09cc2828233004a0cba114c113078d015e3a5933526461644114817902fa015c22595e881eb12ec2348467057e034407a8e2b05424bbc1da83af0766387471a8e2d1c4608f439640f59c4a160471a856105320afc02d8d830976073c6a9811f0c52139407a869b09e6122435286f50f6e388c265835d0c1614e2244cd53006e12ec24581e281eb016c6c18d530dda1edc71184cb06ba122417380f489cb160471a856105320afc02d8d831aa600dc25d81cf023e38cc339869b0d3a1392339c4f309ee34f4713458185320afc0688581077a388a2c0c2bf1aa600dc3db82590dee1a9c272d57d1c66084470f42bf8ce638b43bb82be860703cc07884e51c56160470e42bf9c4a354c01b84bb03c61a9437a846508d20afc23284690556388c18184168ce7354c01b84bb028e19cc70e95c71c5603cca5787778482387a2a2c0412af51396234846701d603cc1d48e2a87270104ad5411f89b2139470e811f072608d470f44e589ca047c2a282410725151626c8e1e89cb136406884e524c238d2272c39309b2047c245c2431c3d047e26b84d909a2047c716848b18963894234846b06060b72245c48b008611fc27282ab0dee1a9c2a244e589b20be46a9448b89b2047c716847f01a20e4c1dd80451c6a53f423f848709ca529208fc4d907ea047c2458e34823f13643bb811f108e1e1208fc777072613646a982fb08fe00dc0f186a50cea196403a800d0f0a010408f4847828e354a3bbcc4b08fe0e4c396c04505ea53f22a2c1e30725122e26c94b51c59122623394cd09120c4412c943900b238d425b8ded1c4e387470d81cf052e158c27f8d530d321a9ca7a448986220964068805b00b2119c268848b091211fc26c84d7072638d46c194cd0a8a389470e92f7009a007c6a9803729ea1a7435286f50e5a386c043863b01f638ac1d982ab18951cb631481bd0a0e09c4100431180b6016418884d91b060c4412c8d4301a23504023805909b238d424484bb011a387c6a98243006e078c35286f5017e0d743db8c4a862301646a184bb01a2040cae3825900b6119c1888db11dea53347708f11083650e474895c71dea0a640e78629037a395c13984ff040608cc2af869b0d2e1a743969253000a0e6a188cd432b8e03443bb80590976096402d88471a9a0c423bbc0d100b60164232846908ce35246c98d3f1b3a0ee46d085b7026e53843bb4d4d8206571c31481bd08ce5334139860b0466157c25384990a72) (ReplayFast.packedGroup 6 0x180aa3ac6d328e938c61378e3104e155ee0b681fcaab318cc08b844b25f94ba6974866e873f0e7c1f754fd8c5e53f2734c6350b16147c73485bcaaaf06e435854fd838e53f2aa2c2af079154fe1c79478aa6f0b341f543a387460c74218552d808e04a2a92c5010a655426313860aa9fb0a1ca7e52fd838611dc3ae875b0cfa4b8497e814ea9fb112c2c594b7a96e11daa7bc5010a6953d601b92bf1b71312e2a68c4aa56f10040e492b69c9f474c72791c6a8ab0e8c6b351eda3da5152a78c35b0a69538e150829d07d52d7e5428b5e8ff31fe43fe84b090df21d443b84b090db21b443784b0a9c3091489154dda9ba2e9c1fb8b9aa9bb100c1fe8b96a217442c1769100a3db167c39887a70b85184606786dc8b8b14ec1f845c18b8a18442e04f999f32486417c91eca97b18cca5e54d381b60702a5ec44708e552de3ae875b0f561e1c2df8617262d52d60dc83f2a95f072c09884748e3b035436ec1390e391a4e36e86928e3b0aec2d3871ca56f01bc95b4603aa0e16fa0c8c0af022e149422681910d1e180aa52c63708f54cf60558aa88043009401080da88eb4cf423a52e3850e4b8a9f0d3e12b3d51be31b858b28dd524e09c83daa8df112ca11828728dd4ede1c08536a6534ca423c4d439a864edc896823f048e438a38ec71d06d1497692e8cd1081234aa95bc13328aa1ba695b815085fb18d427583fd0aaa1ba417e53a582624e92a2ac40902665152a47c1311ae5521632a863ea8eb087c6b9545d838e4d9613e936495b318dc56c545982624d7e08b935ea8ab0aeca25c59f07b94fde3c387a895b3072c56c53e78c7211ea9f2c63908e54ede6a19058a6bf070c9af814ea3df06c41b44ad9a8ca101c56c4f8fa3de3e3a87cc2f905e643e29dac04525554ebe004813ea7370b342a7470d8e1a05429c7c39d082d4d6e26d82caa6770cd4156533581e60e62999c3b9075642d4079923aa64700dc6dc82f300aa4afa98ad5370d391ba63748792a61f1014a3e52239f76484c1769222a61749a4070530989b6565a37dc4090df53c267848f00a4db056c9f99420832749b418c4191832206840c95305873a521a97ec1ab03194bbe11e9000a5d7103c96652e98da635ca971c44b28464b8c0c946878c661a1a957d31527ce0a92953d12b1eb60be488152a595120aec53f5115a2063f8c19b9114810318dc04052978a42148c6594eb79d6e44548818333224d01de9768076a5230cfc7ea4fd78b423f5c5aa528d80a63aca944c133026231ea7d8c58b2b3611ea7cec58b28a13e3e7d88f9d1f1d3e967d28fbd05d63e5a93bc06107ca0b8a92ec405080e335a90bc1cb242d48de09893a6a42f101c2d081310c6e485a90ec39d077d485e23d875d23eb19f436987ab1ae6053c11f85bea18718bc2c585bea0eb101c5d250318b4204c49724f198c6e072c203847a88e3005423845ef844a17ba78aca0b07f2281a784c40708022e5a780ca0f174e0fec5cd4efd866a1eb2380c6af0e024b0a382c2bb05fa0f7439887049de300d47a74eed88062802770cb570a3e2d2a76dc2bb07b906260a781ab03113b3e00481289cd339a43d74ecb85e60be48fa4ec78b022d3a344c11703861a22761c10907510206201808108f53aee2d085c29d6f3adc87f833921f53ade19a833f22213ace01c80731d4f4bb43d64e9b9e5e11ea743c7ab0f1939a63c785549caf401c19a90049ca7394c87d833d1fa9394e1a183351fb1393e19b90109c671b3c7194e47a42e48dc19b90429c87041c1184e3fa9b20aa271ac5f71f7138ce3d385be9c6302540fe464185261902324c1d50c9138b601e92ae9c570a5c9844e2788025422712c46127c9388e0e592fc9c3f07249cd4e1d897e40c2485c4bd121517be25f85ee8e5b12e43964529866a14a270dc4bf2769384621e94589bdb101499d4de78c6251725aac1c916a9378e13f935a8d0f09ec3434d418216350240dc1c7103530f60e68c3c8ce710fc339458187f216026edc03d2a49375e01f95d6891712e42454dd3839e56526e7c03f2b81372e25f95449b8f0a44a694dbd85124e3a6c1c4c71b0536e601b957c9b530114aab4d9d850252123ddc2930f751ede14987b68f47074c3d14763839e1d8a328c4670ca1015e02b8e309b0701141544d7d8972123a061c04906a6030a532c4c714c935e626194b69ae7168412a4d6b88f21c7c1b44d6782ce10d26b1c1b90331356626e82e09aa7017c0e04d4d9a9a41d411a90549a9b090411b90de9a9313640f34d439a8646dc12390789a8708f411d90ba9a8306f469fc57b0465206e21f84769033206440d84b08b730fe42dc4d3b8666106c23784571a731d443944d339a660cfc19a91ce9a67470c19c91bc9a0708841254c4b8a9612c261ec0cd285e4cfa58cc5210c621562542c0cf0a820da2532c0452ba5211e04682008f0b189c303475788764cfa39cc5411b3119ce0ad81c7031d16e631b945080d3010412380688b0318dc0e58c3d28f11396123823f1be9122e1759338883b10f453b43918aea0ea21b2c5770b310c4602090c303c50c0e39a81208457514409bc7310f4d03d670681851bed02160428df50482396a042c23b046e37da02bc1371c5a015c068805b1b0637b41d78e2b0976073c07a8295023e021471a85610772388c175878505561bb4392869b1c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x583ab55c4c31b9d5aa6a7282c4ad4f1a9c6ed56a5acda060cb51c7112d431d4c2285677acee59fab4fd6831c155a7628284b0ad370e7466f569988c6117c04384ff06355a5e231845f08c2117468982cd1a0d5a56230845d19322e5c13f8d1cad2715744235663ace2598cb3e56919ad20eac6b2568f87723772b46d2bb1ce55a2eb3f8e98ab0b118422e9584ad13023c02380bead0f0d5404780be8c83531c37c8640ad03117c230845d2d015a160ba80c0ad07091ca6f5681997e1054689566d88c6117cb36510dab1a4432b3fc56108be11841ca4d3988be11842b0967d1a720e52b3ec45f08ba17cc227567b8e56599ab3cc46108ba051c20696672cef1c9439d5675a9ca599ab39c73f0dfd59c6231845f09ee0c4aa63c46308c2531ab37c73f081959b603f8314a6974d2cb33566b8306599c69c8450acd3060c228566788be11840798396accb0c54b31d29d0e9d598637c94b0acbf01541624083a526020c0fa815d0c7555d62658357056d4f0e27b8318a67b00cc03952e9a7ce4f0c1ee40ed81de03b407892e89faf10247eb515f813255d27b1d15f22c20bcc7b1510b815a4cf287cd65f21f2442ab2fcf591e9e0bac7a8565d96fe2d242c58b7ca15315ec117509ba16e426c19990a88afb15f42bc862cacb70d046be56598ae615c4316418f838a0a24054818e8747177c1d153ad838a4eb29a8c0d526a1595e27595f90812595630e85c2aca7141c42356518b3e10042e1564f84460952a25c1330802512aa13c1c9284d593631c947c874f0e9c21c564ba23658a422b43d186860f42ae2c2dd2b8a592626f862cac7f0ff4b1f5647833a058c197559b89d6566cafc56458bb218321c8c3c907220f02b21c5432bf158de27585432c6e5252afcc6352bf12e6e5be8b9b0dba2d9ab1fc5410c6a13ac2ad878d0f261cccb1f53f7a7ee17f2b20d1bf23ae0be47c0563f8e4247bab1ec4eb0b85568e2cc95a285fb150417e563b892a127c2995639841643ca6a1c54109d618d46a196379d0e156ab1ac5410c2158ce0e28289015249b2afdc5030a65048e31a95fa823b048c002811cab6f18e4adb5631835a0d9ab09cd231a5a11145924069898a01a2b01c4c72c25515628a9602873f16ac1cf53938a924e4a6bcc0391af1376e2608ddaa817177ca2a528f85e6502a321c45f0c85034e14c80d2a4c70a749474323a80a0c8a904d28b24c53c5694592089ab30dc46ac4f0999a2332c21f8af69e033c047848f14ac4b589467c44778c6e11dab17d207206e0cdc914562599e6101c53945d38ba633baaffd5ff1f9f589410a820b04223f3ab12d6251fa6081c7f6562584265892b16d0f3201e08148ac562b889e58a63a886f0aa2f131c0229516ac433f3410490be9fdf5884101820f1fdd5876b0e8fd2ac4f060c090800f01614f9631a8e268acb18e42b293e498f304c40998c78a6af18e49ab8558ac4b083410a90c8ac17582c10682131e91588e26e83710a9d11d60e58474ab97574cae54f2b9e560bac798522585f20bb4912561986ae5862a77c08729dd588686582091fa93f9e10782031fcd587e80590ef040a4552791c2031e455876873833721d5586e1048f48ac33132ca7b52f580ba4bd262cc4c7008a3162b0bc4c3225915ae2b5939d1b054af601b8071257a0792b0ac4bb2499584e25f84b92255584625d84c1098e484ab07c5610b2158363858316ac173c8c1038f20ab273cccac98f5aa57f00dc95f81e2ac13440c8b18203238d01de3d6803900ed581e10191dca573084c95c560580823ceab01c4bf25e132160ad815919094d7631c81cb26b95806807821321e557fe808915b040a43d2afec1ef279557ee9f384eb150d57e6275855aabef131ca4d5355a6aa155a812c2ed204957d631c935cabe7283c2028b7caaf73d04abd9320abe3081488e539b95ea101c4f44eeda8ae101c776528b853a0a6c1844bc1a8464a2c5e0536389ba4e6a7d8c6371f614d0e22384789d3718dc1fc8e9b0b711b8e14685a104421dc436c86e323ff35cc0d58262a3f707349b15017889a26da3ded01723f61ef41a2834123fd4c5e9a19316a6c702ac2249362abdf10245aa55ed80ba07a2386c1330e1a5142382c06f09d6167c0998704abd7101caac477b8cee1dea5fcc0cf019a2fe236ac6c50da91a3e143868eabd30a1c651468982661a22af3c5010a614c2e9858478a6b701749ad55e585b2018a0c4c1c3022e0622a6ad4d500e9578e1fd8c04abbf101c2008c00820b04141df55dd85a2018aaecc27b15c956861998341205d350ead08d42abaf15dc11855d5986a30bc21e8c2caba7574c17a82fb1ef5574e8e282f71f0d572e8ed91c105f23e0aae2c4dd05b9514e24a95c4a623514c98855c9826604c463245c5a9c61712904d20909ba0c22ae2c4970a9d30662cf8c18ab8713ac7db95c1a43e0bb490755bd811602240e055b5802a005c06d55b380be0b828f7c59f057647bc1ee55b18a1607f2ad7c221280156ae04a81c0a5c7071c97155a385420a6c1df4f2d85f23cb2ad0c5850b81567e08b81c30c5e162cac5468f8b9611140ad868e986f111c21e8c36a96f162c31b94b6ab373a1c2e055078b3e04cca8385c2ab2f14842918c3eab2b1b3468151f5826216848fa5591819a2ceaac7c4a1094e153a347c18d0d1e4c5aac5c1310b42) (ReplayFast.packedGroup 6 0x45de101821122ed50160b39404aa03483c7c891f185e647c23cfc4c30f3d53fe12190dea9f7420c844841b2109445628f93569ca7394c88a54f9899214d2a75d08d21ea091c8f554d3a9a6090c98a54d3a9a6417411c9048a9a708dc12290e4a99f533c2048403146d533e6178407145941de0ac9076a94b0dacabc536b82b2112413e80af26d54ca60e3843f26514e1622581c72709028e1a580a2a9371404281862ca89356f4a6953f5850e57aa9d7c4c7275d4fae30283c8a7c3125ca8053cfac22580c88184b522014ebe02294f8a0eb41d450652bd83fa07e42878270a3630a9426c94d8a353416411b90e2a34b010c15451a18972136471f519984b655040fa518f898e53fa181c0f106051ba620081330dd2512a3a3c15b0e8d442e0e3843f08f141de2ea87469ee70734a524d1785f2345c6be4e2dab1252c2008c34300220d148c746b5a216257a276d56b254655b2248c0990a2207f2038d66f0dfd00461a291b10d6a01c41a2907700220ee417791a8802312d41de83b9076646cc8d491a5079a135c14a85b70ac21244008800d05921bfc37c927d0f2e1dcc3b384ed0b191ad619e834506624ebc8d09199014755741b582b7002a005ca7582e080e30cc41a2833d00e2005c05193af1c5a0ada248c56109ae12f41e685b707321c9c39292870f3255da051c071002e0d1419880a3236613341db83b1056e3dcc8d484912349028e1a28f73068a01c419e91a101324534106805521c2028c8d283ab2352051c17892bc80e30cf41a293e1093e4fac03883b1075646848d991a90a22051c8a6820d0d6a466402a82f121c24af625e92bc8d6b0c049fa86b480e301c41a291a480e34fac03893cf00aa0d148d48345076e46cc05190e0a79f0d148cc830127c2125c19882b7002a0d1419e849f279d01c69f593e1092e127c19e83450662124415b801500e246649e7c2e106d64682038c14701e60a6401d805505e201c2248c14701e60a6401d82e70602466402a8071879a4f3c248848705921c0c33b865b0026046c04f8070a79f051c079803b00aa0f341cc93cf0e5d4fd600a836b05c14fae1a28f72a7c30d147b98331068a0cf49f091a1234a0cac1d891b307560dac25e91a92332051c178805521c2084c95ec2471ba64af435280ab0cea04729f0c33d068a0cc41c780f323420cb4195841906c20dac7b9919927d646a41db93e0a7d7015417883cd2d520e5a716d1a12aba4662051c0f3053200ec0e782471ba638b4051869ca7c30cf41a28331234243848d991a5065a15846e98419299d4f3e33b865b023602ac03853af860246629d0c3612ad54d5611e8243048e41ba98ad315047609048c45315a11e08d483e52fb8b3e0ff4b1e52f78262543ca4752f5838a02ac9e3526d888a49b23a3c1c7087e4bec3a38426a4f301fc0c3833b016947fe23493ce9ff32a8422689f4874b05ac1d28432834b1314ac340e9898e373a071c0e3034a03a2788c28f02621a42786c5dd26320d6c3064ef9819e4fd45424ee989720be4a8a4ed7850a4dca75fd355267d057613d815c9d47059c9c092d7033606741aa96889d0307e404895aa9ccb101423d4e2f8a862a1e31c8a872c99383631c93d52c9920560e293a090272054409802e9bbf141419646dd8a821b726d2d3af038136767f182031ff135be25c9616925351245d585251a6114c6255849d0a611dee24a82e28eef49e40f3471d89b213ba36fc5490e391b2e27c852a8cab4fac153463f83a601f431d4327864e38321c1c1d125e90c9e1c18ea31a6a0c9a1c1c46508d61ddc7328d6e864f35bc6d2803d0ef60e0c78884c50dbe18fc76b92530d4a1bd41938ea31b3a0aaa193c77b007a494c34e81cf08ce11ac1a583272ba213cc77482990d36047c02c463f87063c442628da500fe0a5c31f803d0ef6073c929869d0c761b2c02d4383870618fe0298e2e8707369401e81cf08ca11ac49483311d023b5c14b807f066e3a8c1de8ddf076e0e0c3658ef905ce0c0431f81471d7e1954a814e81866200f4233846b2b4e0c9cae883291e1a127c774801f09820d0c97b8e811d463afc38183b71df20164725c3cd296124a66d291ff1dae56fc725807d1cca3a8c1d88ee9053224a28ffcda5052e01fc7328ea3125347fc3658928a3ff00f43bd81cf0c8e1a946dc80589d031deca7d4e658ef6131ca4d8d9d85f20162612c359292d24a61de8dde8f3f375c3cf960e8ef73a0410782111b4a18f478646cb81e603c436546df8ac61584365ce652b8e3ba2269c63327c10e6e494892b0442249a130c5610735094e25d8db9184a558a124d31524a5057611085a10b9a18bc2c591ff0d961e9c3dc8d030492430c2de85fd096a094c36f8d9d04c609840d7815d040e1b8c2a884d30082494c352869f0cea4a1c08d840909dd094e2c585cd0c5e08848ff87b90bfa17fc2d087a70b7a12d43658d0321860fd412480410da6094ca478d7309b206cc09a86e30aa21dec9668a968ef7112c201811b0ef613ba8ffc6cf0db647fab60c16703355afe066939ea6d7071c9b556bdad625a7421b56bbacce3a629f9d3f30bfd5ae6b5884b1064a10da6b3c5730aea359ab5bc1710bce09c2b4ec29f09925a72b5ac32108615ace0df83f2887306ec21c536d82e24db2b58c5df0bc612c2b57c39d19d55ab626285f70486)) (q (ReplayFast.packedGroup 6 0x501414e829f24ae06741bc81551106093c12a88d11212224c0f7881c84ab167c230863525b2150c2a0888a849f04cc2cf846110ae21cc3ec88670c6a072412a424d910e2344463824b8c6a58da0edc1330b3e0d9c016801d0252107c21281db038620c442541db8b3e04cc00e802d0252109401484a903fa17ac095829b0542053c33c867b0d021cc436687b128f2512c1e385851c4e170431a87d510e60a6c14f824d03ba076c125906720d20ccc17582ab083658aa126c29b053e09341279051209a0a0c69d424b853607740ed820304961de417982eb1e751de614d829f2a321dcc3bc87250dea11bc15590928fab135c14d909720ae0bac25c804529b20aaa212c12b05360a8431b81cb084a180a20fc01d005a04a41b381171062212c0e58117083e1f52418c415108620c401484a903fa126c00e80bb0faa4adc03788452c16564c1be8534883f160408b8835019a0a44099846102560a6c15083c72a82161442485b90f621d840db841f08ed0d9e1b3887b09360d9c2568599005a0a6c1508231078e00a425481fd11360074459802d02525014488881d03de443c46c481d853e0a8440e885f10ca106c41c4865a2de08f48a5485fa2d608f48a44839a29a08f48bc481d853e0a8486790cd0836434a3f7c1cd1c190f4645b84eb117d0d9e256849b0b3200b414d801d05420d9c09483c686cf0f4404e881d06ce052c404887f0c5e1f740e480cd1156150c9c84367903a0f4424d801d0fde00a4ad184ad0b3220e42c580bf280a243404e87f310be245423e840f06fa0d9c47d485f912e10f461e891a907300a425481fd0936457487b82070a6647aa40ed4050fde12b424d85990952128c14f82a110be21bc435858b23b2475420d91e487a3126c3f78029095207f40ba84ad0b3200b414d84a3033a05941198fab2bfe217c43792510b1647248ae91eb007e0f423f7c4ad005a00a425481fd103a217c13f828911421fbc41c481d805212a40fe84ad005a0a1c142827b106221943f7c165046209b23f1c1cd263910962c283c6861b1c84384830d2c624dea070c66501c10d9e23187e9102223b447388db0fc62374099862f0b3e150406781c90b961fbc3b792e50e6e1c84a3c842506cd1fbe14888888fd30a6c14e82a110da224415d87e9103a235403787ef11821fca46ac29b053a0a844158827118313acae1841b2435207614e82a11f3e106c7cd47e982561fa4484881d0e0a2432448c4ad093612a414d84a3053a0a8440c89030fca240447e806f09d63eb4ae1486d895a126c25484a3053e21b415d881912061f94480806f09d63ea2436c29b053a0a7c7cc480fa472244a405c0cd1121166e0678e2284ab1524aa3412b805a0a6c00e82a107ea0f0409483f52b4612b40168231286a21b41fa829d054250941f694e3259a18ac14f81bf06f223dc31284310256166c405882b118224340a588d50396057c11082550dae371c44b480b90da0fd414e82a1284a0fb4a7192cd0c560a7c0df837911ee118c31284310256166c203863710162074404880f051e17541108d730da61db42a4880490db0fd414e82a1284a0fb4966812b095a00b424d84a90536128c00e891511760efc1e0858502264984b1789170252229ca1a88cd044235cc36886cd1a0609dc436562f85420a6c1fa83bf095a126cac4c5eb0b3150961fa94252b124b3447f55d187ea4b32ac4c3f5259a5622a12d425095a126c25484a31032101c4815589903e100448a542587f20fec41548f791ee509440b5555987a1f92aa5c2391fc94a2e1488890a4830aec9c952398a862242917c33723a9480e0558c3ca1631bb485851ada346400c19b9194a33f06f43165197842643ba88bc045098e0cccaaa846e9baf4a743768dd6a21f059413650dfab125932858c4c71bad42b600987150635428e263954aa057197494e95209f5f090c12090b29f4f58bc7d391f90676406a7d5c49b095214ca7d3c333068240aa77ec29b053a3e3c9458efd05420a6c901829f23f2228c256802d116e08c48c682212ba2106c9034efda516228c256802d053e0a8477e910f222e22dc11890df0442574420d911c9dfb4a2cb658fa7098e12b4016829d116e08c47d5919700aa3ebc0898efd00e6540c0e48131029e19e436782ab23565004b3086ec9dfb0a7c8cf84c7093612a432d86f71b063bf4198853523593ebe150829b07813eae45b88a3053e0a8411d82212ba23eac85190ad083642c27d5c8b711460884ae8823d053e0a847d5922f2472106c9204fab916e228c11088c7095a126c2cc84ad005a08c400e943502513e9e94588a3095a00b414f82a11f563e9c45b82311ee20884ae8841b1f5d5b2e01c80451ea93a9e7538074ad9302fc3de56c788365312af6c4db2bd9220e147829111055aceb598378ad8b126c2548534ad870334b54c1cd01c959be0e6942fa85e11e2b1ec521278d585e9aa9314ac23499c3af8478ac071504af5c1cd26ad509620388faa71704c4147938b2849574614f82a1118e4db446e55abab56245431c891aab5718d431b8912ab4712b424d95a29e473c9c7918f20ab4f1504afa41f3a8461a1c0f955898ebe499c62e5587842a3172091c403024555de3c9866b01c53eb620d8facaa830a7c1509582aa1f06e40cd527fa2ee478c8ab820721e145de8bb927f224d) (q (ReplayFast.packedGroup 6 0x1f8439888b511a6203411487d7118a1fbc23e88ca8fd7464c0088ffc8fbb0cc40cf819d24b64f143de47d783b2075c12e8f4107ea101c96688ca893707640eb825d1e821cc424d87e1119e03342a1886311a6203445a8635039212bc4648229118a0e0446584070fdd12be056852325a9126e013825d1d46126c13b84a58e620a44257849d095612943eb887110d221bc3fc8861019a150c22f87f28937009c12e8ea30e620a443ed88a9114a03342a1845f02be17540a588070fd62272015c6390935009e40581d903ae09747a08027107a1cc401588370fba07640eb9147101243223eec1ef105d00ae015801b0251009e40881d903ae09747a08731004e006c3eb87e101761f72408c731052212bc0ec849d004e12ac252801b019a0714405881102b202ec409886110b621bc3fc82211cb24bda409c7dd0e61204640581d903ae09747a0802b004e006c05d886301523fec7e98129113e08ec7e147dd83de1f72407c23520bd1e7621f879c901707640eb825d1e82202a404c23b20c91fd62a1863918664c0a3eec1d903ae09f48a38fed01521f7c11087da8db303c411d831088eb08f48ae425d8e62076424e84ab03ae1fd412e88bd08ea443c45a853310c2148413f81ef22b511d63fa825d1076127401384ab03ae006c29980bb10c20a24aff4275880e11d212ec7f50e620a4440785430c621f743ed814b100e03342d081c9101209d444f85cd102206bc31187710d8a1b64981825d291d20463988543019a072413a889f0d82216a13ac731052207640eb827504de09b440888a490131fd440488370512216a404c1d903ae20223eec49d095e16640ec802b03ae006c3ee94d30252202688788088fbb1fd424e84af0b32203c0ec84ab03ae1f74887881302ba162c29988630a4247aa409c73103b2075c4698221228e07bc43a47dd83b200ac00d81290fba162c9aa884f1052045c825480f91521fb439880cd03b2075c4118919039205744678275221e09b4483884d02aa117c222828727151fd63fa88c3123a20b40e4891f0e62033440988d7101e21e2409c6350e62150c14881d903ae09d4137826d121e20462e3815508be40c2407c82d123e1cc40f793030d861b4ca478221115d202e405880f10c60a0c41e480f84ee09e4417480b90b6227c13e88369013202442d889f04fe22ba404c80904f60a14431480990f209dc46b4805855e0d7a400c30706bd1c1620487048ffb11f41c347f38baa057c3f5c1c90c6a40c23f2d1e521e208f48c147d987c60b8a398c853110222543f28731110a07640eb887d0442057486c914711321f64102888f1ff6009c00d8ea301751fa631885210bf91f96398888510fa09dc42947d98e62221444a880111020884a0a9477291d1cc60ec81d7221e20cc257849d10fa3d041368899037606f414387310fb216643eec1d9262a43da3ecc01b1d9d1cc643e858b112909d60b8827486d3101ca5b42bb85761c6c39883690c3a3b6a3eac6371d751f4e138826d0ef3143c06346cd82ca443c139857f046104deb28813728951a0666a8af5088a332233dc4d9097613c21c1c4db0705170601c8e1c84eb07640eb85e704e912b60e3844901564c2a254c4a91ef60bcc8e244a985da0bac7c344a389860aaa24dc1cd278d10961af8386883f0be48b243d180723a9a1b3c6250c150a86907901f067647f214fce47264e480419e9022853b0724ac5429ba00a0ccc80342559a66474c8e3833323c50936a428074845318d42758fd683b73f9cb10412b839a3dcc0568c60805b4a64ab140239f223e7c1758fb6803b04ac00e882b0fe6072444b80cd004624549668415081e23b4481806f02664f7a011c01d112e1fcc095891b0fde21da00ec1db003a00b4011863706ce0e2c126875d0f5608a42c2860b053a0a7c15086250c4e5aca127c1bf06f109360958f191ee61f4a114c12b0b7e17042d083d083b70074208812b1df900760168023003a0d9c09584ad093612a425188191dfa105c48081cb2a8223f431b8f190ebe499c3c781db120218dc1148515293e2232114c8ef0876240414d829f0f7a0274aaa888c83b70a6c14f837b0fca23cc06780e528d202749d4402d8952128c00e849b095a4bac40c92cd082a236c48084eb06ce4b3420a92eb11b6550414f87e5112201bc7d44023803a0d9c47f881f117604c4aa0890502561fac0e480230cf257bc47084111df9008e3f5880b08be4a2c367864b004635cc0af821f286a2332014c6371035008e425928b0fd6056c405864a803b007440481330256008c45392cd082a228c01494270fb900a6451867f0d021e3c3d888ab0c6a595a011c13302560a6c150863703963a6ca458585045100760ed801d103e20143e9812b0ffa1fbc413401d83b60f2c1b392cd082a0934011801d005a00a4409829b053e5b14b64424d902255043f4837d102d076e0958efd0b3e11841b3812b093612a414d829d053e0a840ed8255078e066c0cf858502aa06ec0b2888329e218342e3862706f2093c12684152b5651443d887a70ec21dac78c880e849b220c2cf84610256093413b841f0c6a51443d386db0ed6098c2a1854104422f2220fc12b112622fc47c86df11cd09561b383bb0c1e095424d84a929e109561b381db077600a4254860b0bba0804256802d0466189c2e3860f0a2a) (ReplayFast.packedGroup 6 0x4a1cad68e7b1d1a13bc6ed85211b1e516c69e81171cee106c59141d98c521834555833108ca11a422d846708d634dc6fd8df701ea385414982a50bf207643768b2916362c445918b2f165a1a6c31c85b90b3e15042e7874c80b7016408f805715560abc17380ed066218a408983bb076a016c12c860d27c209746a88dfb1c12360468b94911a7a21e4a74425d81da0b9c089825915560164314860d077611a41da805b27c20abc19884651106498412e8d3d10ee3c042a28211040e38da2a2ceab1d1a39ac11a872c86072aac1988dfb1bea03d425c82a500860c0a293caab055e0b9c1988db51bf6381407a80f309cb010c0908735054d09861e692c284bb36b46c98d87040e57da0efd3c3001e09820ecc4f709f23804adf8df081db2aac02c805710ca03b40ec81df0226010412e835915560cc41e395c710de13940f18eaf1d56397c35185f30ac6191212ec1d903be044c02c805701da219408f8aab06620d741aa83c72b8e21bc2728eaf1d2e097473a41df80b2015c0ec80ed10ca077c748805910ca015c07681d903be03440238aab0c7a3a3429383591ce9149e2f98aab06624ed402284e50fa21bdc379823d1cfa1a9c3a98e5b075e494c27d8e7b040e05d471b84572b7e21f20efcaab06b6077a12ec629037a397c13885632ca638ec101825b04b9077e2ce8aab06b22aac19881df1d5e3c749da82110dee1a9caa641df95560cc412184e51d5608440ef86a30d421e5c3bf8591091a4be2272d3b5273a55420ecc05701da074402c8865023e2aac1988e191a6a37ec14981d901a213946fb85f70c7a38549588df12b7e380427b869b0dda1df43cc82a50a4e13ac2c644e58abe158453c8e0483b337ec70c8aab0662044c1e388892b8e1bdc6fa867701ea1d2a076c05910ca06f427280ed1b02016c0c1811303322aac157862908ca119c0ec8af315ea10f457d83570c0d076670c8aab0c52119c6a882fb1c120eac1ab834b10f2181c70a85f3164503b655582af01da36c402d81d907563bd407985451d210766232846926223c12076c05915560abc232846901da076406883b9262236820eccaab055e044c123804103c61a8c3cb81d92b8e0eac6c594d11b4107662328469082e0f0a076c059023e2aac198846508d206f422d805b030600f4089824703320c440f1800d01e203bc34e86a50d4649cc33a86610f2e35240f4811d0e620a4406681c903b203b458a8b130b25139602c8865111a13947578d9300b6060c0898247078e0c44ae3886a89cb223402c886515560cc42348467276a1bdc3539551111e36c402d81132b761392447c243048e016c6c7488d9c3237ec6c0805b02261e941e395c71be9222e4ab894f087a25422cec5f70b39222625c80432555221e1fd8405198d2216aa884c7273a4ed2441caab2b7e031c1af48818a8218e49b492df0ab121fe0678541272121f620d8e7690f70f0c18383c690f3380420d8e048d271a4c9d848779c123a7c7318ee5222e3b4a43ac1332919107620e8a6e90e721cc584843d160121ce21f844b19e121c64278c3e90df13946f58db5047a3702272c4e51ce208ec70c486d894e126429a486b81e2397a434c84d18b5219e00a953290b7015442d4865896e12ec70c40e1839203820edc1db22623fa410290c090c718cc9d348618b4e524a42fc633261a1f0c3b0847290b70f340a380f3081a1cec37c872529cd215e0218333054d13fe27f902b24f11b262b184bd0bea13e42c8879925261b248cc402d805a52c22d5c4c71a8904ee2d5813b07d91f462db82f5054a1bcc3778797250e1f420b8c1710bce5674138849110a74b249b6484f986e30e42208c50909b2b542228c509097086c30c93b0909302a49dd48458c62147ca4f48438cba52e2411c31d07191e0e06688228e470734066863908ba150c391871b27921b1c33687590f124c0c10e80e701ca593423c949f0ab6014c019834509f212d417d852b0efa1e0c94992730cb21984ab3942900ea52e40ac8f10907b1124901483b873a0fb2380c13102661c0241cd2e1031d01860308d52906f1114b19483581561a32419d4cd065a1434306483187764b32417d14721b2081c8c3482da1ee08fc86c482b81a65442414c0d9005d209e1ce95572859208e0e693408b570fac2d58230903f023c024929a903b18c428f942081c3033c099806f0576038240dc447222920660e4806f258e57e2380c7012bd9205e01a954289bb1374b244813a5464c2200ec01d2d79204600e96b8901b0074b58480b803a307a404c01d1895201e00e92dc8a77007429d402f803a00ba258c01d09611fe62759494861b110418647f38aaa18742dd430d8a82147c31885cb061a1f0c2fd47f19a4e052a3f6c1832c951f9e3188c468fc3072c73247df8c6a4bea3ebc5db0c0d04d609a964e834b00f40d243a7898e35ba0b5c16b074d028e18080a28e6300ecb1346e387fa47ba252c3ff23d90646142819089370a1caac425d83a638aa0ecc28f1c49075e06c95dc804f1f5c24d802704ba1cc40ec81d71d461b8c25288bd287622a2371c6e3004e097475187d709361cc40ec81d7094a07bc8a387db1172088445247db82be4f8a371c7310fda150c37186350fe11b8e3eb802704ba3a8c3f385d508be126c3f887df0dc61f6a3ebc1d903ae09747a088cf10c6)))) (q (q (ReplayFast.packedGroup 6 0x2b962238d8095bb2b9457d815d15b936063199345297935be31994089207240c2c94d5da7022e7a6a9ca0116fa2d6c5bc92171691354687c88f30482230a6a2cb5102963b1c4fd4a65a1de29948e04d3f8bb6164a69ec6270c1934ee7c382ef1ef9243e77695f328ad21f626e890e8d031a0443e8afb087e333a69bc2051ec134d67ef820921a517a610782031fe909be80290e7040a45420b4c27302d22254137416fa2ae403410290f082db05bc0b685e888d34014809900908d23f4a699d61f1a663fcc1018fdc9a67082410790d09a0718cc9a344d38896134a678c0431f7d331e2d684e091f716b447d4cb3a2e257c481b4c5198a20844628820722b1311e6238f5a96472c8c8624b7596ea081c1089130988f311c7b4435386a64b6a643c0452341319e6338f4904163d32633c20704223d82628d63921a9312eaff8d9d0412083c86b488f9fba223c8054c4784063e2261bc4c7251930ceb039172983f0abca794bc985aa00ba5bad0bf04164302591d1330406450258fc50f03f50e0e14a83829627143c2c9488da3ba22348904b11829628bc2038c3896032c0472b41f983f223843224b09a06a4464102916c9173015c45c81c096030cf492c4aab9962162c659406380c6202a53cd21715b9277e0ae8a46929f07244a84915922a315a04ac0950401251e51195df1819244661489111959170e31a85c2923f18dc3178d2c923b130c2639455225d246e199922c92331484708458f8b1e112c21e8b1e922f1cc42994915952e045c592491389924f8429948e1803e2382347c1170d1d0da60e5836891f3321c63388f9185d24466318a5f242e32c246ec305059a2372487c05705c5236e46d814a921b16044c94907920e3cac17c902492133ecc90582f9248502f605e952c920f405480f82f31e5104ee964813a920b335447fc8ff19b5240e8ff85ad096124062258ace91ff30d4535921718d523f6317883691f70b4c27048f982ba334a084c40f021123b624f88ec91ef137417048f391e642647a182ed213d23ce47982f905d63cf2479cf3b05e6424212cd4d704b123be2d08a448a1b14342c948ed894e16ba473cf55223e0be487e48e1804a04fa46ed2cd071104260e086b3027e04241e348db947231342c08c5691b3277c4eb849b12a9235e2bd9264917f403c45f900482434cbc09048d5a4463b2c7ca82eb1f45107e7b188d5083e3d9246ac2eb05da3d9a29cc5390bae12c2469c0af015a251a461c4a9118646ea468d0391e5a406a467c60b0c4a138440348cd811a1f4c0fc48cb812e55e2464c1bb0335231e208940c918b01241ac8a3a9187472c17c8f7c9183091c8c748bf85f23c9a45ec379071122ee26583570a6921361ad838686bb01241ae80be88df432487890eb21b243b4426928108dd22e61f282de916f12e471f48b5a1e60be47a648b386b23f6a457c247202522ae02984d92a3922a631680be914f056c2e593f2914b27f44fc8a01140a1b7c50348a387620fb2450d4cf0295227e04d802e872713141c9400fa53a1c949e1800f072d227629d83ec913759cc20548998e7e102a0c9c4f70325225e12391de912b15ec1184893885e1da2448c3ff1a391da6286832e886f203421b41df897a13dc14b841b0ac21da4249870f0e56077a447c211111b083c81d4883a9ba2df45ba83f916f121f6225843d15e521e604b832c905b585c416904a88730c942f1843906f121de1ce96b490e7164c02b8d5890df131c9da486b896e49ba432c4c32671213619996c68bbb177430547d1812a07023bec165032d0cae1958b7b16e2147c5bf432ba52e32bc2928cd886530cac194850d086901860e0880b0e95015e02b806089bb015c26e474d80ae42a23a5c0571d9d1cd602b94488e63015ca4d46b380ae3692322c0571d0118f602b8d3e8c5b015cade457d80ae15f2314c0572cb1173e02b95c48af7015c2bd45b980ae498a2d5c0572881042602b81088b3b015c9e6400980ae00222c9c0570c59070602b81c08a8b015c2be8ec28a23144404c834b0655149ea23887282ef03bc0bb812089cb12e4155446b89b61a6a234c5610b55119e34f92872a3111960ad932888b703c42724457941a485c5b243e9806e51c4976831086c7084c1a195f6864f0bdc9d74311806e54a2181c6b305550afe012820084bb0bbc0764259926e24cc1fc893a83b300549fd405780ae0c9a0dec2f9231d047e94e872507d103d6426844b087a2b4a076c3cd04c25394a5540d199aa221c5354085ab9e0cba02bc0572b71016e1b18ccc80b312e4957405780b6034402b81d100b22aac15782e701da0cc4234846703b2132408f8dfb01ea12e415286f30ea606f404295ad0aee0d942f582bf10f2115a0decaab055e0b9c29395c70605047e076805703a2016c0ec84c90a2a06f40cd80d100b20b9c25d82590976047c2c28aab066211a423382a5231e1bb437986ef010a09043928753250e56b42bb83651cf613c42f582bf01e639dc20d8457089e0e5c0be8e9a84b32aac15782e708ca11ac73a818504822a945688ad515ae0c441078c53001a4afc6ae41d9837a066c0688059023e2aac15782e70b0a18a430693cf27c2076412c8e751d56090410885f916ad0966314860d037a066c08f8aab05ce0cc4232846908ce0a94afb918f0dee1bbc04282410d4e) (ReplayFast.packedGroup 6 0x264a5e5d49f179516fe31b85bea22b0d9c69f4e0d8072010c79a489faa563834264969d2bce0de2326c64d28510b46168889ea22306ec0cb510f86e60c2287ec0932af143ee8198308a1c313ac2ab8e870b8543761ff8ce68ad7061c2fb856aa1b7527486d95d915f5436e14382791919435e66d828715f1434e84f90f28c9300cc89d915122fa46f48df80530c9140de81b91d6a13f43bc2db90f68cab0e9c15286ed0dee4a4c331909f0caa552a868d26125920f0244fc127024a202c44f50bfac3a494483a8337217e08f48bf50cf81ae0de27ebcfd7078d20a641489f6957f2afcafa50ad923e18cc31c8d3090532cbc58d95e11651035e06b882880c7018c093819ea0671cc4b1185929cbf4ebc72f9074a0134024afb9074a05308f485685b72309406680c833320525ab4819501f9fc2221480f50cd887e29bc67195e119dd268e13c81871922323c5ea802b1345397e9d78e5ea18f060482c4cc785ae331a862c2bf048643e20b5c16b045942fe9179012a15b128c261943ca15307249f2509fa1ba4c1c863489f85a20dcc1b5889ea123061c4685079900e182a83ad0e722fa08f48e45069a82649942bfc57f287d419e0c0903ca033401481196ad2031417e1d384c50976485281dd4b5086540e687b95f7239123ee31388fa86eb08b43a6822f020e0dd4ac75037a3a246148e2911721e540d67c291c305f24782818c33b068246f2815d20f207a0cdc9185025909e316a80ec1cb2b4d406e0b38432859f0c241678388a02b237418447e59b3a1f92804c235048657dc8ca50079eba08e47a54ff585225afa7f9c0ab01c53f9e82c824522593f8e2db8fe08cab00fc0c39006846f3fd47e88dc1054e1bdc33182371fa63e8c80442379fea370415386f70cc63f9c11b8655030a43827e8cfe31fe63f427f1c2411fc54026a5c80b500fe454a803d4b9016a01fc8664fe7a0a23f9c7df4ff59c0a33c46e04ff3847657dc8be4fd1a09657dc83f4655848208dc6e08fd10caa431a7f3d27920ad3f8e11a95f720e13f66594827b15d13f5e964882c8cab1954a5c4d9d9b3a44a411a91b29f673ecc7e7cfcf047253fa7e7d1af046a448a7d9d1df230208f48774fad8c4a18ac48148798a0a21e27d5cf73281d3e9626e84b09f4743c482581831fa50afe7d2922523ee0bcc90a42698a1e09a415f863c9f3f3dfc17c91d09e2b014c26c8f149f3725a40558aac9f3326dc0548b02909307344244f918776183a7c6c08906f116ee31b85ba8b2314942c84f69808600e479c4f31900e18223e8c0910fa126ae081863c8d6b1ad44d54f2991aa241c1a283432a01234e16e82df093e556a468c8d111a63cc417a8f2891a70bdc17d901e8d6b234c35a456b9fca15ac8114063a4be067492b806290c704c44314f6780de073498e87e098cf4ad4ac880e6988f319c623413d869e142496940d9827a0364af24813902607aa589cb13108d3d962238d6e9ec712441af4f6181260cb27aac09303813d2631284e09e8704940ca8057005d3cf60e289369e5b07340e3892095cb14942e68ae49e5711146924f1d951a2a6c1fc8aa09e2b4c7c2774f058b2a165c2584efd85f24eba77ac10704613b3e78a8ece9ddb0bec7c64ecf9d9e0c226c9c5db1b253b9617c83629dc3107c10388d49db750dc6994ea7866a48a2619cea71866084410391549d4f3a9c8904ed3869e02fa767c59309ba16ba765c9e71bc6278a763cfef04dd3b0e1ac838c9d770d6c06048998de616dc44c4d1d9a5e100468e4eafa8d24b7c54248378a4218c441b4eab859a0e22753d0d1041643ba74fc37b01813a5e22289d09d1b0a147468b189d2314842ab4e8d8c321fa2740c2850a421fa497f85569cfb150cafa4e7b821609ca73bc107046539d67f1818120b539c67e681812089399611d917c9c8f083c8204df5ac02479a447c4a71be90b8e72382e2911b2234732888e9cd7410c9778fe29ccb08548cb4c4b9f9e312a55fc5430a822afa731ce5b1cbf090c11a91949cb7441411c90da905b534c4164e599b8e43ca72bce57203a06147e24e57830e060484b445b9fa6436482590e708b643c2723c6b709b9125624a93369c7f08ccac7863c9c7717e489448fb91f6201a252c635094914ce26487310c0a14ca22dc18308b538de25d93bf24a538ae2ed876906bd3896aeb81078216041c0e04e198a120cb2286d58f0c511426284850c9c2b19ec25d95729c1b1254a864e05808a3812704c63525e933c601f8cf09c0b00f40208fc49c03457cb5b81fe8b0718ac3138583101137ee5c48a0308022e02324c07d0c9137de2a1935c9beb12642994df189921cc429a4deba0ea2eaa6e3cdc7048208d483c4dc7a30a08ec8454dc1a1b6413411b90e69b6b36d46e090ff06763f526e0c333066e3f7a6dacfd921f60d04888458f88da163a43ac3fb10e91b2611c86c889ff082427f4db1ab2e3b820bbc03b02ed2076220881c8ff318d43fc491f8c6a247a43bc1c72551177e2f188768873152c21c416b8bbe05aa6d6c29721591dde0e887769b4b18d4a364da1851e4bda041c1d301051a3e0e1868e9b3b090c11c90e09b271f5c1da843093bf28dc54c8a5713be2a6a56ecacd15ba2be26c7cd4d210e43bc11d91809b17303c5e68c0d177a05745ec4d878c5e162c2de48f991f233526c0c53b07dd)) (q (ReplayFast.packedGroup 6 0x11842318cfe8e33506c38c8cfc9d9f112c22489bc9bd725444a4844712ad34a692b90cc8bf718bc2fd487190e2213c21d8c5493db27c44f689f48e33506c59784491a5d18061a486010e321f0256ac447089a2b52663ccc71f46060c6944d35998e4222694c23b1ff5331e878823b2305077e19c81de90ff18c443f46c984161b22070c3ff01c1307e2d6916a8a9b15346634ae788da42b2571c34d2949229e28593309127025c4494869838a4d32419c445114d1c36200870c9053023c419401d8992007232acc1f262116266949012885b101c21f8a5485a32ea45cf844515590b3ead882d0820b2d5c4148a1081eb11d4167835706120d6c1c0837b06620b9c28a80272a8a04141df92c91a6a15f46f5812903b2346c01895b5085a487416983e70e6212c429794370b1219540b78d3310d203d232ac95b15ce40722c4c7e51f66516c32a8ae320ea49445908d290b1616dc2c4902921e534a68ae820521ed2c866948b27165e10f45904ae385060a145718b2e8cab402441482390caa517c84f8ba6885b15f43598545085a3b3a6f5d2570c26049c46d82d50a8934d6a2990e290d3052c573816f28b6101c4344ae79bd62b9c5a6960316a124360a58b51080e27ea2f4c95112a624344a5416f8bd234d40b750e3aa12549272dcf7b15b31924802498fac363d3223ac41508e9236e405819c88eb0b3c15782cf004e11d4297950906ce182c403830509c115ae0548ad488eb236c87d8d1b27de236c87d8d1b059e11d40a5891f286e10441d7888f0226499428a83f506620b9c1a6898f0ad6459481b8ae715b202a47918fd3037a4012573cb57154a112c5a8456b8ad62b641448ae68ad72d5c552856b1d5511d646d90fb1a3650dc23a4829975e2da490b8ba88cab517c1438aac88eb236c87d8411075e223c08982cf24ca0cc41a6865508ea0a0c14288288cab1f94173900921c60b9c89686551cb5346e00b8d1aa1f743ec1ad82cea22b058c0ce50fb860a018e013806288eb41d4928846f040a11d48a350e388de41d2866c09b1eab049c092802e9e5727bca964d299e56112c21f8d289cf72cac59389550fde2b1246dc2cf055e236a56bcad515ae2b44486c4ed2b4d08be1188e7b045d236e1fa82cf082251fc7eb838f0296236c48686350a2a0dec1ad901d033e3d5456c81c301524f1c5de9055ab4e2eda7f8c50726613d5651c8927146e38263f78a1295cf2f0c62f89990fde316a56ccad515ae3d5455a49a3a72e4f02221c44315591f561078fef04060ccc7f844ad8a0e55ec9d942d184d2164a167d50b10da14dc013847d15b20b3c28a82d10faa11f42088e0909da12b23eac47d0faa542c4368537004e2b64167c309059e0e242ed82cd22a51f563ea886d05a214dc2ee83cf2a12445420a8411075e0ee41fa81130a2a2ec479680c1217e1f94173905503b6268c83a9251206e11bc6438f9909da433473e8abc9347268c13b8ae6a0ab2ce45c28b871eab150c27695f49e5b3d544708dde9763141c9d993311dea55ea3eac47d0a6e542c01387d515b3132c83c47d585a243ec28a8e0909da21b429b84ad08224fac16744ed83963cb2256c14b1c1218dc8a490e308f61f5482a8bb1095a455c3ae8ad92b4e39f439984ed0a8e2ee28b8c231045e042c98d51498296382431b8b112292101c4f28a3925ea284a8abc995177e04ac5a950fb8a6e21b441685dd045d40560548b4a928702b44a14f5590f23d546ef42d18a6e0b4487d80472a6a11f4b43950920be0b4487d8047017e02240ca88670d66104480a50fb85a254d44368537265643ec1ae8163033543ee1e383c908220ea280cc49f0b5d0b4629b8ea308fa0b42234cdb503c61a8c3cb85e908d2083c8184469a03211a22f4c5e902dd42fe85f91571b690b4629b886d033e4994a1a93b3004e495ca84819d10f20e2416883789d5727ec5a894af168d0b3e87d8309059e3aac2d7501d93f62d4c5a8901d169945be21d8a94a0ab28e473e8a129f5f2c9c2218d24983b112421d8b2097632ec473e8c1c820f041c1164897912e3ebca709054a2db4d8c1f5516b85a60faa882d17f23aa08f487550cfa11243c412391e48137058c04d48bd8a0605a244bd087112e43ba1eec8bd071908ae200859f026608ac1ee505f804e0c048678388917b0c0445e43a7a0be0e9c88284b7220145968e1888521e12b2683f8247239112b68b2814b1c122b24a2181b109592b264f28ad5274a2b22571cae3165145964c993a51309455e1218235235945563a98458a07743144614c198b4230624e1c417271e40ea4cfc99f13861b7c4e54f6f85d63dba8a9c3bf020a0ea24c7c993124e21d44c7514b881e503263dc1c9278d251e4a3914b18f6289a8a6d49f0d7e4c0a8a5c9472bbe578a8a4c14b1326101c49340f581ea2662429c853045d036e02f80da8fab052c704863708f61d746d287ab0faa3072082c10507912b8e4fb921715c544ce30c935694f329e457c490d921a263a5e5c1cd1ee63a6c3ae875f0f561e3c2df85a117952436486892691b3236449d4fd99fb209e4af44f2b9e5634ba898c1c708f544b613d82791051448e8e18337239d438e8918e088473438c8798239225944a647d8902a24730ec73e8bb4a23318d42ac4c7b87f2101c50f4bcb979631ea704c14b177a2b5462b8c391c12) (q (ReplayFast.packedGroup 6 0x183c0b192cd0776049409383af25d611f4814848f0772009c23685eb02ea21b41c383cf01ae018400f83d92a120de415c83a7217e36d4150814b1b5211a448043a7874e2dc4501896117022e240e4806f0dd10e9e1d388bf02de13fc22c84750ea600e4aa7424b96e22e045c48b8704962ce227fc4ff185111a61d390bf09fe11a2480cac91691123e8149318870718aca848df11a79058e9668f0d0772058c1c1837d07020cc423685eb02ea4bac1dd9509135633f423a87e508b21d4c3798e65074e123c11c416392024b3484283831062240496683b90a5a51148128f0d033a058c198846d0bd605d422c87530de622fc1d3803925550e0e1c1890186b619267c892cc8ad300f4a6590e287070e0c0ce92eb259a0e041dd8f0d07720df4198846d0bd605d44d58da9074e12740b184590eaa1d4c35386f303c621bc23a449d99fa428c23a4383a59a0eeca84416382c605bc1ec9645012903e65a989fb1662150c14881330b3e0f2c20381cb0c6e11b422e8f191a8a4ba43ac875f25ce1dac933878f12b615a42a182910396527c0668e2f2606039cb54821d09ea388c25a807d00d603e41c14499a286430411e91348793132c11b849d1d76132424c92cd071a0cc429783c90226346c932943714f219244878d5312023ecc8488eaa8c933b6c324816f262248743404a798242192453c4aa3829627ec5a98b49166220644ad49e196562cbc76b8b26927f15042a18bfc8ba72b642e9449d899608dc7f784c9093a1264966819d0c260e2c0b1819f22a603647aa48d1a592521ca0c4121824227822b1c75f03624d9a090cab1127e234455640f18ac603c4090493f927e2abc23e8aa915462064558425f84be4c0a552c13307fe509a40cc0cd0a86206215dc0cf256a0aec33248d193c22a9c90b8aa48f3f1414a7c44ff989605bc29b85eb0f3e13fc3ea8db48c932344ae58b09041e082432482fb21a9445e28785929db73b6c4464e0589f207d2678ce0519e11a4e14680cd0d25440693480e2a1f70cfc44250e3807a494a866c03729a92136af7941d291d1f661ad886709922134a858df129ee1f641bc501f85ae0fc2729c2f71ca53fbe1ad8fa1a59a0e3269dc3571a753c8e183823693d327a42268a6a9ca70ba47d04d37837e0d6c426838d0a6e542c96695091ca52c26ae588d1041e239a4c7c04b2ae913fe45f84ff02dd22fe7918649931e083c69b44ff8c920be444280391612444c80f962d09fe4352324cfef0c9222fa5b4c22916d142b69cd8af887cb0f9420b50a597a62f14ad78be4a13f0b3c95e502b8c6e40aa842c3b906bd116e22d8b4aa0eb150cacd450f8a1e07f2837c3411cd540d692f93190c8922be7e188af1fa540ae31c8baaa03b2ab45058ba72b3e2d8a79ec61d010109ce19c91f8820f041c77a81650bc23cf4139477b8ef60ada564c4eb16a5104e56490e685cb0b8420982e49eb33d640a390589e633cc49234b4196824e4c5c84faf9ac619146b185aa99fb2d244fd8b4f07fe2d320efc92919fa148467c41d583aa135c0ef4ad995b23eba803c14720b510de9b0963b086d3e7e224820096b309ec4ff8b6d16b2485c5b74f77881e0b7a5b5cb4916fe2d6c0ae8b6a94f32b344f48a7915e93d4e6a9890f1f1d3d46ae48a63027228fa792cf2500223dda3b4c7d70ed2181a2bcc3e709be15e42d746098f0a18227a5c4c12572376a7a4c2f705ea3d622e1cf2f0b850a8681595a1054110be04b842f233d3cf606388cd094e3bd2135d19f04d62c4a48ec91d25e13cc6892820722e939ee10a8f4c885f10bc196479fa06a22fcb208e7b1efe3e2c3cf8f7a9cf7590432482f91f3e1e7c8f443f39f5a0fca732cad51e99398e101821122c52b56803823504863de2532ce6521cd24067d98a648887240456a8442920330fc4808c389cb30cfc851491b867e246a256c4ad2b99394e93b8378920f43e420f8205120d393e6e391a91cb12c067a782fb22010a7e086829f0486394a086cb011c9d021608680849cb706ec71245338c4a14ca5a6cb4d169e2d1c36f8b308bc743e4483820f1185021604b842b0109163625b858c88872b6c2248c5a84032e7c2218b8483ff521c0ff82010bc610c26c0caf7089a336269dc4cb0a6e542c83c4c1d842a3f82559c4cb2afd09767a58f5304ba3d422c6c5b70b1908be77a9331045d0b4655982d0979734ec17d82f123952b662368c1d0ba504460df811101ad15160e18f3c8753151401083a895af081c8a848ef8b3e23ba45bc1c91fe918263048f491e611b268e292152322458436492128bd30cfc19a90a4874300941d08d8088b72e245c28a03242e2d7211bc027046e0c2422d80f50c0a165426e8f050a5a237485644759cc641d222dc91301e908de23a83bb075a427c2ca86050b0a17ac208841507ea14541738027176208bc7a090ad066214b41bd835b069a3c140cf924f09a2407422d82371cb205bc56b8e7b0bd2396c15388b70de618d43a98bcb08b12b5e663900920fe4214841911720dd116e56b845b22ca3c7c8c78ad8a03b407411b827705062ae44a28ae90fde2baa80ed01d15ae05bc7f78185030e545c7df50adaa1616bc6f8509f922611d27f1cfe31fc940a602388a886530ca421950259fde439a681c2891a0540261418fa2989f313c1fd8c5a90e321c48124cff88ba) (ReplayFast.packedGroup 6 0xc1420a83bb07720ebc05b8089004e08dc27a84cf10f20e22084c1d50116022400f83bb077204240ea8047004a218c094426da4223ee4176922083ab011c05f826d06fa4fbc1c0840f004e3d5402683bb06b6183c1988883075e406c9ee81951e860ee41fa809d022609c484f86cd20d20752138c60f0c4a18ac44a8271257a075615286e903aa336464689b317da333c61a846f84ee1f6a152d0f91dc212720eac60f1ea21ba40ea8c511e62479c2fb924c83ab247462381d51dd20f440e4814f0cf219fc3679267278242945d941d588ea075413f8c2084db0eec1dc8047017e0d6c48e802727de3d54026860f06624f747a18883075e0fd404e811312020b9c208837b04da56c43668e3f054909b602380bf11064fbc0138f55032a24041bd841105ce0eec1dc835b123a0134307833127ba3d0c1d783f5013a044c1368625112a09c495e82a484db011c05f888327de009c7aa819512020dec20882e7009a0d6c19893dd1e860eec1dc83af07ea044c2c9891d0c1e027444a877904da0a96152846f188e1b243ec81a31dd20f440998131251231f443f8c7488df03e40828e5f08ea2d6423746c9923a183c62386c90fb311d40ea87d922ee17dc2fc8e63225d1b2677483d10392053c33f867d24ce1d749e080e51f56362a152c91d0d920a9437b86a7133e311c6288039236a44aca6d924c933f03e472f82389203105c06c838a9107023c769487d88963a5a43cc58306f1218e05b838c83ab47248dd91bf238e45f48de81d523851f6662d8b57178626643f78c5e8dd32dac5be45138742189431585131f59107620e844722dd1b2e0308d5c8ba3174411393ec8cbf2d345a44095908e02540cb45c59e8a1714850463f9fc63f722f4ce71218115ee2bd8ef48a7314e410982111fd114e68a0820f1fd5037e28280de8a0700f470a40f982962d4407c8b4e89ff23843e844f5811a41a21cfcfad07d50d46281853884c3112c68141eb873e220a016c3cd0059037e26583510a6900467bc90e50022465402281eb2372130427a86a50dea0aac17c91b68023037c8ce80a3234613d434e801120060d640248a3b229e07ac8dc8301253a0e1c1b094ef067246ca06fd1b709ea1a7437c80df04c241f206fd13909ea1a7493995ed00ba46dc36586a50cb243947bc825305e6171423386350b42205c719948e8023004406f8f7884c344e41dc83b3235e469c1778260802307ac8dc80110d96439426084f50d421dfc34e929d0696468c8d9807f0d5215a422293c281bf39b473790e50d9613d434e929d0cbe07ac8dc95712346028c06f41eb89ea1a742f48f7906ae132cabf914f253a0a84801865f070e263c1b0907d03d6467405191a329de0cec8d941eba272014c87280370df20a540f5863f05e203cc27f465f8d9643947378e6d0602037e8ce91b701be119a150c3571d7651cc02485ed103e54d4b0c82a120bd17a632f900306b63aeca3985e90dbb08dc1c6465fa32a13d435286f521ca131c6e791b289eb46dc32f86dd200646248728211040646e427a914e8dbb197c872820f23111b2e87286cb20060814109914f23720d5c55946cba1ca23148a782032311197e8728db91ef113d6b298ebb286a51ca06fcdb90d3a1be401b84bb039e0a5426b80552646094c2e2956b2962037c06e86350a82167c20081330ca21e4c3b7946909ea004434d85c91e95194639b81b72ade0f6a233c4bb1b720bcc23345c589760bcc02a90cc89ff469c1d591ae850301f4938865f0efe559c05a82810d95123e1a794c8891312247de8f9705ea3ed2244c48905ee0be49224489a42a0bec9064469968e2d245ab8b5112b6218c4fd44598b9a0a049c243d9869e0302135c4891b71092e753923e845717141d08bc8826f014c866406180c2067c11584ff06fa0dfc15080612d82066c9e98d3d105209ac234822b06fa0dfc97585e90b0a092c03092cd033606ec15093d30c1a08ac1bf8d3d2d820df4414837925d609ac15c85c702ca05542f48585013a0fd46238459091e04dc1ec814a891f26e40378a7287b304dc64989bb07b22fd209bd07509d618d45f78137143511a624782551d6e11a41208aa28c230f8c43e45e98542183a27fc37d06fe0a8496683b700921e1499292eb0fae02fc433877b027a3e32115c47d0455123e84d85e9212e0ce484944699d6e398c8bb820304220ccc8b443a788c2117c671422ba5d60a843068061259a066c9e9860f033e34f40b28d4104d617642e3858502aa0274b60802707ea3c1427082b908d2229467e8b61074e5a04115446987ea311c22c846900de123c4c0897912fe1504acd448f933e41d44e289a1139a035436e446989fe11a42479075127113fe5138a1f144a58fc50e448f88d241d453f8a4915121524308446994962a2c36f8a8088b35a047a8822b145a299c4968a4d14320f6613b86c084570f6445b89af136208ac4d643d997d62f945f4822b8c6a08aa1e7c2f907a10e9e1d3896312da350c4b543a780de072463386670cca19f438d8b5516be2d02150c061033e0d6c3fe816180c24b340cd816103760dfc0cf85ed06fa0a849c0886d0fb2452a150c0610a0a0d3492d819a82c758a4955406180c24b341d783bb0ca2058c307819d069a21e20b1d4cd0c1d018603081b9259a1924791819d077634da030d2cd0776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e436a8d728623412c062908d097e422c17c83630832081c29a8d7d0dda1bdc939865b20c2321c3bd956d0622033498181c9272a039229ac0c5211a10641039065066a12448414419a1160be4062908d1b7257dc70d9081018a423420c907f0146420c19c908888330314846833f21110c5e1e48504818b03141508fc2818b412c04e908b0a9e132c1ab85050a6a2acc84184f320ca01fc10289c50d3a4a74844833b033e531418b841906c21ff4062454fa11641fc84483410a9d2aa6a58951f0802558a2a7d04b0546418411b854e8ca301841c4454f9e7235f437b86a71b723da40e786ef250e196c376929d24e60be425c85151b86371402988db285255b433d8c37062218d42d08131019a153c3288eaf15523f0c1aa9439210653bc8324aa9840a4532328c1c90c6a1bb437c94b12ad64a3c20094690ca21e4a403c04b09f51f563ea880721ee084c8f54807841e085489747d59fca410c1089012853736d40b787d5100e0a6a553d1c123ba0d8c87748a7914e445a53cc07f09ee4fc250fc03705f6385240bc2fb102d273685694612aa627c24e2c4bb1357081487149a18b4216fa4cfc4b927d1247610984c7898e011492986a50dea1eea480c9010422080c8354901a0b6082c823486b8092202c0cd47638ec658220c0c181211a3f240c390b6902f014c40b85b710d5205e17d881690d74a7c435447787f211da47ec33d2559236e17c91a08303236c0c28181207d236e808818323c522f68f092490bea491a455c8ab030a060c80748aba0ce478244fc35f06f653b2403d03122451f2625c91b08a0b14141a6853488d70a54235477b80a600e417c88ab0a463aca3bad1111f5d1d8e3b1821115ad1d8e865820b21cd1d2616983088e633c8473d8f5a89e32d2c1438b8a89af055498d43999456284c0f789fa861f150c10e42c78a42328a160c4d705de13c20f1c4b1100e1cc4306411d80aa0bc41634069828e0472026c7750982073c034833d066a0ce427b82970a2a0cc4907903d00921d240f1923d07720c1c1d583b7266642d491d924900821d8c2c885610d3a0c3c34d87250c760e6402683cb05821dec90f41e380d20ce47db806906720cd490781e30a2a1dd419e903d0e9200dc1de924909820ecc91d92530ac21a8c3cb87c923c11d264628f3083c701a419c90b5067a40f419a920f0662078c924949707620b9c180923b1f6e1d2490f41e380d20ce485a81e3028e3eda0f1c069067242d403483390eea0cf481e83310982091c02081e30d4a19d4b42811c8eeb01a419c91248e9300d407983cd028e1d24329950280d301a48178345246101a603491fd067e48c2034c069214e444c1d9922724620ef491a8fa9006e47443ba94a32d5901a688983312a6248c40ba8049008222f40349235076e525c1d8922b0602489c7d4921901e6051c44f40698be6091c3b180690d4a489c33a83ab023a48ac0a38fa8917b081c51d9166913f216c1e6811b087656341cb4591848e12f42b091070e5e1c9435387990b221d8a0c9c4c103250e8600c83a090b70bc442d48798a1e4e32431c62b112916b62d6901e90a70a8c6784545838e1512280c50111791f660238f428a6314c444f47d18c0a38aa38ec02711b51b7e13f8ae484d3189c13446dd863a0df480d8cd1073a330c1c78a670b02335a364d3a301ad1ad60d691fa8bdb0a3c31785a10c4517163e881fc8ac7158ca21458f986a26245668b4911fa30b22b4c6350c62336a2a9c3c92afd153e5b8853710da30a45d884f589ea0a0c13b8aed27ae320a27ac24910da14dc1c680610d6a3fb45f0917103de3d04641449d9fc24354104962c88cf14bc403890287af14042a742e187de0fb426f82e082ef0ccc44440ef81de54ec0bb4031806202ec9274327a9425aa214ec98901522b32129c053007212fc6be82f909b21bb48d08eb307a2345c93985530392562ca1441618a6e0e1c1c681610d6909261ad8ebb28e601841c64201a5a22042007c00f1e89064e19e807f1bb6064c27b833d042615a42228f4a801f003c85d41e9a5263812039d6a70e29003e82e906300a6136401b84bb064e55f4124869d24e64a740f4825304023f2c77e909d06b20c0405185ed215642f414b84f700e60bec85983ab217242bc19c95db08361b7c00740739f963bf484e804909b2014c01b957d0d3a49cc0f486a50cb212ec1248de900e604dc09888b71476020c8364201a0c60c9c12980372afa1a7494e84bb040242f414e8ee521390a7605190ab067a13dc03f85691e960c6422290b884a7136402980372afa1a7437c90a10b8a0bcc1298467059242a49914201a0c60c9c25d8201053a427427a849c853b136402980372afa1a7493981e90d3e4a1c352865909760be41eb80730e3a04dc31a829c89eb037c855833b2171127683184bb064e080485980372afa1a9437a86610d3a4a746be909d06ae037c55990ab075641b485c927929f65312193c3271f96083c8474327864e42f4150c35b05410c9e108908e854314dc75d82a100c21b72138c36b2a09080610083272139080601b92530d3e4a1c34e86f900a60fd41ab8201219a42ec33d84d908020b2485083011f41080617d90ba82d74b24429936d02d5031609082011f3e03120eac19f02410426084804711060754012827102510a962c7961284e3) (ReplayFast.packedGroup 6 0x9ae95994c684330bd444c84a2840b1a9c3aa420188be1174199844e81eb117c22e86ca8143028404e8515014b3aeca39862108be06a40da861508ba01849c08d2325aa2742050d4cd06aa4cac29b40978d3e3c6c07a8097049236ba04bc7d10d3e3c6c04b8ead09962acc70b8e55039e01f4100409788c61a7c78d80f50fa21dec76f80a1012e3b246bb82ed02c1025e0518ae306d6024c04b8ca711721222050ce170d3e3c6c3bd8edf0fa235dc0e782051caa532476482191d5a132c10080a1014a4c8c78b421986823c3a102c77b1dbe1f446bb80f50d3e3c6c10282190996557478b82bf1d9209aca6342198ef63b7c34f85051e3508063bd8edf1aee00cc3e880f50d3e3c6c231846108ba55d44c780a3002e006c0078ec91bbe55e414a805504323bcc21583ab04023c0c2688147023a0bc40384219acce03cc10c477b8ef61f4407a88331d5a385c34f8f1b131e003c2658d77006659b438a957f0cc6395410294b903063c3a419cd77066e59b494e86ed1afa3c5a3e8ce170d3e3c6c19883571d5a0d3476f835b1b5e59b494e90b08f931be437694ac81eb1a7c07a8f1a8ef70cec78746e78c42117c0d481b50c2a11746758b9f13a212bc69146e5a43a33fa34fc69f1c2d1aa625f955e8d3f1a7c75686a91b5e084c72c8f0e8d531a7c7568d770d521a7437c929d0d6e3b7c1a786d51d920dac37282e7070d1b9634f8ead18b21aa236ac46308c2015417682c48d6f0cd4b3846a99e2e35dc6dc82111d1d1a7e6bb803709821aa46d780490d6e1a7434f92528d6f3c5c23186f9253a55ac76480a31dbe59c419c8f0e8d533c5c1098d7708c636e434e86f9253a55acab08ec901463b7a039c46300e6558234fc46308be117410388831caa3b7c51d86ab09ee0cc40ba8f0f2d460c4a139c91b04e6482a125c24b240d196611285c92821175e6d88b531876149462f45ab8b5639da2e7c165033515662ac82dd0b9e059435b45d39f1e174c17a8e528ba7174c17882ef1f25174e77691f28ab3015c16f454f838a20ca0a8c06f03921d743af867d24ce05440d883108a6b056c43444e18c621f1226dc52126ad106e29c8fcc88334f4c27081e286cf0a0c1a9c11702710a2e7f090c721e508bea598f62818b14d45bd40bb804e0d4c06293d30c1a34f42ec8f0509c20df41a980c5259a0edc207860d0702018416f8015003e02ec3e840c586a614cc296835b069a0d5c9668381077616141fa837d00c20cc42078595075a173cac18515176208bc14583671aa2393c7a8841b0832031457c859f15e103161418cc70189106e0908fd1114a2ddc08b905720a6106c828441983b6136c27a8419135e14d60548af689eb25d40548aba89b7136c20c8a1915763214141935e883310644d88c8b102a2be226dc7c915ee395c80244198c6a49d42a18e870ab10d9e67e814b120e0a744c48c31159a2ecc0e2952686a74b341c0837d004e0184307860b1a765424995852f0bae103c1a981d905be233a1a9c40f07520f1a188c1c927550a2e8b88f4082a7048c2758f3c80530a2c014899b18e631c45208c17039218d40a98c6f00c22b7c08b847d259a4bac63183f518da13aca834153880e1fbc5e34029851600a4539892f145e054c7518a1b14de4f741c18895286a11bc5274153805228bc4978a7514e60a2c4f5828302a629c4884843f14de0c443f78a1a86230e341fa94f3073a23741a94153a59a0fd42d0847d25d6297c53690e10fbe14543d393b90d9e56bc5274029851604c401489bb02960c4458380a905060d9c23e92cd19620fd40a981ad28b10d9e0a58b07022e0a0c4dd8cf919ea18e48848ded10ea52342e989110712339c1fa82cd073a0d4eaab883a8623052c67c89bb05163a8c5fa8cef27ba0e0c44a943508de324a014c36702620a3c1458311137230ec1a98cf32c4a117431b91f50eba00a45828ea327ba0e0c5f98ced112a0334a1a866f02be3242014cc3b01520a0c014945919da05540ac88d1264232421a9c311187626e4145806108320a0c08b813908fa4b3465783bb0bba21341108c9086230d9c188835288330d9c5828311159d0d9e0e581c9038626dc030894886a70a2c4c58229185211f461c8b110fde2ed2188c5a102620c44145863500c2030423e8353157a252440c8aec86a70e0c96683f508fa018414181170c0604e42c28d1b07720ebc46b860f26561f941b394371c3211d481b84f505f222fa188c6350516485c4db8bf106223a8c675838327ba2254a1a846f191d0c464db80cd0a8603045818f9905064eb49e08fd30cca081c9bb428b970e2d745018b8912c208a45b8847d08b507d63fe838883cb0dac469400384b608d426085f909f20a2c37286e725261a8c0fa800303c904e6845904b027241fc062908d1e7242241888fc31bb6064c34e841921061be41a580a321024a0cab54311a112412c79c8037018a4234260813920fe0d64188957d0d3a1a8420c86f90efe3f6ca4b8497001e17cc354908301460d4c9d090808623412c09c907f018a0c4484644198d3e4a1c35286590d3a1be48258f39006e031484684c1027241fc1838301210e2aa48404311840e231483242c98b6e003a09cc3111e71017626d805d008a074425f82931b06321c4cf95f72a2e1bb428c82070df249cc34d879105924c24af693cb044a)) (q (ReplayFast.packedGroup 6 0x163477b46a98d5259fc39787290d4e1d4418b86e507da0fac0dc94068dcb0ee47058dd31bb91aa675a83151c5110e697580690fae0d2c02a809708c6118421c8cdd1a0a147c680458d85be3c1a21cc34b0146027423084390d5216344da89cf0a3e272a2c6c4610dca33a42f9858c8dcb02ac58d851f162d1aa61a5925b03320ee496646758696117c2308675074e34542918b948ceb0d2c05192eb0ce91636773858d1c1519d622f845d19d6332463f83451a4a2a3c75e86750d3f1c0c37f86a70e56376cb3f8e028ceb10240d481b30c2a118418a86fb28ca52c4a0f4641873a33a2215c055012e37e4320842a8b1b59fcb53872e88573a84b3e87550d4e0694739433d812e015419e84632ac21c443a9967d08563a82246c45f08c21174b578ce488570cf423195610e221d4cb3e872b2cfe3b9c70584632ac21c543538dd30766377218ac46308c24d6a177c6f9014652c475a421980fe118c22f831480ab01a402a8eff04323aa41dc8de500763c2c0c182ee862b0cecb3287d085df01a41dc8de5012e0eac7098eef048e4434b3f405580d201546ba42df88c21174177842a80ab01a416f8ec5012e118c230845d05e2015416286ff0e7e102c2db8f1285bf01a410c8ea901463b7403f806904323aa404b846308be123418a87110e561d4cb3f8eef07660b7c6f2448d80d20cec78542df8fa23c2a10cc069012e00fc2468eff04323c4a042c39d196d015e1ef836b05be021402b448d812e01a42468eef2cfe1cac37996ab1e1512360348f0b00d2025c22f845d2d560d04379875308a2060c1d78de4862f0d14b3e42c188c6118416086ff062e1a7c760431788c211742db94c7081659dc75a42c188c21174395873f2cfe102c2db8eea82ef0b9c034817705820c1c1828ea91d260a567528d5b298e1c0c35382951bf10b060bb82e700d2025c18b8eff1d520c047628f13298e12dc2db86f90ee60b0218bc17705ce025c2318461062e128c7528ec11ae2015416286ff0dfa1cac38795611db20d2cb3f8eeb091a0d1478344a386023a9218bc3170602025c0bb858d0b6e0b9c230845d0946102c39d87252cfe3a642468641868a3a8218bc09702ee16342db82e708c6118422e83171d26102c39d929d0e4a5584b3f8eb11d6a0d2c24683451d790c5e2c685b705ce118422e83168b1b0b9c74e83011d7235a4a6387030d4e381c14ac2131b7105de2c6817705ce025c01f80690c820a547624641807e0d0c35486ed0de61be43a994c72cfa3af22c6c177007e0b9c0348ec11e2635c435492b30da9128e231845f08ba0e041bd86e51a0d1236230845d091a0dfc373839d19c91236231845f08c25a6c66e417785ce025c01f8069060a128c0bb86f31e261d4c1a1967d1e0d05de04b803f00d2128c10c86f31dfe1d4c1a1967d1ded02861ce8cfe80d305dc0348307099601a417380a1012e0c0424685050c811236180835709960b9c231845f08c2117433a8eb91b2a3b0403f85b708161cec39e929d0f365a6418d8e3d091a56042f5858c8ceb118c2308675298e1a7e16280551ae119d61ab86ff0dfa1cfc38796990cea56142a98e4c8ceb154c724464188c2117476c8eb11da210ae2db83179136531a0f0ce392d323a520bbc23700d301a42158317012e07840508d9102ee3724750833b2cda1c4439583af2d1510ae0f08097098610ac18b81e102ee028404b8d7b1b46190437687252cfe0ebc6cd4641866619d218bc1e100d2028404b83c9062e130c2158da30666190433ac86f1afd190622f845d0dda1bcc94e87532d321dec22743178792117c22e8d911d420cecb3687150e221a9c3a9844f0bd637e426295cd135638e20f0c17700d20c5c05080971b2e3a546e88ed50c8237fcb5586ed0e4a59fc76686f70d4e17ac1d783c92b9a0784720417780d20c5c050809708be11740bb86751d2a3b54b5583410d3d0866230845d043119d604b80a1062e01a433a84b702ee10ac3f68711106759b419d8ea08fdb05dc33a84b708561d4c75087d188be117419d966882ef19d422f845d1b22365c0bb83312236368c379875308a206146c641778fa21bcc0bb8da28fa31d4c29b85eb0402368a33ac6751b4d1dee6c285eb2b9919d622f845d0cea3a543bd833122363b5434fc69f0de51dee29b85eb0c823b5233ac6751d491a7e0c196a08ceb130c2154069812e01a418b86751c1e0e4c34e929d06ae132cabf8ed92d32393233ac35709964b2c6f04069862e02844c780691ba236cc6bd86750676377233ac3572cda1c5435389c5156636ea034c09701420c5c1ab84cb08be117434f877b00d237fc33a8e0a8ef7117c22e8d611ada19d619d96a480d3091c22f96830d3a1a943928675220e1dec7668ed50756060c0348ed08ef7117c34e8725220e1a8c3cb929d08c601fcb36831b0676123477394c10d970eac77b469f9b2e35fc6a396830d3a4a74b4c957f1b090c5e0508097069a141426585370bd60c5c6d38ea51e0e190622f845d2d560d04b154317869a025c05083170a0a132caae86411b223a4c6ad82f302c1190634f86cb1b2a19046bf46cb807e0a546fe8eb52cfe1cac37980e91d791a7e1a685370bd6117c1d78853052a365475e8dcd06821fb2320c045052910ae19b8dd72cd9040626184a302024b121aac30507be079214ac2eb0c81) (ReplayFast.packedGroup 6 0x118c22e8ea102c23aa41a28df904262de45b9837d16e1058602a83bd08c611746fc842b16f22dcc1be81608583015404b82c1077a0e4c2058df90857083c739440b80aa0ef46ad84a31b7237e21c9c055077a37e402a83bd0d3a4a744198e9506d6118c22e839307020d347548213171d0e4e02a83bd0d3a4a744198e9506d60c14231845d1d420e4c7548345259a33821c9c36b00aa132457194bf2b4a0ed499642c180aa0b041c3c3bd1d250cf622f845d030e17e422a43139bb637e2160c2c106260a5614a8ea886270b0475294c70dfe1d4c19e83131d290cf637e870f10650c4e1a680550992117c22e94bf0bd63a84739818708a50bbe1c6838700c20db44818af085bf0eec02a42c1877a0152061d4c7074e35c204bc055012e35ec06183bd1b21030e16082df1b36030c1fa82a300aa117c6bf94ad0dda1c94aa490d11b110b0616080c285bf025c6bd8201876a01520d2c56d01f654ba061cd9f00aa025c1dd8d7a812f0154231845f012e364402180c3066206946d5834d1b2e08046cf83ad1b36599c394872b0e1e1bcc18984812555080606181a51b560d346cb80971b22368c089805507ea0f042ba82df10ae1bcc3a982010bd650aa16fc097058236420d2c0971b22010c061833100aa118422e82ad0dda1bcc392873f2cce366c1d68d9f034a1034160c2f51b4d069602a80971b22010c0618331055a1bb439296671b360eb46cf81471a8d030e04b8d9100aa368c0d286ed0e4a599c6cd83ad018636ac19f92cd0919069604b8d910086368ca9e8dab0187030c6cb817780aa1324282416385ea1392061cda300aa025c6c8804302ee36ac264957f1b0a5a64388875309d2080204bc05507620edc6cd8d9f1a8e59e417d8da680d30bac135848a80ab015406180691b56058c04b81a51b360eac6cf8da30c82365c0518d9505be369a0d2c05501860b046bd809708be441c39786a7072635fa061c16300d2025c23081a50756030c205833d1dd63bbc7738e030c825a0c76682ef0d390cf604b967f0e5e1a9c215833d2d3e3c1a215c069012e384cb418f12867b025c2b0816308be118419e86411c1e37fc71680a31bf9102e0618163034a0eac1608069012e117c2308de51bc237546ee85610c8238b46e880a31b99030e0b181a507560b04034809708be11742058de51baa3774b3f85f30c821ca40618dd0881706941fa840a81871d44061817508a50cf622f833c8817058c034809708be5a446ba8d4f1ada0cf62c88d38834b058c0348097067a0e3c21581a51dfe3bdc3208ed12d22058c0518eb90582376404b84632ad61c0c35396831c0d06960b1842b058201a404b82df087206946ee8de51b9a19040518dd0834b025c20587430d4e1cec94e816300d25a0c22780a31bfe384c0d28e0a889f025c20587430d4e5a0c16f8dfc8873025c21582df1abe058c0348097014635b46b086411ae910ae160816300d2025c7898de11df63c1c3208ed901463b041aacd7100e3118422e814705e201c41d3433d87860b060b183b900d2025c19e835505823c4c707967f0e5e1a9c95d8e848583058c1dc833d06aa025c2b0845f08c210ac1608e2d1d710b061c782fb058110ae0b18069012e028cb3f87270e7a102c7688ef70c823bfa205c46108ba102a1aac0970ac201a46b88d691aea16dcb3f87250f32242c6b6433d82c60cf437c83b306a90e9e23184612cbd0d560b18069012e11846b28eef1dd652c475a80a31d9a1904773433d80d2025c34e833d1aca3bbc70192bb1cf10cf61d98162834b0ce4b3841638b1a01a404b84bd00720cf40d283a702c610ac76e833306a910ae0238882874f12f42c68039067a069402380691e1605dc4418ed486ab025c26192ab0de61d4c034845f08ba058c22785f71d15069625e858d007201a404b86750d3e069421c929d0e4a1aa4b3f8355066210ac88d86f70d4e0e4c7094355867a01a404b846308be1b2c0b18eff1dde0d541ef8edd06665a6418983a71ca213ccb4946cb80d23c2c77b8ee702ee0d5476a469f897a163401c80970d3a0e4c34f46a980d2025c75e81631d891a7e03480971c16058c709467580d2025c6ee81631bc912f602a8d91012e01a47548ea10c823a542f9845f08ba12f4229817507b112f604b80691d5216343aa86a7097916362c68d5a8c830ce4b31458d9ada353c0348097008a058c6ba44bdad1a37e20b1c4c302c510e617686d525662192215c09709864aac379875302ee59f47738ed51d7a3bdc1828056867b025c261805500d236ac6d18163867e058cb3e43179ada0cfc6ba41e1811e02340f042058072010c6a541a588c211746bc814705ee56a20bbc6b70e164cea02ac177012e015401f84bd06864aac3798753062e1bdc3538e0b034a39fa0bbc055012e0cf42158439069605dc089820482ef0cf42158439069605dc1d98dd0887305dc2158055012e0ecc21c8db31bba0c5c3aa86a7034a04e221cc09700aa0cf421581770766081421c86cb0146163475e443980aa01a404b84610be60d1418b87550ea61a9c3c08dd32a4637bc8af87d70c8108166ff8ed51ba20c5c1028dd2881716dc17d840a82ef0cf402a809702ee3b34b3f87290ea20c5c76a4177885601540bb809708be118422e834b01461a7c33a84390d5233941a28ee71d7a382c2c8968f012e))) (q (q (ReplayFast.packedGroup 6 0x200ec01d0dda1be439286d52cce015a00ec45f08c20074b338397072a001424182ab05d60bb46b482df1bc10076393927d0daa007402bcd690daa0b7c6a5401d8e4e49f436a80691ae1005e00684832a260b12005c00b259a061a005c01d012e005c01f845f08ba08641a0800b01ce060c228874f0ea61c9437996670f76222415382e700ae05847604057803a3b1402b8eee81cf0fd400e8177002e01542c28dcd060a05846db8de51a96094c6f0400b812e005c1a083f502ee06bc6f08097002e0d0401f846308be06a40d981b508c211740c184510e9e1d543a986f90cee198c37986d51b9e0a9c23f82cb00160034058811b01ce199c33e9426843305dc6ee801700aa35b41d68ee72cce1cac37987b71e0d06be00b84b9012e00fc175826b0551007604b8219035e59b494e86ed02ee005c437801d1b6506be10c8177002e025c22f845d1daa37440c184510ea61bcc4378dfe830f117c22e8187052a2c7404b89d101522e7a0c3c01705460154177818705c24dd418e835f004e13242998437086206ec2ba880906f20c4c1ce861b035e118422e8c992d2a272468c86c118010c4e264852d1f490b861778295012e118c22e8b0d015227020c3c46308ba061c670845d030e33cc14a8b0300aa0c4c24684312b0614cc97982e0862711740c3829516060154192836b0f3e0b84a31846108ba33944788055091a165c35881b907e5061e02a82190f3e061a177c01705460154230845d05de0c4c1c5831d06be2e5c299937e8627118c22e837b171d0bbe14a809708ba3e6c5c242e182ee025c6f281831e150a560cf817785c20a540bb805508c211741da83bb043210c42198625037250b4672853327b10b8614a845f08ba0b84691845f08ba274463f8cc9151e08a469242e188be117414a84631a0e05dc1bd821919d50b4e94081a4852b20c402a4219802e025c19b83411da905de0bb8187022601542c2845f0352185422e83b507760b84966821906d60fac1f68625037210d463f8d2519d62a3cac5837b0812332210cc177030e01541da83bb05c24b34231845f08ba338463b8d0711ea521c2ef8c97052a0e7c22e846302ee061c02a83b507760b84966845f1a0e521c64b8ce10bbe23d463b82ef05a63c1410c42ef80aa0eec966838a85c34b3422f846108ba33fc672831d1a250a5602a846308ba165c10ccc431a1a05746874187802e025c1a183411e1501ce9308054802f025c0c38017066201541de834b06ae0ec4170829500e60862170c45f08ba3b546e8966b1d990866b3687110e5636cc10c96671dcd007670582191bfd005e0c3831300aa061c1de809708c2117400b8ce5033e0bbc58a4017830e0154266801d05ce0adc00d8015076e0ec41de8097002e18947d682e1033e0ca2170c435086206e419282e08653117c22e8ceb067a2c7200bc18700aa133400e82e7056e006c00b83b707620ef404b85850c3e117c0d481b30c2a11741f783eb0372358c1948d25151e2c74204860303063bda194c43506520b5c406433d81562742189c05505830edc96642959e16379410c8edc830f3a94750801d012e01540c38ea909920a54388842b0a0a3a5214ac72b052a3a7417d8d5a852b01541dd83ad2d7637220c3cea1012e0d140c38753067a39ca0c3c0970d460c4a0b0c34d06d643f446588b8803b061c14a801d07260b34013837b074e025c0b082c11b9201547508d6308224b042d683ed0ae2086474a969d1d520d142464393874e025c0b08187003a0b04231845f08ba0e4c68343a7812e05840c3801d0582118c22f837f070201849db8ea90726342466f851f1a150b066e4846305820dfc1c0840b074e2bf2205c46308160cec4a5440b88c602bc05589628583118c22e82c1074e2c32160c45d06f60b0458183a783063a82160c45d0582254419dc0ad02410b0622e80af1f350a5600e809708c2117414a82c1162a33fc1bd8ce505df02ac4e442c188c611841c0837f1616337405589be852b05840cf401d82c2025c231845f08c2117400e8cbf198232d41be8ca9135a02ac1c98af0803b05840c38dc9012e0154231845f08c20074750818305822bbc579884115da0cec1a28e951d520c9426494bf0bb60bba00ec187012e0154231845f08ba3a8414a83a7199232e446f8d6702ce0dac16b8e95003a0cec1af8cac874f061c7508161012e118c22f819902ce32dc1be836b19560cec74a4295830e3a840b0809700aa118c22f829500c206640dd8167196e0df46558531068a3aa214ac1871d2605846b1809700aa118c22f845d199232e446f8d6702ce0e9c2648294874f204424f85ad075a0fca0c3c16108be11740c3840b074e0e4c66443a79ac6015418083a68817061c0cc816708160c1c966440b88be11849758cbe874f0c1c451845f08c21174689839382ce0662160c46308ba0b041c0837b1619061e02a809707260c04183818707620e9c6a58d5f1aca59d406143a788160e9c75c8439acf23ad21d3c3a700e21bfcb3d8ee288170154266845f08c211746e68de11bba37541d38e2d0dfe157c3a9958908a5061e04b8393012e0c1c02a83b1030d0e4e02a83b1076e0e4c0c3c40b1bba061c09c442b867659b2205c1831dee35b4b3c8ee68727118422e8af525d62bc2160c46308ba2bbc1be8af482c30b0402a8097077a) (ReplayFast.packedGroup 6 0x2c1458392eb1606252420382da85bf3a3409042db82420b663f78abc85a72c6414292ff1bcd0b2e146815901850b165a48c350a4230c2161d1011ee50a9e31b832685470f3c727402f817202dc0174295852a0bdc17a8fba852b484c17d8f9484e73d2458042719faa3f1411d8ffc84d73ccc79082111e4d00be26f82db074200ba125c24b08124372125ca7507fa29b2119cfc729563f02005c96d12ba002c4b44219806e5812103c88b10fa274c21f89d8840b37ac767901713b10806405873483c3256ca3e8b50836f2dd459141b58aee4ee49ee82328367038c0d7d2692c99026e0d9819f01364c641ea409b8366067c1da86050136164c26484ad0366067c0d783bd24be01841dd83ef262234cc6a985d309ba0dc416e41af8366067c1de8236813713240f0957f0366067c1de83b5013601843cf81b5035e0eec92f806107da08dc0db41e1899214140d9819f077a06cc92b80270ae21814189862b06f2018411b838a836f0b641c241b5877a1e7c0898585077634cc7d38b89170e2e045c28a030c6a072c71341b3836a0ef40d941b5aa1e18b41ae81b3846e09220d2caa3176630bc4c487ef1861026e013809b099214b47d6833100c24c4432a8236813715c401384c900c255fc04d84df2d3a06940cf83bd035e06cc16c82d5070906ce780829b29e506be0cf81a9804e34a20d2c4c9049201c411b409b8f3e1324abf950b05420fd42b88027033e495c04d83b5024e22742d74001800219620c3c0010bd905de00088b682c70004349416180023fd207fc00125b103d60008da081d7000495040e780023c42061c001273d0296000876c81430004337409780021a52047c001036d0216000864a80d3000434840578002188a02ac0010ee10076000876e802f00043b5400d8bbe3eb2005c6371246101c0e594890c6e101c0e591f512b50016139824a80030074000800b00aa001475c800d1d26133407f400d800200146fe8ec1003a3ae404b82f9002e00346e6401780020014760801d1d72025c02a808f0141001604b8055002e01a40028ea51bf20eec6e480571d32599c39786a7010900361d7800c802f025c00e80171df6381c052801d1dc6023c6ec82f90019029600e805502ee00740de823b2592398200bc0550776005c7838de1014a0eb477540a59c1e025c01c800b2cce1cac379886f2a7a0cc41998f1304e23b6200bc055060a0eec04b8057014a023c00b40a5812e0be40058e03275e092477780e7040e3b342478e44812f007402a80971ad2353c05283bb1a9621bc37687252cce0eb46b240a58002357c6b6800b06620c5c19982711ac102861d68eb4812f01a402a83b71ab501a600e80551d3a1334034408fa6961eda034c01d0002002c75c80711d39007600e808f1c1d00760478d71003a01a417b8147012d023e00e808f028e01a46a7872d0482355a047c01d00d2010c230845d05ea56a40b14069803a0004005805500d23a4c26688b305ce357c1d8843880d301a46ad80691d4a01a46fc8069003a0bec042801d028e118422e86a50e821032042d4df048239ca034c00b010a015200ec0010016015400e80691b923734042c4cd00e30c044594069803a002c04e805508be06a4034808f0116023468d8201016e10cc1de8df903c23a5471c8e730e2a080c35d8b8301ea259c5d18ba10fce1e8a034c05500e20ef4005804700aa0ed427d80bd1d323974169806880e301c40058073804e1f62038c001070e015200ec055003a0ed41fa92cd00e200046e6800b2d2e01cc6f2835b04e203049c0853680e700046e69697003a02840008dcd08c211741b5837b059a374419a8ce480e3352c17b807308be118422e8cc100e23322039cd4b05ee00046e6801d071e118c2308085196a0dac1be8dd100e632a2042cd4b05ee0074231845f010a352c17b80011b9a00741c7845f06d60df46e88071195601ce199816080e30e7400ec01d1bc200746a58dd5002f015422f84610f6e1bb43928397034a03ac00b401d814a0bdc038801d1dd652b43768725034a01cc73340a5803a35c204bc46108ba56a4a5640719c1e007617a8055003a35946a794ad0dda1c940d292611aa9007617a84b900720aac3768725001a015422f84611c060e5c0d280eb2bae37ca006c4b900720aac37792870de61d4c37b86a70dda1c94005809d0c42117c0d481b50c2a118422e8db9003a0e5c1ca800d01d6121ca8a952d09de05d425792d508a2084473f401d8016011c4418e7904220292000c2b90002007404b80710ba6030c37c86ed030e35943db8eea830f08040388205012e007415c85d301861be437682ab09723bec1aa8de082ef0ed46ec4071803a025c74e805500023a646ad83b500e237220b0cddd00aa0ed4773409780aa0eb404b801d00023a641758eea814b002c04e80a51ddd039e19a86b70e16360a04bc00100ae3594000801d00ae3a6470187c90da901a6005833106b60d3c75496711d29015e1d68054803b01541db805500020ef41d88dd51dc601c46b24005876e0152000c001000a1c9c93e83151c420014393927d0016015426688b305ce030a002c00108be1184b3381a5072e03ac02a8005002f575c6df400580aa0ef49308e5c8003118c22f8461003a0ba40008397072a001400b400188c61184393872b24fa1bcc16182c508fe)) (q (ReplayFast.packedGroup 6 0x2ec130860b0942176c22a843122a5115620b84318a9a0e2a00dc35700360e32205c2bf0bc643e446182430cbd0ffe28385c481bf037c11b4353850e0d4a1b8c54509da253a19bc3b71b1d044619b837102210bb61768f6f1ee90bb617682f923350fee04083f7889611521f1c5410c72505a193c88d108e30ca150c3ff049509d6260961484c3009c83c408187ee25ac1308081170e28341508b9904ea11f45bd427580de2a9433f92671fe509865d5812104c22e940308bad0c5e28341508b9912d611f40e48b7b00de2d4c2c5870c84c32d941938bad0c6e28340e58081170e0a845cc81331d462e8421d8275095a098411f8b52864f0a845cc859f141a0fec0e58fb116a502065d58a0d064e2e941508b9907c602045bd43e38c6e0fec0e58133291a3a6c2c081130b0a0e3c43d4327864e0e045bd4327941a0a845cc837d12d60aec5c8431f889a20d216bd6111fe50a8697583f684c35004a35847684130a1c0834201864e115c22f41df9252077a0f0c1c501560f720cac1670c2600140cd41258f6a1ae410d41078c661ad4a1840d7804e080205fc209042a1fd2044c0bf1a364fbc04440bf882e07641d783b90776346c1fa811306b60d3405f81252c76035c6ac83e3020d04961dd83af082e009c2ee838b0a5e504c2c1854d08cd02fe1a68515004e044c6a980bf0bba0e2c297941307ee0ff42c184eb0c6a119c2058da505ae43140f041078a2a009ca1b903308ce171c08380bf88d202fc082410782de22fc0ea83a7290e041c17c8ec6820f241456e826111f1035ea1b890702de1a044e18625086102261dc835f07160c7c04440bf817e0482044c3b906be0eec3078d1b07ea044c0fe8c4b02420414044831d0716104407c80bfa03a4b8ca7e849b20590226307810506be0cbc168837b117a0fdc6a984eb07f9001602388830212001496680bf011202dc31688e1071a07d446e83790612152c1d98462817f009c0ca8047017e0d6409280d70fb20704184853b26210246780822b121d001608492cd0542011c4418109032a02444668c3309ba12f4083862b016e121c002845a89bb0024010953506f60dcc1ac8f52897b011c441819501ae070408380b711c20e241c6845b2a6e0ecc0024107804e011c05f87d906b20c247a940d7804e011c04480d70fb212c2048c10310c641a4048810689630e241c58359061112b61fc94511e5e11da255c36b06bd128e553900a87ff2e1c4b08b71167220645c44393872658020c1c09d03050c4e1ac831285770ffc15d40918122229a24ec03911b511ae0e8846a891b1894308442f8a1210ba06fc30701bd026e04d81b48433011410c448b8a1a12c2243d05f071903be03d80ee803300642894483804e18221d4c57d0751119e2968466890312e4acc41eb87ea07aa140c20b050111fe88a8d1a88c718ac8b64261838e0982139c27311cd0e1e1c389b088c32e2405489ba88bf40544c5445788ae0c9a22ec32912da02bc4aa4457865202bc4ad41df83be2e2222ac849284606b441c875a88a74d4c62e41ab8c664d0a0c5c75d0eb619f4970814f0356062a20ec0c90c75092e50d8a03049629c40148a7714e624bc29085430fea378caf581ed149e567420e44518512071c225852109b618649c2424b849611f452f424b805229dc53992eb14ea29b4125859f21c2148450142b7856e006e00d92cc856f006c06f838c8037132c18382b700360edc69d426b84d61cc4109820f1f110f7628f84e087ab2b7445088f907aa0f72227c287020910e64b78a1116fe2eb45b48bae8857485c599440daaca498499042e185c236a47a780331fa9102e81b91e085b74b9c36d82da8553194c376933d015a0aa21aec29706b905462028151261d0ff64b68ba716ce283c815923687ef2e945d5845716a50fce11080f487df147c318858b07e639a42aa861707dd0fce2c5861d0c324fdc6c343efa5fe17f21eeca4d191a4fd464543d588da1a1c48241d5ac5a1274101820f1fed060e089818303a90f3e1a282d8874f0a9434084eb16410e868f3900f23a247840c990f2873f18ac2bc8378872b37d41c98e4722550e4e1088c1c870f336c6698af91b7a335a1c2d0d702950d7601984b514f10d56390801c867b19343db404f809e0144061433b812e1b1410d43378a5e14b4013860506b60dec1a6835706fa1654404890306f23fc420b93110ba634cc6a94333833e3c7c16c432981560cea193c2d912860482192c0451c19010602180411de102060e583fd0c6e11ec3ae8733289619f42cf938305e6020218cca8d07ee2a6a18bca9d19ae01bc4ed4315845a15fc118431387720304177d50f009222a2175c54101fd0ba6122905a83ff0904121800e813302640ff915e822314cc314831281bf0d5c2a9961901be0f24966838907ba58641ab853711760c040dd84ab119e14043a683bd07620442159c4dd06110446159811084cb056404786e104c905fe4778a4b0b4e2a2a01fc07f2cb61bdc331817f0dda4a7493984b9007e0d0426c805311b64a34a148d491a2e0f4431a80dd026216842a180ff0c8613f418c40558d8e0152170c03f0072011479042db82b207bc42542bb8266072403782ba85b32b7c4f582d908fa0b8216ccb03160a252409082db15fe2c1c4f5840105b10b865768b07160a08a44a442db93d6) (q (ReplayFast.packedGroup 6 0x3db2079c5631e31031625d84b521e902ce98b9358816302b40684095816202cc04a8af71e122dec00d89af18620314141900d23c600fc09c8d3521e249fc7c28117023207741f08f1522790256059838d0166009c5bd80f319b20444618801b1912183430782770bb2026c78284d114ce497404a80050776223204ac01b066204e404a882f064e08ec1db83d681e72dec6188a67016633440588ccb087a0a141b48cd681bf50d404d860e8167335c0588ccb01664bac9668a6719860fd44d781330392037c1be8cbb019e03cc33380e5013a4c64644828d02be0282079c06119b218bc3d58f9d1861037e4d7806119b22dec657853706561104056903f000a173c644827f23c502ce0588b7b19962bdc0ad818f19b24bac0888cc314ce322409989af039209f42ea816317d102c605880eb19b102c60ca80b30162299a059c0df19a203ac66c80b3135e32bc083819515ed037e1c580eb19b226bc66888e311ca1b749ba8af701be3222075c5db017b006c30640b3816633647518af718620a0c04040b3935e33440ca83fb15ed02c657b81c30bd6063c66592eb198604cc4d780c50162033c65d837d195e030429b832b1b0240fa058c0e50cce1ccc1e482cb1911021e108820f204101362288eca806b07441ae402d805a006c87a402d809a43bc7a6807f016243b401680b3077a04e4079804d21de3d340a38035099a43c44598fd31f46021c08d834b0ce2047c87540b3a1ee43c42f9804d005a145430790d319b502c605883b3027102c608983b1016101fe17d803c805b0c04874803d096a01348778f4d00fe0ef41d990d3005a43b203fd0f1007a01348778f4d027200d40a3807f21ee0ec487680f3079a392c42d87030dfe19dc395811b087e0e5a058d0f700ff00f402690ef1e9a04e440b90c0809b01341898fd2809b0ee4059835721ea0d2c87584f700fe0a5c878830706623d34019809d0272067c7d183ab009a43b432e867101e65484058811b0e2a01bc032883f002502ce1dc82b721ea021e04e90f1033e3e8c1e7404d89ee4a74a9083ab21d9010e2ae8879163e4ff201ec0430036479c87980b30086027400d803d06960e8201ec04d0086027400d803c809b04e4021809d0036479c8f088ab033e0f3a021d00f0086207c02691db201e010c1a79689027247148798f872ba6051c1f4913e809b403c026801b23ce0c4c08e404d8086207c879801b23ce47140438c512145010e02191c506b2013409c80050179013602191c506260d6400d91e7009a3e1c8ed81470495010e0218087a1e6006c8f383df072643ec8f04043808600fc09c4043a3c2456400d91e7009a47447418043055a1bb4378929d0efe53bca628423084231449498087097e13dc2948dcb1c0a1e8c2a085f101aa49ec07587930f121c8497386db27260874a41856708d504768e2833f23c1028e0a38138807b403c08990f323ce0e546ed869d0d421be43bf803d031a456405980a3077214447c391cb23b60d841de811d23d212143e391e0831b376c350877f098e47141de91e92a464782059c91d238900f66ed86a10efe1a94330869d253a130401e91d1009a064c03f84f70166530cab088fd0a564f0c0e2815b0a820634a33927a87270e4c01f839321e604e472783e1848e47a471285152662125c1b281b513de575a1efc01b23ce23148e28e5923c10f5e879848121cd0f561338644831f26bc040844502b605d40e2818f018a1a2c93393c117d10f269758cc3290e299ca9f8cd686770a4419d409785220354afe86c5012d09d6226903e8047008cae082f923e104be2628274825b04b40978646875344cc6b7439f9752101c5d742ab80720aaa1c2c45928461d6c970844b28ba08345e0435b866238040864351a24e3f7c1a190fe869b3c746908d1c8633092c08b82d885d704e4446814704d5079679481e50f790a6e6278a3c84df4da438f933e848b0cac27581de801f091400782431e69091612082451eb9098625385730aee38c2124c51f088e3afa11bc5db27fd03b682980ed209d07ce61994b31119076e013886a83ab240409c41698a8205a20d4c041209905a631a855a8223006c9dc40df87ee07ca06cc44724d503463198447285d02260688319110e224200dc0df003500fe0028f2a803700fc1c6838b02220d341ab8249004e006c0ea8089079257eca92891702d20efc2bc839f0ba606ec92b8d53086e0f543408cb28113105c1c5838d01b2076c1e381a90111076e20b83f507be0ebc7eb8aa30bc606920eac03f071a09241c5811100360d5c28395cd03f650dc1e49319082e346c1e383e107fd006e01f838d0716006c088c0270222244a01fc2610176244c1308357007d05be26c899e807f08dc130833106b60df41a6829b259a103c00d82372c760b741fa851500c616bc20583d70b26171c1a8803f21b60e142ae83a90b1e0f1c9328d9d02de0a141418afa82df10e4090844516ed00fe01f965d207100fe2c481d5117e076c137816f051e0bac7eb926524a2441401f847485d7052c6188c2b183216d4175435189fe143a137c1d5117e076c19e826e853708dc00d888e84c3098426584c90a6e08dc00d4261804e542c1a894f70b2621b497585ae8037006c130845500c20304014886d26562ec48b892eb1e5a0a6c85f8aa288ab0e34130c01b0a5e) (ReplayFast.packedGroup 6 0x9e013880482ef23fc3f08a3c80ef2d4403b8c57132628dc0a58bbd039218d4a4f93c70f12027497393bd021501de16a8c570a4630e41578c570a42316c16a80770296315c4c98a3718362ef40e48131273205dc9e08c2302aa199ca3a932080ef315c2908c5b0a4630e400d809d00ee04f41af42d5985e315c4c98a370696052a13cc68d0f25097e1c68201804a03342a185d702962a8c31a9119275a1e249739303280607b40df81e5040231ec4f241e58d9a54d408541bf94562064610419d930e378c4ad40bb850e0a14090406187560b62012c47d004900a61a883452521009605d92cd003608fc012840f076e018406081e5005105f60df8e24827b006c75180bd27a605e42ec813d06f6591a0bcc01b27a634f47518829085e06720abcc5f1332316c86f8c4881eb24f4290893880e301c405040e79472279451b8a2b20ee28d203bc56b1325013e3d686f70cb6045c0be817900ee013c03a40a194d602841fa88ff259a3352052c0050b9d02864d98bed019a30d40738ccf014232340af89b3039231ac1f98cda8143039c6678bed186a26cc06680950a860a440e48c6b19b615a42d0813123ea1b0c05280a12606171c0ad81ed287e2bea073cbed01ce323461a89b3039202546358cdb0ad247d4361930303da5672073cbed186a26cc06680950a860a440e48c6b19b615a42d0822123ea03d4361825f014901f6255838c80a3055c18740338c72442c3af878f24ce1d6436d92e70eca056c21f81cd0522150c41e80cd00d20c3c98196c30f06527c6cc805109b201f405384b501ce00ca013c0b9016e009a02ec05d0cf1061661a82af187d046606681c901e9008e0908279050e2dbcab28bae800743e446188f30046107c46a8119030a000a06bc2cd05aa035a1e7c23500210f362c587d487930be401e43ab89e20a241418c3e87430eec0cf439795aa011a16bc44905ad0e4e62382fb18650d7613582fb11190c9e9758932825b030413a40db810e3f52049c09301b5049631785cb088a17fc3df87b90f56005c2a885bc8107150c0668291039a4f9c19387ef1cfa38bc0d787590eca019403592e726061ed427c807d01ce020c092884281cf039c0429429025a1aba092c0cd0249055e0298032824b05640ab81248503150c0668639039a2a146b5844b0e4500ce27c807d006601d412686530cae4a4c34d82810ba238121abca8727ce18742e1434b89d618d4204834b0f2a1eccb2a95f8869719b434183110362509a19cc45315090cd6054863905d90cce334847885b722d410c42a98986583a132c1b907a9009e208802681b318cc06c423f8036183a06fc01b01bd00e601c82a88003168c000418b8386062a078c28d04c903be11f80f0807700ec07742a784fa0b6a117c4eb0949082e20182a68007082c00141dda76608ba0ddc1bb03b906be0d796a8865b59742c583868657071c26942b38566058a193c7e32c990c9622e846105b10c8e21e937285e702bc7cc42ed8f9e06b4b3742c19bda529a10cc02d21cd010e2488042827f264ca27898480d30a440668068804b4b5c30685d904320cb4012801f1a7a4f4c2178f6125d604fc0e042198c1e0b0432493b900c20bb416c8c29043204e408b824a85db018406087bc84330b6461482791905077e69e81de83530c9410c81a8859708d483842b794462a3c2378a56855b2d4461e8b30848f091c00d8d3d018200144648061055a0de4166838c855b03040ca8828848f1944060422babee4a5470e421d867e415a013c02704550246013809083c7009c245402f804e00ba0efc02708310036013800c83bb009c36441b5804e078a00cc0270031064e01388fa831f009c7d6418d804e44a20b1c0271e09047601385b88237009c191410f804e14ea085c01b189503a60a38f20811b211c2858b1280bb0c2c9e84047808a006c7c44045808e3dec02e834b1efe01147938f8503263d3202ec0451e4e3e141a2803d008e3dec19983b9077a3e0c7c585b707663e042b08f4d12165a9c3d040479e9a0114023801b04d5011e022803d02361a9437a8f2701d23e12022cf4d008a011c0609535007e04e4123823b1f163dac2e78a7c808f00fc02389ef1e9a01740224047807e011c1ac8f4d008a04e4123823b1f163dac1e0810f2bad01c6290809480bb04e4123823b1f16575c7b54047808a3d3408481391192543c123823b1f163dac2bb85aa808b0174022801b1f1200f4060838d00c209141958081008e311a02ecf4d06620d644428f7a808f047400d8f891e9a23142478f7b1efe0cd4442404585ce3d3402e833106b23dec03880450272091c11d8f8b1ed6575c085819b13dd0116173833106b23dec7a68d830dee1a9c022801b007a12ec013804724a6311c04686ab0fb204241844071aa2e3d3202ec2e700e20c147be83131ef6006c7c48f4d007a3e1419f805d1ebd01c67c180c102ea006c01e8f4d0976058c03881b51ed6001436c813880e33e0c0b180c11f0a05d400d8f8903be001409c950f00e23dec00d8f89067e00f47a68f5f09b2063424040719f06006c7c4881f118a133403883b11efe311c1f683391bf5063672c833f0dd6148412586f3080e45520b1c01b1f1200f47c5860f0b6e077a08fc2f52bed04767be84a917960c4c7c1411b897636e48718f2682330bb48c8918b05e6))))) (q (q (q (ReplayFast.packedGroup 6 0xfd4125828702fe430c18f87b080734b34207847d004a02840378a9f15422a343ef87af0f1e590c514401d8072015c51c801d039201a4622837f012a01bc03280250a6e052c023803b0c5e4b342078c4d0e1a17d471a406980ca00741b087fc80cb015c00e803906fa0e04622809514724b3420782bb1899015e00e847d003a015c966840f06fa00ec0a58039154614840328a2d176630ac0e48de310fe06fc04e9319053901960a58065146258fc5194065829600e440c806f176e0bf45dc40578072007402b82011769015e01c825f00ae00ec0a5803917662a8c275806f1d2202b4abb40578072097c509403b803a009462f814b007211f451e80a110322f0a01cc14b00720a444b84039803a265401289990c62256c4b889850a861f2c0ce85a10f1e05c402b85cb1321007601c801d13f6020c03b8b47121a52bc098895b01ce019499f8765039a216442e8b31055a00ec03440e7803a00e403b895b01061e0c59840a78a3e145c07386390d321a5c32d8713014e50ccb3780c92ad1029e99f875f24ce1d6438d81cd014e546c39c8a852a3e4ad2041c01d13f6020c0ba807712b6073401c86390296243407c8f190eba1b4c3d5834b01e60d5c5a38b4900d6139c098948f13421044a468585022603bc1e19545073a213a041c01d00ee0484224801d10b221744ad803900ee27ec48680831661039e271853f2b6d00e6040801d803a265403b8bbf029600e461d80ad008a28e201cc01d007228e2022c1cd18c23c6201cc14b00ee18dc00e8995177e03340e68f671e3202543ac875f25ce499c072809d06f631149e581ed0215007601c8971003a052c03b8039124e3c643af878f0eb21c6c9738407039603f4291898b0522150cafc813f131a4e4c9e5935101aa57f40f68701010a135c4c3403980ee00e43f887ef142601dc01c87f10fde011407e852300de2ed40738bb70fe204fa073c14b00ee00e43f887ef01fa148c5da964d0ebe1e3c933801b07c631740b4830b013a20141604039808a052c07e85230a3a01dc1e580e72c9a1fbc3ac875f0e36499c3c78e0900de01945da813f176e2a1462e958702d2084ca5886f90072086209fc37b0349039e00e80fd0a46006c1fa88a11622183c2ca8597055e4f4c3a481b4808b00740a580fd0a4601dc00d804507ea228469384071622183c157892727a6073441390d1027e0fc41f581b9076a0e3c0cd932101cd04fe49382b9059a3be451840458296011409f8926808b052c07e80770586085402240b1813a223200ec0b100ee00744cc81cd0c7205dc9ea8bc2803b03f4acb837b01fa565c058899902ae01dc00d8c49037a027400e819f100a059c093830b07c60a6c1fa811a837b02c44cc80cf00ee06bc1788a3c803b02c44cc80fd2b2e055c04e82152632007207ec077016203f44cc81bd0fde2f0a0dec0fd016228f41788076804f04f401340fd81fa052c03b840700364ee44938a1307321fd207ec01b0c1e161403b80fd12e237dc49340fd829607347b995f50eba18743d585be81b304f49c040d38c72073499f95eb1d7e02b4935875d0eb21d6c3b293d50c3a18642a0853f0a7a59bc36d87450d7a1c5c0d681b10192032c003834706920a5c17c84b901fa06f4213831b1b5a1c5438980d90d2e089c2e880d30add06f641593db063503f60e781d3042d034e25c82f9052e06f435380d929be085c0e9825b0026034c18d8711253a1e5c37682a910ca03f2069c42701a61e6415441bd8e2a1e8418d82a9084d036635d86a703ee537c10b40b180ee18e4290825105aa0734187933f26e657ac75f83a90eb64f5413f853d096e1af438b8bb5015a036405883490192001c17c8303037a085a181c30303ed0c3e2f58443032a21c216ac92700ee09444c582f1088e14842b2854312e1094616a80770bd609444c489270a42072c2028e7d12e10b56290807706f60b544c689270a82072cafa82f1880e052a16ac5eb04a2055c1bd852100ee0bc49b9830f02960b5403b430f80ee073451894a910fe027430942f18a4201dc0e6814b05aa28c450980bf10fd0b5631c81cd1e32101c9ea9054858301dc0a588a109d61fbc5d9425184a214840ab80770c72006c16a819f02260bc41609373041e449a160c07705825752178c077003640fcaea8e1f294d0b56128838b06c2148403b833100360274761834f00560b1421e8bba858b148431c81cd09b63afc919966f0b62484429e80c92c1a35f2128c38b02ae006c18e8185037702dc08e418582ce08340cf415780ee073400d815715b614840c28ad110fe220404e830b100a0e2a0c2c15715b606149ba8acb1bc62ad20c2c15715b601dc31c81cd15a652049ea8ab482af01dc0548dbd02ae315421f8c3d1785055e0ab80771b7a0c740c2855d184d061603b8dbd102a2f0a0abc0771b7a02a431c83311892055c0678c5318ba0ce41fa8997058a0ae40c28308823b4de43138167270e0c749d183a5037604741bc420d88660ecc1af401d80ee00746248323188100762a0820d0f26007458c8c54841b01dc31c81cd00361d84335872108f611e462e92b5150a4da4438809d05e20c2c40295d4803b033c2a080770c7207343708793163251a42ad88ad1162309c28e8519051a057c2ea9389259e0074106856709aa055c19c80c3092616cc1e982510b51) (ReplayFast.packedGroup 6 0x73411f93d30b0a2a7474d8a89004e02540328403013a0e844464065953a005c04a80650415039613b801c81a72a5c00b80a902b610fc0698a7f019e034443440d3952e006c1b08017015210fc0ad81cd104220941fb8a9f01a24ee433988690d1a4d3c52c86850192032c00386e10baa4b3c9c487450f3a53bc213871501f6004a03bc01700ae2a5c00d8081032a27cc1fb92d7153d015e040803b0496015c1be92eb08fa02549528a89153a167c96683f5002e29fc067819513e602a435692411449015e01d824b004a2a7c54e862f0702025454885cb06fa4bac53f8a89254a167c51282910a920d549c9403b807601dc54f8057152e034c224843b13e63a8c54840d3807601dc54f801b01020cc406980df14b202f40bc801d0bb209dc3ee825510ce00140ed40d38076005c04080ad066227cc060900d01a30a0c00e4077802e00ec02b8a97039a020405680d100cb03345124057802e00ec04080ad0662009429b8a9f0a4a015c09689f280af00ec0408025153e149400b80ad066206545488441004a14dc0fa837f25d64b3481f809506260424433826d0b9e0b8a01dc03b00ca015c54c4067863e1e4c3e1937080af0194033833100ae030400b8329004a14dc7fc903e80cb0194033c03b0a3e148c50580251421019631a801700ae00ec03289f125ea288a032c01700ae0ca419880c1004a14dc23e903f13d213ac820405780ca18d402b8523002e019c03b802501a6297451480d9a93e1afca0140d3866201dc012806700ca18d402b8523002e079451481ed2299020e96683bb0b9d01de033803b1536037c033803b15363a8c02b8017056e0072033c19500ce0cc40fa40678662015c03380171442378c3e58a550f124b9c98181ed03c9019e032863500ae148c00b80ad007611042e5806700d2207498086010f861f042a1866b0f1e038c2ab82f906fe2862033ca230a8601a4980406580ae00ec032806700d30a1400e4067944e150c0ca93011525019655080251531015e507803b14160094508819513f228242a1884513fa172c3c781868077005c02b80ad0fee1fec01d81cd0c7227e42a1881b14223a8c504843b0c9e0ccc4ff4057802e073402b85230056289c03281531431019600b80570a4600ac01d80651452289c50a85a1003a200c3ff863905ce0364510843b0eae49acb37875d0192032c00386d3026a0932032c017088e3b5c00e4057802e073402b8a110fce27e202bc03b002e11b4198838d01b2282421d8c3d13f100ee00b803b0a46048441e89f88077005c194802b13f2005c01d84491b7a442414180d28077005c01589e2802f248c00b8921007624d40ad893900ae006c49b8639221611443ac893d0db64ee449585d504fa4ec44924057804a24f407a89390c62005c4908289007624d422294210f821e3c033403b927200ec02b837d126224ec1c0892d2c7e0c9a02bc9230076009407a893d002e248412580c10a6e02bc13a403b927224dc31c80171242151400d892300ae24f401d893100ca0fd423d875925ce4ee449595fd1249019602b893d00ca005c49c89210a8a24dc00d893b007624c42a08123125a01a419082af046e176c159876880d308dc00d801d2b0605ac402839d27de09646c7403b80ca24ec00b89210a8a24dc49c837b125a00ec091400d904e4dbc0064065926e006c4918017124224e412580c1015e148c224903e80af248c00b8921126e114449c401780ca24e402b89370c72007449d8069127a162c00b824b0a3e111c03b89350b960c347b285fb126206843e187610e1210a4239934906160fd412c838f059a54dc1f6862b049d01de02b893700d224f400b824b088e24e428f801d1276162c03282e70036502c92585990562449c90893af00760b4a00bc069127a015c49b893b00ca24e431c8077126609642cf8083126a059c1bd8923126203d42a095a71632068c0d3878d0f12005c39985c707b60e3c21a4083927601dc02b8259003a01a449e858b126e24e42e5843d12460a1442f4077803a015c49b8069127a019400d841100da24d421e8923050a03d48f1406d82ce4e8c08d4069803a037c495801b017a08fc2ec809b073607ec4918277105d019600e8939125a019449e893b09d600f406f892b04ee248a032c06900ae24b449b801d12721e343d5893b0b16100c27585bb0c2e0192034c9391246019e3e5892480af0074012893d1276162c02b893908fa24b427580659d02248a02bc025127a172c0ca89348077150c492403980360074966847d07ea103c01c828700760c5c02b837d00ca092c226851f23c50196143806f1962331422680ab0d11015e01c847d00760c5c966840f07ea015c0378cbd019e15049fc8b9a80af11f401d8317259a103c1fa8a6915162a04b1a8a4a8077007401c92cd081e0fd423e805700760df431781c502fe430c3d887a70f5e1cdc33587210d9e1e3c032806700da01a45248a43148a15043714069a1861ebc3c787a90f0e1e9c36787b10e6e162c143815d026a01a45448e8d140d01a6147862f038a21842a382570b4a0e3c14c92a5057a2944a4396430eee29ec04f812524d9019604a8a6314c228fc43082572802033ca34936902d204d42b6803501c9015e00e80390b1618bc966840f07ea11f40e2806f022e389cac58c648077007401c92cd081e)) (q (ReplayFast.packedGroup 6 0x33ea061c11501ae056414684110a8a0354511897d180202a409980c3022a25f40548c0b01a6006c1738bf9019e0dec060811b17e1035620880d7022a151413e80d30036049407880cd01aa27544e0837b01820bcc4db85232021049600b881500ad03c60f7827d024a18642a180f102663462092c1ef02b231e419d40d7824a045406b84111946327c6508635134a07140548c9900360fd452b8133003a0a0c08b935f1c4e056c2c287d71935049608a80d700364ee42a280030036303c4ec8d2d1a5e2a6c2a180cd123e12bc67b810b003a12448428366822b035c069801b165204549dc8ae8822b034c4a88ac1019a2c942a18411162a035c594940303de1b0c39989f1164e0dc4099947906760e3c0aa815f0d622c7202ac543052218c42e680552805035e06b80d3082a254456080cd164a150c290863108222c5400d89f1164e0dc425782d901fe1734574800306f62004586830b27924df207fc59f0a860a4407f40d7882a035a087c1c50386005a06bc54501ae34ac2088d190b3e18bc06983f5003a162c02b89150266180a06bc3f501ae043c00e899d2b3e005a087c52101520a2400d9011003a17ac084800306a6277a06bc5210c62034c60689d726264f1a069c0d301ae00fc06340d781ae54d400194b3007e0c4c04e801b003a311c0d4876303aa06dc18a93cf014a014c14981d11c9e04540a281411dd20cf4155819b051e1bb40aa841d0185035e00194b30626006c3b1801d0662000ca59803f0626027400d8c47035207540db93cf06ea014c3d6928d0336393c1e886ed039205540b791a109c60504939816103cd02de05c80b7021e035a08ec37b05b1046e2918feb060a204c81340f9803603e407540fd80360e4c62840fb803641ec82482131f8103e6108827281eb3cfc17c90a681d70a5448440878036021c06d8215220501f68c382131ff501ce03e838a80b7006c10c90050426471a000c0eb000200740798073000627bc02d822d1c9d01ce00080eb01e6007400d810b04d60e541ae849105f201cc416801b076e09c41af832480e7006c000839504d60bec085849106ba03ac079801d04ca09a40b580f50bc60edc3038073081e13fc0fe88ed059d01ce018807311b103d6246887281e7007400d803f1a36042c135839506ba0ee4ad882f90776235c23a40eb8002031c00280d3a06a042a063c01d0036173c06294b300b60754628803d048244aa062c7750215016e00d94b301c20c4c1c9400180b60094050800100d2011a000c05b11d623a44d88095004a02843188071003601a401e91411d1243d400e8beb18d229a406284d90cf600dc2a180cd026207249438001095e1d9c0b784f303e2471c8ad92cd076e031c0fe847f29d5016e06980f301ea03ac02d40f581a6037c64580e5136202547518ccd0fb62faa069c387014201c466989b1039a006c00e82851c220e2c1c68ccd0376034c0c240f399a626c40e680950c724cfc9ea8bea80630d9c018805681b7036c80240e1988e1d8c17c8c51007a45ec10192a681a7208c1c540a58076092a049c377012502262a19399058e4b52032cbcd181608a45f34031a8b60222001c0a513de54b400e80c10062000c4168231112a0df4ac7403182e227bca96801d022202740188065002e015ca2d808913e23b5c4fb4089802e0a0c8848a9b106e2a3a032c37106ce01944a8895712aa081c2038285296d01961b3801b00e6247c03280bf050a162c0448139054a148487a823b23d6575c8c340bf958e2ca43f78b2c81130dc4142858b06d22c945708de723ea1efa039cb2113c101961b8891f080e2c94594963d158100c6088809d0242019400582d106a60e7c044400393de54b4aeb80bf0ef204442f285e10fa605b401880c10b320ad4259801d1c9e125429985e7066211c404e92cd082a0df4172800301420254318807303aa01c43b18c4700d2469494791cc80e7030496689ef2a5a02740398064817f27bc08895d727c238c2044c081022e0d4c0c5933f175101ce0128121003a01cc1a9837d0702103c5c98b7f01c22e72039c96712de1a3c4b64065813a029409089f900ca282c0128a110102283c31a8017003a05c4143858b0a9e2822032c017019a02042a181cd2d86006c332926727724b9c3af8a11043652040f6959d141100ae236801700ae019404e802b06c2033c19c81af05720fd425840658076092c00d80d300ae005c98c8065145203cc290816703320834185831d11022872032c03b04964c6400d8017039a015c31c93d527924cfc032843d1bc629540b38199041a0c2c18e936914a1019602b80170076092c98c801b01a6073403b8a5d017e1f6c0ca8a94805700ec125846d0036034c00b81cd00ae027405b834f06b200ac5148a8300ee1fbc1bd81650b9e1f4c1fa808900e604ea015c01b0076092c02b80170a420b140158065023a287203bc077002d03ce00b81cd142e28a4510827f1231039e17a82f90365034e06f80bd003a34f49ee8b1f0c7a042c0db8c4706b2001402993cf05461d8a03bca2927322972032c017005610f451040578102019402b8069153d015e0408077152200ec02b80d313e6019454f8a97087a005c0e694810eb21b6c00d80e727122964077c5cf007e4c62073c1ed24fd01960408057003600ec12580771522034c4f98017152e) (q (ReplayFast.packedGroup 6 0x2c40038a2900cb005c51280a513c6043c054887f06fa2872003c00700d2019460a89831826303c5a28bd1045201bc050406580d2009459f8069004a30344be806500d20094606801b00ce030c5e6801d03e6088413b948f008e00f436881470b6e5652034c075001a029a003c0070bd6362c033806912fe30440e4862f010202ac5f980ad0a4a1f140588ac281570df45fd81f512fe0e0404a92cd0576103c601406980d22d0c236800100df030c966406980d2147c2908b3912b20e041be8b37259a2cec2078705167901a69668067017a0fd420a840f019601a405781c900de2cdc55d84f503c221fc067406f839218c42e684eb00de155c3c687930f121e2c33e87070cd61b6c3c382ff0622038ca4c81ad01561e9413140af92f625044ac89752c7e043c4bc837d12ee02bc1ee4069881e10541fa8631017a17342fe80690f7e1eac059897b0ff225d2059c631017a17342fe87c10f1e02cc0f09469019f041c5f040cb81a603264ac8b3704522cca05ec27b003902ce3e0878f0f7e1eac27587f280d311b409080690fd2030c3e08abb0f1e13ac748406797ba01d45ec806715722cd4058c0d32599019e0598bd317ba02c403a8bd917be2f6c4b98b3500d20e040338bd4816702cc5ee80b117be2f6c4b984eb166a01a405482791d2102ce5ee80b100ea2f645ef8bdb12e611345ea837d17ae150406793f9166902c65ee802500ea2f62055c1b101ba0532053c007182901b600d93c4801b01d40368c11144e18e40068ac502a22d0c5f580d3004a006c11f80df017a165c0f98193128d00360368a27182218e400e81171bda2fac43a8c0516860a0c04b833508ca11246048bf50bb6003203ac00700ea28a403a800700da18dc0e684071e321d7400e91f517a101d600e80a7080e02ac03a842b00364ee41b3801503e502ae203801b277202f458f842b01a630ca053c0a70132278a053c06d003628944fc8283221210fc96b8a2080eb485c55b406d92b22604003898300da006c053894100ea1d6c970875d0cfa007414180ab002e02c40c440ab9302001c4c1806d0036029c4a081c712fe025c0a98974814f04444ac80d303e501d64bf86352261001e003898112b201b44bf8521003600742c5828500ea0cac4a0407581a64772036c407002d001e00e807518222d0c290800701a600040e6846d1dae111c21e8bf5181201b41bd8947127e57d203ac00700ea00742c580991e32485c3ad875f0f0e1e3c7468b32813300ac4fc4075944a0074040828506d210f40ca8c06800f001c562809900ea007204ccf1913c501d62c58ac30eb61d7c3c3878f05bd001e00e800707f636f45a18dbd039a112c14380b30c32048c59b85c928de146c9fa8b3910aa2144053826f06f62cea003c3f7010218cc04c9431000e032c06480ab2866112c1768209039a06ac3ad87170eba1ccc28f82492bd60ea41a4834701ce186429e88650dda1bdc08086f9253a1c9432d85870f220c6c03a944b266a1d1a083c37d17c503fe31a862f182503ce0e681cb002d01ce0c783f080530d44014906f2205017e097925280bb0dccad94015807e006c00a8097003a044c1dc83bb0822105402e80a500be1ef41c4836d06de15ec3f2847506820cfc735405f97122e04af08b8480bb025c20a841106620dec00d810901020fd4089805f141625a45cb8b85171e04cc0e490850a82033c02e814e80bf04241fa81132056017c1859085014a21d45c0405f8102017c43a80fe80bf02044b283e31719005600a83b9003600fc03980150776006c30783b9007e007481d80a100c60cb43ea8d52802b00fc1fa8113077600541dc80250036007481d80a100be0f34000405f804a597404082bf16fa257c50085690392562c5ad4015804a0eec00d803f003a017c08383b9002a04541be836b053e0a8406987d501e62aaa08ac4251172224c47b405f86e6017c7bb4107804a0eec00d803f003a1d2c1dc80d3032a103c2ac837d06d60a7c15040ff940a0f8c00b40f189d62cb203fc07f008d03560ff8fe680cf18c428f844d00cd02660e682d6812f0c1c04b800301a603541dd83ad0216000ca43801b113e029404c87bd05b2035e1b3801c81ab025c06180d5075e521c089801b2aca2b9c00180d307ea042c44f80a50a4e02643de82d907564bf206ac0d5105a007206ac0970822000c085826709fe56c40fe82cf0b3a406204bc0d5012e034c00d87d701ae0c4c08489ef078e231c3c2857c81af10440fc810a81ab025c2cb859500360c140ef40978186034c1fa84ed15ce025c06a80d701e22cac4a98ac302560472078c28910ee112c3ac875b0db64b8407880a9020e4d941bd8c9081e3269ca3d897e81af035c1fb8385134d035e5758953161e51f43ac92e72bfa2b0a06ac0970186034c27683f50a4203546de8abf012e030c06a83f51b7a1fbc0698ab90dbe047206ac0c301a6025c2908ae7082211444a28955129a25042e680fe812f030c06984ed0822035c06a89cf002e26a4099815901e2271c04b898281e30fd457389a926d60dec4de40d581860fd4069841115ce03c406b964d0fde02a43ac81af25ce033c5ff8bdf15ce0fd49b5837b01a903c659689dd1a3e015c652828d02b24dac67d837b0b36344206bc46d01a60fd405fc0bf12ad030e20a80c281ab32545fb89bd2806) (ReplayFast.packedGroup 6 0xabc00c92d525e60e0c243402780ce001c00d801d009601a406283b71b1e005c02e800c802f4b344e6802706ce005a034c4d900a612ec1d88037003a012c0e7925329ea433471b869d24e61c94a1483b71b1e015c0a38401046a08cc08c956f20e5019e00e804b05f60cda02fc04b05f2017c1dd804480cb08d47ff9191235646d417b836280bf012cae582f905f608d48c6405d85d6051c02ac23501f500ee025803b0482203a01dc04b007501360258047048208d479b4011803600740258055072e20b401e8499002a00fc7d9925100fe013428180110b6e0ecc77e91c8809b015402587d504260132008c07f006e00f4097804b00be140c09b869d0b6e100439280112956476202ac04b04860f3a025c04b00060dd2025c04b00aa016600d84cd06ca4ee4a5d404b803a015400d80590096040ca099319025101660ff94eb027222bc1098183219d015e051804680ab006c9e7801d000e087c0e7805700ba015412192c924c200fc6d487d524a64ebc34e9023240a48547cb914524e63854a1481370f9a014cab7811880ab017402b8055003a006c01e803f24c2128c032805118961f5429c84910b6e136414f805880cb011c9d791c9227616dc50f405d80ae015400e801b000e087c02e824103fe575c72d94bb1c4a000c0cb8021221e01949d78b7d16b604844af8a011f8a05ec08c405da592007400d804702720f1472d94bb0006065c251804f028e01441f4853880af015400d93cf003a572c0758243048203e424492610ba606a492986a50dea015c84a909905f63cea02bc2e721464cec198953901e9015602a8057002a006c00e94bb0006173c02d824100ba019610782111f91017600a8121275e395a02dc015003a04e4027805118964954248835f0631013e0908117009d015e00a801d03fe104c09c88c12286005400d801d03fe53ac1b188af008e4ebc1f480d3012e183c1b3800315b9015600e801500aa15dc6a882e70036396ca5d8e432772070424a805c80ab07fc20983c9008d0146043805a809f0034500404d847a461a01dc03b02710116022824114c901161658138807708ec89a402b89f235f42e086ed04f607a2013c175005603040228027012e0d641ec84b1012e00fc0ba80c1066211c44f782e700360f0401d804d07ce000c046404da4120e4424f9692807706dc623804329221d8a015c04501520e24015802700360714003803b27821994973800706620b9c054841b189609ac1ca82af03da01ac06d930323410116054804d008a006c0e28c4b03da268c0034045804e05d474f802b004e0dec02783f70152001c01d80451a61013e01580a9003634b4a31827519e5013601381751d3d01061af8388805700ac020803f01ad010e6198c47028e0752020c00d004d00ae01580070152071406693c1054e1992015c01b189607b40138097111a02a40e2826b000e12440068291019a4f040a18665003a0214973836702aa056c9818d93081a3272013c0a9003607140008007019a009c9e086670cca19f4973802b0066312c0f69303012a015c10595ef190100ce003829102ea0444a5980c1007e0cc40ea8c250082311c070927f279e1d8c027801c805708fc013c001123e001c06680a9038a4f0401580330cca19ac1538793004e590c1c5838d26ea34b414480a902ea0a9429a8d228067001c04a8071278d00ae05481c5000e4f04933875f019a0004105942311fd009e0668089193d003601d800d0036001c02b80270056010c01989f08087005c00d8ea3003a4ee415b40338036001c09293b914ad00ae04b8057002e029400380f30c721fbc9ea933f277200cc1fc82af005607740218815085a294c3eb839d0bbe307c0b14043a772005c4f3939901ca0274aff403380ae005c0038a5b03de20549cc80d913ea027410a8213206a4322013ca0f002e015c2f58a0b0e461fec3fb80a500360b9c0138121006628241bd87d7055e2814140936905720c2cac1835f075a12c2013c0f3014a08fc9e985851d36009c503403b801a0b9c00380170076015c0268a0b14221fdc3fd8a0f00a210f450480432b3a00744ff815d13f901462a195eb00a230f2026c057002e001c02a80f30c721fbc9ea933f009a0d3401589f728b602a49828076809b005c02b80070c7203cc9ea933f0fde36f4015804d13da4c14a2d405580ae150c00b80cd15362a643188521148e168402a8a5700064c649d689f080a303342a1933f1b321e0c3ac84b509c64b9c36d80512605003601d83810495001e003847d0019001e00695d1000e27e4003800d0162019400680251451001e033800d003a0094003858b00d1019e0008b42800f00340128067000e01a2033c06f001a0df405892cd081e019c4bf897512f608bc4bc406780de0074033811715860d2c55d400780de001c00e8003263201d418c806712ed01d6006801d00de0a1401280ff03222b0c55d84eb07dd01be064808080d3304c050834b1305019e0e4800d004a000407f958b178a0d2c5e7400d801a01d4033400d801a001c0018b3f12fa006c0348ac101520344808400d967e001c605801b0a424ee4006406981de001a033c069181900360338c0e800f001c00689f880cf01d4053400d800e019c012800d1445019e003806700de0264511406f80ce001c00b8a25144628a46de89e280cf)))) (q (q (ReplayFast.packedGroup 5 0x8c82d4003802a20b44f780030459004e0088019003a002400a809707ea0b9c01385850242016c02785e90516060478f8e570026094a013c009082a006400e8015012e133c1828121001a120c1a9810480474164129904c80430044174912e80330c1c004c01105ce00740068009007e000c060802729660cc496680430242013c00583d906b20a1c79a905b209a01ac1154009801a0074004801906120dd4014802300425592014c8d7009a4992011c027259a014401d888c80330044016880700b2225c00780190076008a004c00d05ce00740248029004a00ac0ec8d1b27a6009469e81110c1a183c0208d3f0bb2165c0048173031a1aca015c01106e2001c013804b1b1e370401a803b01020484027800b0a8639d40bd8f350652033404f802b02860cea014c011003a003402482e70072346c966802927c207f46258051008e00f410c90f5218243647e990c9067a13642f74029802200dc014805100c23d8c62540398022009c6c7803b0242013c02882871e6a00e44b7403b802200ec01a4051889e0482024c05100da0044173804b105a363c1d883010092051c82280ed20910146008802d00a20ef415787e5259a01841028719065218fa028c011005a20b46c784cd006a1664157832504c24b342038fd88043389401095d6809b129cb1140418612443c0498040809700447ac911e8093004412e8f468043443c0104045802217d471d403780220b6c0088037005a00f410c90c121a60b840b74035802200d201dc26b042a401a01bc011043243d41a18fd2806b03a47df40278022015c877401980223d640a382c88027004410e905a80230074025801b0022004c023804d046a005401f83bd1eda3c947b88f750076047a009c01b003a012c00c80131c9e00f400a803f00c9004e00d93cf006e001c00e804b039e017c0138015007e00d40288539111a312c149805303da00ec11a835b093a0f447598d830a8605240a180cd0dee0cec0aa80f7257a01e4009403b809600ec1078211200100ee025807c806b4f3c00e8035275e012c89b8235227500d601b92530d4a198434e92732526001c0258efd026e38543e69429007608d41118221044a40148e380352ace46f42489150807745f47fe81190fd601ec0bd80b4804f006c00e804b008a00ec0298efd004e000ca59805c804f00740258045003603146258491004e016c08682eb07a1009e025824100a9006600e804b077a371c266800700360074025803b00a613640338027013a01241898003103e4b34a59801900bb0754120823b105d00660258d8f097600dc04094f5219a38dc4878f010a8603340e48635080e) (ReplayFast.packedGroup 4 0x312c98880050b2e058c123950f005e01ca011c01d00120064050802701de1ba200cc0090032008c01484170c1a183c2ec843102c500a600e80090142009c00c8d52804f0044038828521e9008e011801900121834088860f1aa62c7c0f98c4b139a02740194023802200240508019003a008c89090f5050e2732011c0a1012a14846a94019803a002401280a10176004400e8009259a005401280a1012a43d409c8521009d004e00882db002a09cc1de880704723f3c17d8ad4801f004416d800f01aa0bec44b400d802244747ab82fb2249002e0088f5b22560bec89040098026006404e8097003a00541fa800908fa10440cd85cf02aa02040058007001a03340e481af05222d840478b63172e2db436b95ae803300740098009002a0e8400c40138012008c00980051192009c2bb817d0b55009e00e8009002600140138309259a363c2e794b3001a010c78082cd016e0e22013c2af05dd008e0048013000a007400fc82d0b9e0dd2009c00908fa0654009819f024e0ef438e925f003e075c1c4835f027a4f841974013801200740098023077e4c6494240238612006423e8fb3077e049c2bc871d206a007c085809080331df4a26822d1059004e18080628013004400980090626025c00e801507ea0b9c00185850182013c1988f35208a)) (q (ReplayFast.packedGroup 3 0x34c1db92eb2976020495390f90ab2393c1be8244801b4b34001c015003d000600c8009003a0004012860f0006105c2cb93d30b2a10c40da40038022004c13980591b1e005c487400180220064004801d05b6004c000800327c200341db90f907ca01442e280e0801b00449f08495002609cc1c684cd00b200342cc81e31c9e0e8c1d3400380220b6c007882d07ea0dd40288171050a00c405f40018022006416d80090002125496683b7081e43e416e836b06fa3adc030400180220074004801900260b6c00780d50042000c02284390002402407840198012006401180251aa6034c012860d0222183c2ec8b1f03e6) (q (ReplayFast.packedGroup 2 0xff42758080800b0044307809b05b60094139838d077a067c05c80c70336353404593d30121000e000801900120074003800d0006161400283f501a6020483a83fc800b004413984cd077a01642cc80c71b1e543c0f540038006002c007800500220b6c022903501fa10e2006c011032a00349668083002a) (ReplayFast.packedGroup 0 0x36002400e80190002000c012860f0136001400a80d31c9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32285 : (runProg 6 (evenMask 217) (s32285,get4 s32285 0) p32285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h82 h84 h86 h88 h92 h96 h104 h106 h110
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u94 := (R u96 (R u92 (R u88 Z1643 88) 92) 96)
  have u80 := (R u96 (R u92 (R u88 Z1649 88) 92) 96)
  have u128 := (R u96 (R u92 (R u88 Z1650 88) 92) 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32285 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4062 u76 76) u87 87),Z6969,(R u1 Z3 1)⟩,⟨(R Z1075 u87 87),(R (R Z4942 u76 76) u86 86),Z7747,(R Z1075 u87 87)⟩,⟨Z2252,(R Z5495 u87 87),Z2252,Z2252⟩,⟨Z3201,(R Z6204 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4318 u87 87) u91 91),(R Z7119 u94 94),(R u1 Z206 1)⟩,⟨Z1510,(R (R Z5034 u76 76) u124 124),Z1510,Z1510⟩,⟨(R u49 Z2510 49),(R (R Z5647 u91 91) u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3437,(R (R Z6520 u94 94) u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z437 65),(R Z4684 u120 120),(R (R Z7254 u82 82) u116 116),(R u65 Z437 65)⟩,⟨(R u104 Z1845 104),Z5160,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2727 113),(R Z5825 u120 120),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3649,Z6684,Z3649,Z3649⟩⟩,⟨⟨Z688,(R (R (R Z4811 u72 72) u87 87) u124 124),(R Z7583 u94 94),Z688⟩,⟨(R u104 Z2067 104),(R Z5384 u86 86),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u113 Z2958 113),(R Z6036 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3814,(R (R Z6833 u68 68) u94 94),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4109 u76 76) u120 120),Z6999,(R u65 Z25 65)⟩,⟨Z1236,(R (R Z4961 u76 76) u87 87),(R Z7792 u110 110),Z1236⟩,⟨Z2303,(R Z5522 u90 90),Z2303,Z2303⟩,⟨(R u63 Z3244 63),(R Z6255 u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z251,(R Z4376 u90 90),Z7144,Z251⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5056 u76 76) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),(R Z5703 u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,(R Z6555 u110 110),Z3491,Z3491⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4733 u72 72) u76 76),(R Z7285 u82 82),(R Z484 u42 42)⟩,⟨Z1905,(R Z5185 u124 124),Z1905,Z1905⟩,⟨Z2768,(R Z5862 u124 124),Z2768,Z2768⟩,⟨Z3686,(R (R Z6714 u68 68) u82 82),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4836 u72 72) u91 91) u124 124),(R Z7608 u110 110),(R u15 Z726 15)⟩,⟨(R u106 Z2113 106),(R (R Z5409 u86 86) u120 120),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3025 63),Z6084,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3849,(R (R Z6853 u68 68) u116 116),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4150,(R Z7034 u116 116),(R u1 Z43 1)⟩,⟨Z1305,(R (R Z4982 u76 76) u91 91),(R Z7845 u110 110),Z1305⟩,⟨Z2356,(R Z5561 u90 90),Z2356,Z2356⟩,⟨Z3320,Z6319,Z3320,Z3320⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R (R Z4464 u91 91) u124 124),(R (R (R Z7177 u82 82) u83 83) u94 94),(R (R Z297 u72 72) u86 86)⟩,⟨Z1785,(R Z5098 u87 87),Z1785,Z1785⟩,⟨(R u49 Z2548 49),Z5775,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3538,(R Z6591 u116 116),Z3538,Z3538⟩⟩,⟨⟨Z567,(R (R Z4753 u72 72) u87 87),(R (R Z7351 u83 83) u94 94),Z567⟩,⟨Z1942,(R (R (R Z5324 u86 86) u87 87) u120 120),Z1942,Z1942⟩,⟨(R u63 Z2814 63),Z5934,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3730,(R (R Z6744 u68 68) u110 110),Z3730,Z3730⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4879 u72 72),(R Z7692 u94 94),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R (R Z5429 u87 87) u90 90) u124 124),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3095 u28 28),Z6120,(R Z3095 u28 28),(R Z3095 u28 28)⟩,⟨Z3877,Z6888,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4262 u86 86) u91 91),(R (R Z7057 u83 83) u94 94),(R u65 Z129 65)⟩,⟨Z1469,(R Z5013 u76 76),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5586 u90 90) u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3378,Z6431,Z3378,Z3378⟩⟩,⟨⟨(R Z375 u40 40),Z4576,(R (R Z7223 u82 82) u110 110),(R Z375 u40 40)⟩,⟨Z1814,(R Z5123 u91 91),Z1814,Z1814⟩,⟨(R (R Z2645 u83 83) u116 116),Z5792,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3595,Z6628,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4790 u72 72) u86 86),(R Z7450 u116 116),(R u79 Z645 79)⟩,⟨Z1977,(R (R Z5346 u86 86) u91 91),Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R Z5999 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3762,(R (R Z6782 u68 68) u94 94),Z3762,Z3762⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4905 u76 76) u86 86),(R (R (R Z7727 u94 94) u110 110) u116 116),(R Z887 u20 20)⟩,⟨Z2219,(R Z5464 u87 87),Z2219,Z2219⟩,⟨(R u127 Z3163 127),(R Z6159 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R Z4002 u72 72),(R (R Z6914 u82 82) u116 116),(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4068 u76 76) u90 90),(R Z6986 u94 94),(R u1 Z7 1)⟩,⟨Z1084,(R (R Z4947 u76 76) u86 86),(R Z7760 u116 116),Z1084⟩,⟨Z2262,(R (R Z5501 u87 87) u124 124),Z2262,Z2262⟩,⟨(R (R Z3225 u94 94) u128 128),(R Z6216 u82 82),(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4332 u87 87),(R (R Z7124 u94 94) u110 110),(R u65 Z221 65)⟩,⟨Z1520,(R (R Z5044 u76 76) u120 120),Z1520,Z1520⟩,⟨(R u49 Z2516 49),(R Z5669 u120 120),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3454,(R Z6525 u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z447 65),(R Z4700 u120 120),(R (R Z7261 u82 82) u110 110),(R u65 Z447 65)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5164,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2738 113),(R Z5829 u120 120),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3658,(R (R Z6692 u110 110) u116 116),Z3658,Z3658⟩⟩,⟨⟨Z692,(R (R Z4816 u72 72) u90 90),(R Z7587 u94 94),Z692⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R Z5388 u86 86) u124 124),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨Z2969,Z6051,Z2969,Z2969⟩,⟨Z3826,(R (R Z6837 u68 68) u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4114 u76 76) u124 124),Z7010,(R u65 Z30 65)⟩,⟨Z1259,(R (R Z4965 u76 76) u87 87),(R Z7808 u110 110),Z1259⟩,⟨Z2319,(R Z5542 u90 90),Z2319,Z2319⟩,⟨(R u127 Z3255 127),(R Z6271 u83 83),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z261,(R (R Z4410 u90 90) u120 120),Z7150,Z261⟩,⟨Z1735,(R Z5078 u86 86),Z1735,Z1735⟩,⟨(R u113 Z2535 113),Z5755,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,Z6563,Z3498,Z3498⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4738 u72 72) u76 76) u91 91),(R (R Z7289 u82 82) u110 110),(R (R Z506 u76 76) u90 90)⟩,⟨Z1919,Z5189,Z1919,Z1919⟩,⟨Z2776,(R Z5868 u124 124),Z2776,Z2776⟩,⟨Z3701,(R Z6721 u68 68),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z730 15),(R Z4848 u72 72),(R Z7623 u110 110),(R u15 Z730 15)⟩,⟨Z2135,(R Z5414 u86 86),Z2135,Z2135⟩,⟨Z3042,(R Z6092 u116 116),Z3042,Z3042⟩,⟨Z3859,(R (R Z6860 u68 68) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4172,(R Z7040 u82 82),(R u65 Z68 65)⟩,⟨(R Z1310 u28 28),(R (R (R Z4988 u76 76) u91 91) u120 120),(R (R Z7850 u110 110) u116 116),(R Z1310 u28 28)⟩,⟨Z2363,(R Z5565 u90 90),Z2363,Z2363⟩,⟨Z3326,Z6331,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z302 15),Z4478,(R (R Z7191 u82 82) u94 94),(R u15 Z302 15)⟩,⟨Z1789,(R (R Z5102 u90 90) u91 91),Z1789,Z1789⟩,⟨(R u113 Z2572 113),Z5779,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3553,Z6599,Z3553,Z3553⟩⟩,⟨⟨Z583,(R Z4759 u72 72),Z7415,Z583⟩,⟨(R Z1950 u40 40),(R (R Z5330 u86 86) u90 90),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2826 63),(R Z5956 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3737,(R (R Z6749 u68 68) u82 82),Z3737,Z3737⟩⟩,⟨⟨(R u15 Z763 15),(R Z4890 u72 72),(R Z7696 u94 94),(R u15 Z763 15)⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z5435 u87 87) u91 91),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u63 Z3125 63),Z6131,(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z3881,Z6899,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z150,(R Z4294 u86 86),Z7074,Z150⟩,⟨Z1491,(R (R Z5019 u76 76) u124 124),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5615 u91 91) u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3395,(R Z6440 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4581 u124 124),(R (R Z7239 u82 82) u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1820,Z5134,Z1820,Z1820⟩,⟨Z2661,Z5806,Z2661,Z2661⟩,⟨Z3613,(R Z6660 u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4795 u72 72) u86 86),Z7466,(R u79 Z656 79)⟩,⟨(R Z2002 u40 40),(R (R Z5351 u86 86) u91 91),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2929 49),(R Z6011 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3767,(R Z6791 u68 68),Z3767,Z3767⟩⟩,⟨⟨(R Z941 u20 20),(R Z4911 u76 76),(R (R Z7731 u94 94) u116 116),(R Z941 u20 20)⟩,⟨Z2235,(R (R Z5470 u87 87) u120 120),Z2235,Z2235⟩,⟨Z3175,Z6167,Z3175,Z3175⟩,⟨(R Z4032 u72 72),(R (R Z6921 u83 83) u94 94),(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4084 u76 76),(R Z6990 u94 94),(R u1 Z15 1)⟩,⟨Z1094,(R (R Z4951 u76 76) u86 86),(R Z7764 u110 110),Z1094⟩,⟨(R u106 Z2270 106),(R (R (R Z5506 u87 87) u120 120) u124 124),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u63 Z3233 63),(R (R Z6224 u82 82) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4356 u87 87),Z7128,(R u65 Z232 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5048 u76 76) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2522 49),(R Z5677 u120 120),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3460,(R Z6532 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z455,Z4708,(R (R Z7268 u82 82) u110 110),Z455⟩,⟨Z1885,Z5171,Z1885,Z1885⟩,⟨(R u113 Z2745 113),(R Z5836 u120 120),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3666,(R Z6700 u110 110),Z3666,Z3666⟩⟩,⟨⟨Z696,(R (R Z4821 u72 72) u90 90),(R Z7594 u116 116),Z696⟩,⟨Z2096,(R (R Z5394 u86 86) u120 120),Z2096,Z2096⟩,⟨(R Z2990 u42 42),Z6063,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3830,(R (R Z6844 u68 68) u110 110),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z35,(R Z4128 u86 86),Z7014,Z35⟩,⟨(R (R Z1285 u90 90) u91 91),(R (R Z4971 u76 76) u90 90),(R (R Z7812 u110 110) u116 116),(R (R Z1285 u90 90) u91 91)⟩,⟨(R Z2342 u110 110),(R (R Z5548 u90 90) u120 120),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3266 63),(R (R Z6284 u83 83) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z269,(R Z4419 u90 90),(R Z7163 u110 110),Z269⟩,⟨(R u106 Z1752 106),(R (R Z5086 u86 86) u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2540 113),(R Z5759 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,Z6571,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4743 u72 72) u76 76),(R (R Z7296 u83 83) u94 94),(R u15 Z518 15)⟩,⟨Z1924,(R (R (R Z5313 u86 86) u87 87) u90 90),Z1924,Z1924⟩,⟨(R Z2800 u120 120),(R (R Z5872 u120 120) u124 124),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3716,(R (R Z6728 u68 68) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4866 u72 72) u124 124),(R (R Z7627 u110 110) u116 116),(R u15 Z735 15)⟩,⟨(R u106 Z2170 106),(R (R (R Z5418 u87 87) u90 90) u91 91),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3073,Z6100,Z3073,Z3073⟩,⟨Z3863,(R (R Z6875 u68 68) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4253 u86 86) u87 87),(R Z7045 u82 82),(R u1 Z90 1)⟩,⟨Z1357,(R Z4994 u76 76),Z1357,Z1357⟩,⟨(R Z2370 u42 42),(R Z5577 u90 90),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3341,Z6343,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z315 15),(R Z4504 u120 120),(R Z7197 u82 82),(R u15 Z315 15)⟩,⟨Z1798,(R Z5107 u90 90),Z1798,Z1798⟩,⟨Z2594,(R Z5783 u120 120),Z2594,Z2594⟩,⟨Z3574,Z6611,Z3574,Z3574⟩⟩,⟨⟨(R Z590 u28 28),(R Z4764 u72 72),(R Z7434 u94 94),(R Z590 u28 28)⟩,⟨Z1956,(R (R Z5336 u86 86) u90 90),Z1956,Z1956⟩,⟨Z2860,(R (R Z5964 u68 68) u82 82),Z2860,Z2860⟩,⟨Z3745,(R (R Z6755 u68 68) u82 82),Z3745,Z3745⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4894 u72 72),(R (R Z7709 u94 94) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2193,(R (R Z5442 u87 87) u91 91),Z2193,Z2193⟩,⟨(R u63 Z3137 63),Z6139,(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨Z3886,(R Z6904 u82 82),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4302 u86 86) u120 120),Z7097,Z163⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5025 u76 76),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2467,(R (R Z5622 u91 91) u120 120),Z2467,Z2467⟩,⟨Z3412,Z6448,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z414 1),Z4606,(R (R (R Z7244 u82 82) u94 94) u110 110),(R u1 Z414 1)⟩,⟨Z1827,Z5151,Z1827,Z1827⟩,⟨(R Z2671 u20 20),Z5810,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3635,Z6668,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4799 u72 72) u87 87) u90 90),(R Z7479 u110 110),(R u79 Z660 79)⟩,⟨(R u104 Z2009 104),(R Z5373 u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2940 113),(R (R Z6019 u68 68) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3774,(R Z6813 u68 68),Z3774,Z3774⟩⟩,⟨⟨Z1027,(R Z4917 u76 76),(R Z7737 u110 110),Z1027⟩,⟨Z2240,(R Z5477 u87 87),Z2240,Z2240⟩,⟨Z3191,(R Z6176 u82 82),Z3191,Z3191⟩,⟨(R (R Z4042 u72 72) u124 124),Z6938,(R (R Z4042 u72 72) u124 124),(R (R Z4042 u72 72) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4098 u76 76),Z6995,(R u65 Z21 65)⟩,⟨Z1141,(R (R Z4956 u76 76) u87 87),(R Z7773 u116 116),Z1141⟩,⟨Z2295,(R (R Z5515 u90 90) u91 91),Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R Z6232 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4366 u87 87),(R Z7134 u116 116),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5052 u76 76) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),Z5694,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,Z6547,Z3465,Z3465⟩⟩,⟨⟨Z476,(R (R Z4722 u120 120) u124 124),(R (R Z7280 u82 82) u116 116),Z476⟩,⟨Z1896,(R Z5181 u124 124),Z1896,Z1896⟩,⟨Z2757,(R Z5857 u120 120),Z2757,Z2757⟩,⟨Z3675,(R Z6708 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z4825 u72 72) u90 90),(R Z7601 u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z2107 u42 42),(R (R Z5405 u86 86) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6072,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,⟨Z3842,(R Z6848 u68 68),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4136 u90 90),(R Z7028 u116 116),(R u1 Z39 1)⟩,⟨Z1295,(R (R (R Z4976 u76 76) u90 90) u120 120),Z7836,Z1295⟩,⟨Z2347,(R Z5555 u90 90),Z2347,Z2347⟩,⟨(R u63 Z3272 63),Z6311,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z291,(R Z4450 u91 91),(R Z7169 u110 110),Z291⟩,⟨Z1765,(R Z5090 u87 87),Z1765,Z1765⟩,⟨(R u49 Z2544 49),Z5764,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3524,Z6583,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4748 u72 72) u76 76) u120 120),(R Z7331 u83 83),(R u15 Z531 15)⟩,⟨Z1932,(R (R Z5318 u86 86) u87 87),Z1932,Z1932⟩,⟨(R Z2804 u86 86),(R Z5890 u83 83),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3724,(R (R Z6737 u68 68) u94 94),Z3724,Z3724⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4873 u72 72) u120 120),Z7632,(R u79 Z747 79)⟩,⟨(R u106 Z2177 106),(R (R Z5425 u87 87) u90 90),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3088,(R Z6108 u83 83),Z3088,Z3088⟩,⟨Z3873,(R (R Z6879 u68 68) u110 110),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4257 u86 86) u90 90),(R (R Z7050 u82 82) u116 116),(R u1 Z101 1)⟩,⟨Z1447,(R (R Z4999 u76 76) u120 120),Z1447,Z1447⟩,⟨(R Z2374 u42 42),(R (R Z5582 u90 90) u124 124),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3357,(R Z6407 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z344 79),Z4512,(R (R Z7216 u82 82) u94 94),(R u79 Z344 79)⟩,⟨Z1809,(R (R Z5113 u90 90) u124 124),Z1809,Z1809⟩,⟨(R u49 Z2598 49),(R Z5787 u120 120),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3579,(R Z6619 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4784 u72 72) u86 86) u87 87),(R (R Z7441 u94 94) u116 116),(R u15 Z621 15)⟩,⟨(R u104 Z1963 104),(R (R Z5340 u86 86) u91 91),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z5988 u68 68) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3758,(R (R (R Z6761 u68 68) u82 82) u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4900 u72 72),(R Z7722 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2210,(R Z5450 u87 87),Z2210,Z2210⟩,⟨(R u127 Z3152 127),Z6151,(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R (R Z3988 u72 72) u86 86),(R Z6909 u82 82),(R (R Z3988 u72 72) u86 86),(R (R Z3988 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨Z194,(R Z4310 u86 86),(R Z7104 u116 116),Z194⟩,⟨Z1506,(R Z5030 u76 76),Z1506,Z1506⟩,⟨(R Z2478 u40 40),(R Z5639 u91 91),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3432,(R Z6511 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u1 Z424 1),(R Z4640 u120 120),(R Z7248 u82 82),(R u1 Z424 1)⟩,⟨Z1834,(R Z5155 u124 124),Z1834,Z1834⟩,⟨(R u49 Z2707 49),(R (R Z5814 u120 120) u124 124),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,(R Z6676 u110 110),Z3642,Z3642⟩⟩,⟨⟨Z678,(R (R Z4805 u72 72) u87 87),(R Z7485 u110 110),Z678⟩,⟨Z2029,(R Z5378 u86 86),Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z6028 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3799,(R Z6817 u68 68),Z3799,Z3799⟩⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R (R (R Z4937 u76 76) u86 86) u87 87),Z7743,(R (R Z1070 u86 86) u87 87)⟩,⟨Z2248,(R Z5484 u87 87),Z2248,Z2248⟩,⟨Z3197,(R Z6195 u82 82),Z3197,Z3197⟩,⟨(R (R Z4058 u76 76) u86 86),Z6944,(R (R Z4058 u76 76) u86 86),(R (R Z4058 u76 76) u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4063 u76 76) u87 87),Z6970,(R u1 Z4 1)⟩,⟨Z1081,(R (R Z4943 u76 76) u86 86),Z7754,Z1081⟩,⟨Z2259,(R (R Z5496 u87 87) u120 120),Z2259,Z2259⟩,⟨Z3203,(R Z6211 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4320 u87 87) u91 91),(R Z7120 u94 94),(R u1 Z211 1)⟩,⟨Z1517,(R Z5035 u76 76),Z1517,Z1517⟩,⟨(R u49 Z2511 49),Z5663,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3439,(R (R Z6521 u94 94) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z440 65),(R Z4688 u124 124),(R Z7255 u82 82),(R u65 Z440 65)⟩,⟨Z1846,Z5161,Z1846,Z1846⟩,⟨(R u113 Z2731 113),(R Z5826 u124 124),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3651,Z6687,Z3651,Z3651⟩⟩,⟨⟨Z689,(R (R Z4812 u72 72) u87 87),(R (R Z7584 u94 94) u110 110),Z689⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z5385 u86 86),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z2961,(R Z6040 u83 83),Z2961,Z2961⟩,⟨Z3816,(R (R Z6834 u68 68) u94 94),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4110 u76 76) u120 120),Z7000,(R u65 Z27 65)⟩,⟨Z1238,(R (R Z4962 u76 76) u87 87),(R Z7794 u116 116),Z1238⟩,⟨Z2304,(R Z5528 u90 90),Z2304,Z2304⟩,⟨(R u63 Z3247 63),(R Z6256 u83 83),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z256,(R Z4384 u90 90),Z7147,Z256⟩,⟨Z1712,(R (R Z5073 u86 86) u87 87),Z1712,Z1712⟩,⟨(R u113 Z2532 113),Z5704,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,(R Z6556 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R Z485 u42 42),(R (R (R Z4735 u72 72) u76 76) u86 86),(R Z7286 u82 82),(R Z485 u42 42)⟩,⟨Z1906,Z5186,Z1906,Z1906⟩,⟨Z2769,(R Z5863 u120 120),Z2769,Z2769⟩,⟨Z3688,(R Z6716 u68 68),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z727 15),(R Z4840 u72 72),Z7611,(R u15 Z727 15)⟩,⟨(R u106 Z2115 106),(R Z5411 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3031 63),(R Z6087 u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3854,(R Z6854 u68 68),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4152,Z7036,(R u1 Z44 1)⟩,⟨Z1306,(R (R Z4983 u76 76) u91 91),(R Z7846 u116 116),Z1306⟩,⟨Z2357,(R Z5562 u90 90),Z2357,Z2357⟩,⟨Z3323,Z6320,Z3323,Z3323⟩⟩,⟨⟨(R Z298 u86 86),(R Z4466 u91 91),(R (R Z7178 u82 82) u83 83),(R Z298 u86 86)⟩,⟨Z1786,(R (R Z5099 u87 87) u120 120),Z1786,Z1786⟩,⟨(R u49 Z2549 49),(R Z5776 u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3539,(R Z6592 u116 116),Z3539,Z3539⟩⟩,⟨⟨Z574,(R (R Z4754 u72 72) u90 90),(R (R Z7352 u83 83) u94 94),Z574⟩,⟨Z1943,(R (R (R Z5325 u86 86) u87 87) u124 124),Z1943,Z1943⟩,⟨(R u63 Z2815 63),(R Z5942 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3732,(R (R Z6745 u68 68) u116 116),Z3732,Z3732⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4880 u72 72) u120 120),(R (R Z7693 u94 94) u110 110),(R u15 Z759 15)⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z5430 u87 87) u90 90),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3096 u28 28),(R Z6125 u94 94),(R Z3096 u28 28),(R Z3096 u28 28)⟩,⟨Z3878,(R Z6890 u94 94),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4266 u86 86),(R Z7067 u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1470,(R Z5015 u76 76),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5608 u91 91),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3380,Z6432,Z3380,Z3380⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4577 u120 120),(R (R Z7224 u82 82) u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨Z1815,(R Z5126 u91 91),Z1815,Z1815⟩,⟨Z2652,Z5802,Z2652,Z2652⟩,⟨Z3596,Z6655,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4791 u72 72) u86 86),Z7451,(R u79 Z646 79)⟩,⟨Z1989,(R (R Z5348 u86 86) u91 91),Z1989,Z1989⟩,⟨(R u49 Z2921 49),(R Z6000 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3763,(R Z6783 u68 68),Z3763,Z3763⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z4906 u76 76) u87 87),(R (R Z7728 u94 94) u110 110),(R Z888 u20 20)⟩,⟨Z2223,(R Z5465 u87 87),Z2223,Z2223⟩,⟨(R u127 Z3164 127),(R Z6160 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R Z4012 u72 72),(R Z6915 u82 82),(R Z4012 u72 72),(R Z4012 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4072 u76 76) u91 91),(R Z6987 u94 94),(R u1 Z8 1)⟩,⟨Z1085,(R (R Z4948 u76 76) u86 86),Z7761,Z1085⟩,⟨(R Z2263 u42 42),(R (R Z5503 u87 87) u120 120),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R (R (R Z3226 u94 94) u110 110) u128 128),(R (R Z6219 u82 82) u110 110),(R (R (R Z3226 u94 94) u110 110) u128 128),(R (R (R Z3226 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4340 u87 87),(R (R Z7125 u94 94) u116 116),(R u65 Z225 65)⟩,⟨Z1525,(R (R Z5045 u76 76) u124 124),Z1525,Z1525⟩,⟨(R u49 Z2517 49),(R Z5670 u124 124),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3455,(R Z6527 u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z449 65),(R Z4701 u124 124),(R (R Z7262 u82 82) u116 116),(R u65 Z449 65)⟩,⟨Z1871,Z5166,Z1871,Z1871⟩,⟨(R u113 Z2739 113),Z5831,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,(R Z6695 u110 110),Z3661,Z3661⟩⟩,⟨⟨Z693,(R (R Z4817 u72 72) u90 90),Z7588,Z693⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z5389 u86 86),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨Z2978,Z6052,Z2978,Z2978⟩,⟨Z3827,(R (R Z6838 u68 68) u94 94),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4116 u76 76) u124 124),Z7011,(R u65 Z31 65)⟩,⟨Z1260,(R (R Z4967 u76 76) u90 90),(R Z7809 u116 116),Z1260⟩,⟨Z2339,(R Z5543 u90 90),Z2339,Z2339⟩,⟨(R u127 Z3257 127),(R Z6272 u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z262,(R (R Z4412 u90 90) u120 120),Z7151,Z262⟩,⟨(R Z1736 u42 42),(R Z5083 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2536 113),Z5756,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,Z6564,Z3500,Z3500⟩⟩,⟨⟨Z512,(R (R Z4739 u72 72) u76 76),(R (R Z7290 u82 82) u116 116),Z512⟩,⟨Z1920,(R (R Z5190 u120 120) u124 124),Z1920,Z1920⟩,⟨Z2778,(R (R Z5869 u120 120) u124 124),Z2778,Z2778⟩,⟨Z3703,(R Z6722 u68 68),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z731 15),(R Z4859 u72 72),(R Z7624 u116 116),(R u15 Z731 15)⟩,⟨(R u106 Z2164 106),(R (R (R Z5415 u86 86) u120 120) u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u127 Z3056 127),Z6095,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3860,(R Z6869 u68 68),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4176,(R (R Z7042 u82 82) u94 94),(R u65 Z70 65)⟩,⟨(R Z1311 u28 28),(R (R (R Z4989 u76 76) u91 91) u124 124),(R Z7851 u110 110),(R Z1311 u28 28)⟩,⟨Z2364,(R Z5573 u90 90),Z2364,Z2364⟩,⟨Z3327,(R Z6336 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z305 15),Z4498,(R Z7192 u82 82),(R u15 Z305 15)⟩,⟨Z1791,(R Z5103 u90 90),Z1791,Z1791⟩,⟨(R u113 Z2573 113),(R Z5780 u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3563,Z6600,Z3563,Z3563⟩⟩,⟨⟨(R Z586 u28 28),(R Z4760 u72 72),Z7417,(R Z586 u28 28)⟩,⟨(R u104 Z1951 104),(R (R Z5331 u86 86) u90 90),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u127 Z2846 127),(R Z5959 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3739,(R (R Z6751 u68 68) u82 82),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4891 u72 72) u120 120),(R (R Z7702 u94 94) u116 116),(R u15 Z765 15)⟩,⟨Z2189,(R (R Z5437 u87 87) u91 91),Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z6132,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z3883,Z6900,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z152,(R Z4296 u86 86),Z7080,Z152⟩,⟨Z1493,(R Z5020 u76 76),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5616 u91 91),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3397,Z6444,Z3397,Z3397⟩⟩,⟨⟨Z406,(R Z4583 u124 124),(R (R Z7240 u82 82) u94 94),Z406⟩,⟨Z1821,(R Z5135 u120 120),Z1821,Z1821⟩,⟨Z2664,Z5807,Z2664,Z2664⟩,⟨Z3620,(R Z6663 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4796 u72 72) u86 86) u120 120),Z7467,(R u79 Z657 79)⟩,⟨(R u104 Z2004 104),(R Z5353 u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2930 49),(R Z6012 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3769,(R (R Z6807 u68 68) u94 94),Z3769,Z3769⟩⟩,⟨⟨Z943,(R Z4912 u76 76),(R Z7732 u94 94),Z943⟩,⟨Z2236,(R (R Z5471 u87 87) u124 124),Z2236,Z2236⟩,⟨Z3177,Z6168,Z3177,Z3177⟩,⟨(R Z4036 u72 72),(R Z6930 u83 83),(R Z4036 u72 72),(R Z4036 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4086 u76 76),(R Z6991 u94 94),(R u1 Z18 1)⟩,⟨Z1095,(R (R (R Z4952 u76 76) u87 87) u90 90),(R Z7766 u116 116),Z1095⟩,⟨Z2273,(R (R Z5507 u87 87) u120 120),Z2273,Z2273⟩,⟨(R u63 Z3234 63),(R Z6227 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4360 u87 87) u120 120),Z7129,(R u65 Z233 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5049 u76 76) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z5678 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,Z6535,Z3462,Z3462⟩⟩,⟨⟨Z459,(R Z4712 u120 120),(R (R Z7269 u82 82) u116 116),Z459⟩,⟨Z1892,Z5178,Z1892,Z1892⟩,⟨Z2750,Z5853,Z2750,Z2750⟩,⟨Z3668,(R Z6703 u116 116),Z3668,Z3668⟩⟩,⟨⟨Z697,(R (R Z4822 u72 72) u90 90),Z7595,Z697⟩,⟨Z2102,(R Z5396 u86 86),Z2102,Z2102⟩,⟨(R Z2991 u42 42),Z6064,(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3831,(R (R Z6845 u68 68) u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4130 u87 87),Z7015,(R u1 Z36 1)⟩,⟨(R Z1286 u90 90),(R (R Z4973 u76 76) u90 90),(R Z7813 u110 110),(R Z1286 u90 90)⟩,⟨(R Z2343 u110 110),(R (R Z5549 u90 90) u124 124),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3267 63),(R Z6288 u83 83),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z270,(R Z4420 u90 90),Z7166,Z270⟩,⟨(R u106 Z1753 106),(R Z5087 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2541,Z5760,Z2541,Z2541⟩,⟨Z3517,Z6572,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4745 u72 72) u76 76),(R Z7305 u83 83),(R u15 Z519 15)⟩,⟨Z1929,(R (R (R Z5314 u86 86) u87 87) u91 91),Z1929,Z1929⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z5874 u68 68),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3719,(R Z6729 u68 68),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z737 15),(R Z4867 u72 72),(R Z7629 u110 110),(R u15 Z737 15)⟩,⟨(R u106 Z2171 106),(R (R Z5421 u87 87) u90 90),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3079,(R Z6103 u82 82),Z3079,Z3079⟩,⟨Z3864,(R Z6876 u68 68),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4254 u86 86) u87 87),(R Z7047 u82 82),(R u1 Z91 1)⟩,⟨(R Z1363 u28 28),(R Z4996 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2371 u42 42),(R (R Z5579 u90 90) u124 124),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3351,Z6344,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z318 15),(R Z4506 u124 124),(R (R Z7198 u82 82) u110 110),(R u15 Z318 15)⟩,⟨Z1799,(R Z5110 u90 90),Z1799,Z1799⟩,⟨(R u49 Z2595 49),(R Z5784 u124 124),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3575,Z6612,Z3575,Z3575⟩⟩,⟨⟨(R Z591 u28 28),(R (R Z4765 u72 72) u120 120),(R Z7436 u94 94),(R Z591 u28 28)⟩,⟨Z1957,(R (R (R Z5337 u86 86) u90 90) u120 120),Z1957,Z1957⟩,⟨Z2870,(R (R Z5968 u68 68) u83 83),Z2870,Z2870⟩,⟨Z3746,(R (R Z6758 u68 68) u82 82),Z3746,Z3746⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4897 u72 72),(R Z7710 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2197,(R Z5444 u87 87),Z2197,Z2197⟩,⟨(R u63 Z3138 63),Z6140,(R u63 Z3138 63),(R u63 Z3138 63)⟩,⟨(R (R Z3976 u72 72) u76 76),(R (R Z6906 u82 82) u94 94),(R (R Z3976 u72 72) u76 76),(R (R Z3976 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4304 u86 86) u120 120),Z7101,(R Z164 u20 20)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5026 u76 76) u120 120),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2475 u40 40),(R (R Z5623 u91 91) u124 124),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3417,(R Z6495 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z415 1),Z4628,(R (R (R Z7245 u82 82) u94 94) u116 116),(R u1 Z415 1)⟩,⟨Z1828,Z5152,Z1828,Z1828⟩,⟨Z2700,(R Z5811 u120 120),Z2700,Z2700⟩,⟨Z3637,Z6671,Z3637,Z3637⟩⟩,⟨⟨Z669,(R (R Z4801 u72 72) u87 87),Z7481,Z669⟩,⟨(R u104 Z2010 104),(R Z5374 u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2943 113),(R (R Z6020 u68 68) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3793,(R (R Z6814 u68 68) u110 110),Z3793,Z3793⟩⟩,⟨⟨Z1046,(R (R Z4918 u76 76) u120 120),(R Z7738 u116 116),Z1046⟩,⟨Z2241,(R (R Z5478 u87 87) u120 120),Z2241,Z2241⟩,⟨Z3194,(R Z6183 u82 82),Z3194,Z3194⟩,⟨(R (R Z4044 u72 72) u124 124),Z6941,(R (R Z4044 u72 72) u124 124),(R (R Z4044 u72 72) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4100 u76 76),Z6996,(R u65 Z22 65)⟩,⟨(R Z1153 u24 24),(R (R Z4957 u76 76) u87 87),(R Z7784 u116 116),(R Z1153 u24 24)⟩,⟨Z2300,(R (R Z5517 u90 90) u91 91),Z2300,Z2300⟩,⟨(R u63 Z3239 63),(R Z6236 u83 83),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z244,(R Z4368 u87 87),Z7135,Z244⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5053 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),Z5698,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,Z6548,Z3467,Z3467⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4724 u120 120) u124 124),(R Z7281 u82 82),(R Z481 u42 42)⟩,⟨Z1897,Z5182,Z1897,Z1897⟩,⟨Z2764,(R Z5858 u124 124),Z2764,Z2764⟩,⟨Z3680,Z6711,Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z720 u80 80) u94 94) u110 110),(R (R Z4829 u72 72) u91 91),(R Z7602 u116 116),(R (R (R Z720 u80 80) u94 94) u110 110)⟩,⟨(R Z2108 u42 42),(R (R Z5406 u86 86) u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3018,Z6079,Z3018,Z3018⟩,⟨Z3843,(R Z6850 u68 68),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4138 u91 91),Z7029,(R u1 Z40 1)⟩,⟨Z1296,(R (R (R Z4977 u76 76) u90 90) u124 124),(R (R Z7837 u110 110) u116 116),Z1296⟩,⟨Z2350,(R (R Z5556 u90 90) u120 120),Z2350,Z2350⟩,⟨Z3317,Z6312,Z3317,Z3317⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4456 u91 91),(R Z7171 u116 116),(R (R Z294 u72 72) u86 86)⟩,⟨Z1770,(R Z5092 u87 87),Z1770,Z1770⟩,⟨(R u49 Z2545 49),(R Z5765 u120 120),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3525,Z6584,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4749 u72 72) u76 76) u124 124),(R (R Z7343 u83 83) u94 94),(R u79 Z551 79)⟩,⟨Z1933,(R (R Z5319 u86 86) u87 87),Z1933,Z1933⟩,⟨(R (R Z2805 u86 86) u120 120),Z5914,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3725,(R Z6738 u68 68),Z3725,Z3725⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4874 u72 72) u124 124),(R Z7688 u94 94),(R u79 Z748 79)⟩,⟨(R u106 Z2178 106),(R (R Z5426 u87 87) u90 90),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3092,Z6111,Z3092,Z3092⟩,⟨Z3874,(R (R Z6881 u68 68) u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4258 u86 86) u90 90),(R Z7051 u82 82),(R u1 Z103 1)⟩,⟨Z1452,(R (R Z5000 u76 76) u124 124),Z1452,Z1452⟩,⟨Z2401,(R Z5583 u90 90),Z2401,Z2401⟩,⟨Z3359,(R Z6408 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4568,(R Z7217 u82 82),(R (R Z349 u72 72) u87 87)⟩,⟨Z1811,(R Z5114 u90 90),Z1811,Z1811⟩,⟨(R u49 Z2610 49),(R Z5788 u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,(R Z6620 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4785 u72 72) u86 86) u90 90),(R Z7442 u94 94),(R u15 Z622 15)⟩,⟨(R u104 Z1966 104),(R (R Z5342 u86 86) u91 91),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z5991 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3759,(R (R Z6762 u68 68) u82 82),Z3759,Z3759⟩⟩,⟨⟨Z881,(R (R (R Z4901 u72 72) u120 120) u124 124),(R (R Z7724 u94 94) u116 116),Z881⟩,⟨Z2212,(R (R Z5451 u87 87) u120 120),Z2212,Z2212⟩,⟨(R u127 Z3153 127),Z6152,(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R (R Z3994 u72 72) u90 90),(R Z6911 u82 82),(R (R Z3994 u72 72) u90 90),(R (R Z3994 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4312 u86 86),Z7105,(R u1 Z199 1)⟩,⟨Z1507,(R Z5031 u76 76),Z1507,Z1507⟩,⟨(R Z2479 u40 40),(R (R Z5640 u91 91) u120 120),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3433,(R Z6512 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z426 1),(R Z4644 u124 124),(R Z7249 u82 82),(R u1 Z426 1)⟩,⟨Z1838,Z5156,Z1838,Z1838⟩,⟨(R u49 Z2712 49),(R Z5815 u120 120),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3644,(R Z6679 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z679,(R (R Z4807 u72 72) u87 87),(R Z7486 u116 116),Z679⟩,⟨(R u104 Z2057 104),(R (R Z5379 u86 86) u120 120),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u113 Z2953 113),Z6031,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3800,(R (R Z6829 u68 68) u94 94),Z3800,Z3800⟩⟩,⟨⟨(R (R Z1071 u86 86) u87 87),(R (R (R Z4938 u76 76) u86 86) u90 90),(R Z7744 u110 110),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2249,(R (R Z5485 u87 87) u120 120),Z2249,Z2249⟩,⟨Z3198,(R Z6196 u82 82),Z3198,Z3198⟩,⟨(R (R Z4059 u76 76) u86 86),(R Z6960 u94 94),(R (R Z4059 u76 76) u86 86),(R (R Z4059 u76 76) u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4064 u76 76) u87 87),(R Z6982 u94 94),(R u1 Z5 1)⟩,⟨Z1082,(R (R Z4944 u76 76) u86 86),Z7758,Z1082⟩,⟨Z2260,(R (R Z5497 u87 87) u124 124),Z2260,Z2260⟩,⟨Z3208,(R Z6212 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z212 1),(R Z4322 u87 87),(R Z7122 u94 94),(R u1 Z212 1)⟩,⟨Z1518,(R Z5042 u76 76),Z1518,Z1518⟩,⟨(R u49 Z2514 49),Z5667,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,(R (R Z6523 u94 94) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z441 65),Z4696,(R Z7256 u82 82),(R u65 Z441 65)⟩,⟨(R u104 Z1849 104),(R Z5162 u120 120),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2732 113),Z5827,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3652,Z6688,Z3652,Z3652⟩⟩,⟨⟨Z690,(R (R (R Z4813 u72 72) u90 90) u91 91),(R (R Z7585 u94 94) u116 116),Z690⟩,⟨(R u104 (R Z2078 u72 72) 104),(R Z5386 u86 86),(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨Z2965,Z6043,Z2965,Z2965⟩,⟨Z3817,(R (R (R Z6835 u68 68) u94 94) u110 110),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4111 u76 76) u120 120),(R Z7006 u116 116),(R u65 Z28 65)⟩,⟨Z1239,(R (R (R Z4963 u76 76) u87 87) u120 120),(R Z7795 u116 116),Z1239⟩,⟨Z2313,(R (R Z5530 u90 90) u124 124),Z2313,Z2313⟩,⟨(R u127 Z3253 127),(R Z6260 u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z257,(R Z4402 u90 90),(R Z7148 u110 110),Z257⟩,⟨(R Z1733 u42 42),(R (R Z5074 u86 86) u90 90),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2533 113),(R Z5706 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,(R Z6559 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R Z4736 u72 72) u76 76) u87 87),(R (R (R Z7287 u82 82) u110 110) u116 116),(R u106 Z492 106)⟩,⟨Z1911,(R Z5187 u120 120),Z1911,Z1911⟩,⟨Z2773,(R Z5864 u124 124),Z2773,Z2773⟩,⟨Z3697,(R Z6718 u68 68),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z728 15),(R Z4845 u72 72),(R Z7619 u110 110),(R u15 Z728 15)⟩,⟨(R u106 Z2116 106),(R (R Z5412 u86 86) u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3036 63),(R Z6088 u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3855,(R Z6855 u68 68),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4160,(R (R Z7037 u82 82) u83 83),(R u1 Z45 1)⟩,⟨Z1307,(R (R Z4985 u76 76) u91 91),(R Z7847 u116 116),Z1307⟩,⟨Z2358,(R (R Z5563 u90 90) u120 120),Z2358,Z2358⟩,⟨Z3324,Z6327,Z3324,Z3324⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z4474,(R (R Z7186 u82 82) u83 83),(R (R Z299 u72 72) u86 86)⟩,⟨Z1787,(R (R Z5100 u87 87) u124 124),Z1787,Z1787⟩,⟨(R u49 Z2550 49),(R Z5777 u124 124),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3540,Z6595,Z3540,Z3540⟩⟩,⟨⟨Z576,(R Z4756 u72 72),(R Z7361 u83 83),Z576⟩,⟨Z1944,(R (R Z5326 u86 86) u87 87),Z1944,Z1944⟩,⟨(R u63 Z2820 63),Z5950,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3733,(R Z6747 u68 68),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4881 u72 72) u124 124),(R (R Z7694 u94 94) u116 116),(R u15 Z760 15)⟩,⟨(R u106 Z2186 106),(R (R Z5433 u87 87) u91 91),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3097 u28 28),(R Z6127 u94 94),(R Z3097 u28 28),(R Z3097 u28 28)⟩,⟨Z3879,Z6891,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z146,(R Z4268 u86 86),(R Z7071 u94 94),Z146⟩,⟨Z1471,(R Z5017 u76 76),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5611 u91 91),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3392,(R Z6436 u110 110),Z3392,Z3392⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4579 u120 120),(R Z7226 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1817,Z5128,Z1817,Z1817⟩,⟨Z2655,Z5803,Z2655,Z2655⟩,⟨Z3598,Z6656,Z3598,Z3598⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4793 u72 72) u86 86),(R Z7458 u116 116),(R u79 Z647 79)⟩,⟨Z1990,(R (R (R Z5349 u86 86) u91 91) u120 120),Z1990,Z1990⟩,⟨(R u49 Z2926 49),(R Z6007 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3764,(R Z6784 u68 68),Z3764,Z3764⟩⟩,⟨⟨Z889,(R (R Z4907 u76 76) u90 90),(R (R Z7729 u94 94) u110 110),Z889⟩,⟨Z2224,(R Z5467 u87 87),Z2224,Z2224⟩,⟨(R u127 Z3165 127),Z6163,(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R Z4028 u72 72),(R Z6916 u82 82),(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4074 u76 76),(R (R Z6988 u94 94) u110 110),(R u1 Z9 1)⟩,⟨Z1086,(R (R (R Z4949 u76 76) u86 86) u120 120),Z7762,Z1086⟩,⟨(R Z2264 u42 42),(R (R Z5504 u87 87) u124 124),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u128 128),(R (R Z6220 u82 82) u110 110),(R (R (R Z3227 u94 94) u110 110) u128 128),(R (R (R Z3227 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4348 u87 87),(R Z7126 u94 94),(R u65 Z226 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5046 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z5671,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,(R Z6528 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z450 65),(R Z4704 u124 124),(R Z7264 u82 82),(R u65 Z450 65)⟩,⟨Z1873,Z5168,Z1873,Z1873⟩,⟨(R u113 Z2743 113),(R Z5833 u124 124),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3663,(R Z6696 u110 110),Z3663,Z3663⟩⟩,⟨⟨Z694,(R (R Z4818 u72 72) u90 90),Z7592,Z694⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R Z5391 u86 86),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R Z2986 u42 42),(R Z6059 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3828,(R Z6839 u68 68),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4118 u76 76),(R Z7012 u110 110),(R u65 Z32 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4969 u76 76) u90 90),Z7810,(R (R Z1282 u90 90) u91 91)⟩,⟨Z2340,(R Z5546 u90 90),Z2340,Z2340⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z6276 u83 83),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨Z263,(R Z4417 u90 90),Z7158,Z263⟩,⟨(R Z1737 u42 42),(R Z5084 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2537 113),Z5757,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3501,Z6567,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4741 u72 72) u76 76),(R (R Z7291 u82 82) u116 116),(R u15 Z513 15)⟩,⟨Z1922,(R Z5191 u120 120),Z1922,Z1922⟩,⟨Z2787,(R Z5870 u120 120),Z2787,Z2787⟩,⟨Z3704,(R Z6726 u68 68),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z732 15),(R Z4862 u72 72),Z7625,(R u15 Z732 15)⟩,⟨(R u106 Z2165 106),(R (R Z5416 u86 86) u120 120),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3061 127),Z6096,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3861,(R (R Z6871 u68 68) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,(R Z4178 u120 120),(R Z7043 u82 82),Z88⟩,⟨(R Z1312 u28 28),(R Z4992 u76 76),(R Z7852 u116 116),(R Z1312 u28 28)⟩,⟨Z2368,(R (R Z5574 u90 90) u120 120),Z2368,Z2368⟩,⟨Z3328,(R Z6339 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z308 15),Z4500,(R Z7194 u82 82),(R u15 Z308 15)⟩,⟨Z1796,(R Z5105 u90 90),Z1796,Z1796⟩,⟨(R u113 Z2575 113),(R Z5781 u124 124),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3564,Z6607,Z3564,Z3564⟩⟩,⟨⟨Z587,(R Z4762 u72 72),(R Z7419 u110 110),Z587⟩,⟨(R u104 Z1953 104),(R (R Z5332 u86 86) u90 90),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u127 Z2849 127),(R Z5960 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3741,(R (R (R Z6753 u68 68) u82 82) u94 94),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4892 u72 72) u124 124),(R Z7703 u94 94),(R u15 Z767 15)⟩,⟨Z2191,(R (R Z5439 u87 87) u91 91),Z2191,Z2191⟩,⟨(R u63 Z3128 63),Z6135,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z3884,(R (R Z6901 u82 82) u83 83),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z154,(R Z4298 u86 86),Z7081,Z154⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5023 u76 76),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2454,(R Z5619 u91 91),Z2454,Z2454⟩,⟨Z3399,Z6445,Z3399,Z3399⟩⟩,⟨⟨(R u1 Z408 1),(R Z4584 u124 124),(R (R Z7242 u82 82) u94 94),(R u1 Z408 1)⟩,⟨Z1822,Z5148,Z1822,Z1822⟩,⟨Z2668,(R Z5808 u120 120),Z2668,Z2668⟩,⟨Z3632,(R Z6664 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4797 u72 72) u86 86) u124 124),(R Z7476 u116 116),(R u79 Z658 79)⟩,⟨(R u104 Z2006 104),(R Z5359 u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2932 49),(R (R Z6015 u68 68) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3771,(R Z6808 u68 68),Z3771,Z3771⟩⟩,⟨⟨Z1023,(R Z4915 u76 76),Z7733,Z1023⟩,⟨Z2237,(R Z5472 u87 87),Z2237,Z2237⟩,⟨Z3183,(R (R Z6172 u82 82) u83 83),Z3183,Z3183⟩,⟨(R (R Z4038 u72 72) u120 120),(R Z6935 u94 94),(R (R Z4038 u72 72) u120 120),(R (R Z4038 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4088 u76 76),Z6992,(R u65 Z19 65)⟩,⟨Z1096,(R (R (R Z4953 u76 76) u87 87) u91 91),(R Z7767 u116 116),Z1096⟩,⟨(R u106 Z2279 106),(R (R Z5508 u87 87) u124 124),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u63 Z3235 63),(R Z6228 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4362 u87 87) u124 124),Z7132,(R u65 Z237 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5050 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),Z5679,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,Z6539,Z3463,Z3463⟩⟩,⟨⟨Z462,(R Z4716 u124 124),(R Z7270 u82 82),Z462⟩,⟨Z1893,Z5179,Z1893,Z1893⟩,⟨Z2753,(R Z5854 u120 120),Z2753,Z2753⟩,⟨Z3670,(R Z6704 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z702,(R (R (R Z4823 u72 72) u90 90) u120 120),Z7596,Z702⟩,⟨(R Z2104 u42 42),(R Z5403 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z2997 106),Z6067,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3832,(R Z6846 u68 68),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4132 u87 87),(R Z7024 u116 116),(R u1 Z37 1)⟩,⟨Z1293,(R (R Z4974 u76 76) u90 90),(R Z7816 u116 116),Z1293⟩,⟨(R Z2344 u110 110),(R Z5550 u90 90),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3269 63),(R Z6292 u83 83),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z272,(R Z4422 u91 91),(R (R Z7167 u110 110) u116 116),Z272⟩,⟨(R u106 Z1755 106),(R (R Z5088 u87 87) u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2542 49),Z5762,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3519,Z6579,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4746 u72 72) u76 76),(R (R Z7321 u83 83) u94 94),(R u15 Z524 15)⟩,⟨Z1930,(R (R Z5315 u86 86) u87 87),Z1930,Z1930⟩,⟨(R (R Z2802 u86 86) u120 120),Z5882,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,⟨Z3721,(R (R Z6731 u68 68) u82 82),Z3721,Z3721⟩⟩,⟨⟨(R u15 Z739 15),(R Z4870 u72 72),(R Z7630 u116 116),(R u15 Z739 15)⟩,⟨(R u106 Z2172 106),(R (R Z5422 u87 87) u90 90),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3082,(R Z6104 u82 82),Z3082,Z3082⟩,⟨Z3866,(R Z6877 u68 68),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4255 u86 86) u87 87),(R Z7048 u82 82),(R u1 Z92 1)⟩,⟨(R Z1364 u28 28),(R Z4997 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2372,(R Z5580 u90 90),Z2372,Z2372⟩,⟨Z3352,Z6347,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z320 15),(R Z4508 u124 124),(R (R Z7199 u82 82) u116 116),(R u15 Z320 15)⟩,⟨Z1800,(R Z5111 u90 90),Z1800,Z1800⟩,⟨(R u49 Z2596 49),Z5785,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3577,(R Z6615 u110 110),Z3577,Z3577⟩⟩,⟨⟨Z618,(R (R Z4766 u72 72) u124 124),(R Z7439 u94 94),Z618⟩,⟨Z1960,(R (R (R Z5338 u86 86) u90 90) u124 124),Z1960,Z1960⟩,⟨(R Z2880 u40 40),(R Z5979 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3749,(R (R Z6759 u68 68) u82 82),Z3749,Z3749⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4898 u72 72) u120 120),(R Z7711 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2203,(R Z5445 u87 87),Z2203,Z2203⟩,⟨(R u63 Z3140 63),Z6147,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z3980 u72 72),(R Z6907 u82 82),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4306 u86 86) u124 124),Z7102,(R Z165 u20 20)⟩,⟨(R Z1499 u95 95),(R (R Z5027 u76 76) u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2476 u40 40),(R Z5626 u91 91),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3418,(R Z6496 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z421 1),Z4634,(R (R Z7246 u82 82) u94 94),(R u1 Z421 1)⟩,⟨Z1832,Z5153,Z1832,Z1832⟩,⟨(R u49 Z2705 49),(R Z5812 u124 124),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3639,Z6672,Z3639,Z3639⟩⟩,⟨⟨Z671,(R (R Z4803 u72 72) u87 87),(R (R Z7483 u110 110) u116 116),Z671⟩,⟨(R u104 Z2013 104),(R Z5376 u86 86),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2946 113),(R Z6023 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3794,(R (R Z6815 u68 68) u116 116),Z3794,Z3794⟩⟩,⟨⟨Z1048,(R (R Z4919 u76 76) u124 124),Z7739,Z1048⟩,⟨Z2242,(R (R Z5479 u87 87) u124 124),Z2242,Z2242⟩,⟨Z3195,(R Z6184 u82 82),Z3195,Z3195⟩,⟨(R Z4046 u72 72),(R Z6942 u110 110),(R Z4046 u72 72),(R Z4046 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4104 u76 76),(R Z6997 u110 110),(R u65 Z23 65)⟩,⟨(R Z1154 u24 24),(R (R Z4958 u76 76) u87 87),(R Z7788 u116 116),(R Z1154 u24 24)⟩,⟨Z2301,(R (R (R Z5518 u90 90) u91 91) u120 120),Z2301,Z2301⟩,⟨(R u63 Z3241 63),(R Z6244 u83 83),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z247,(R (R Z4370 u90 90) u91 91),Z7136,Z247⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5054 u76 76) u120 120) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),(R Z5699 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,Z6551,Z3488,Z3488⟩⟩,⟨⟨(R Z482 u42 42),(R Z4726 u120 120),(R (R Z7283 u82 82) u110 110),(R Z482 u42 42)⟩,⟨Z1899,Z5183,Z1899,Z1899⟩,⟨Z2766,Z5859,Z2766,Z2766⟩,⟨Z3683,Z6712,Z3683,Z3683⟩⟩,⟨⟨(R (R (R Z721 u80 80) u94 94) u110 110),(R (R Z4834 u72 72) u91 91),Z7604,(R (R (R Z721 u80 80) u94 94) u110 110)⟩,⟨(R u106 Z2110 106),(R Z5407 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3023 63),Z6080,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3847,(R Z6851 u68 68),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4142,(R (R Z7031 u110 110) u116 116),(R u1 Z41 1)⟩,⟨Z1297,(R (R Z4978 u76 76) u90 90),(R (R Z7843 u110 110) u116 116),Z1297⟩,⟨Z2351,(R (R Z5557 u90 90) u124 124),Z2351,Z2351⟩,⟨Z3318,Z6315,Z3318,Z3318⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4458 u91 91) u120 120),Z7172,(R Z295 u72 72)⟩,⟨Z1773,(R Z5093 u87 87),Z1773,Z1773⟩,⟨(R u49 Z2546 49),(R Z5766 u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3528,(R Z6587 u110 110),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4750 u72 72) u76 76),(R (R (R Z7349 u83 83) u94 94) u110 110),(R u79 Z556 79)⟩,⟨Z1934,(R (R Z5321 u86 86) u87 87),Z1934,Z1934⟩,⟨(R u63 Z2808 63),Z5922,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3726,(R Z6739 u68 68),Z3726,Z3726⟩⟩,⟨⟨(R u79 Z750 79),(R Z4875 u72 72),(R Z7689 u94 94),(R u79 Z750 79)⟩,⟨(R u106 Z2182 106),(R (R Z5427 u87 87) u90 90),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3093 u28 28),Z6112,(R Z3093 u28 28),(R Z3093 u28 28)⟩,⟨Z3875,(R (R Z6882 u68 68) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4259 u86 86) u90 90),(R Z7052 u82 82),(R u1 Z104 1)⟩,⟨Z1464,(R Z5001 u76 76),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z5584 u90 90) u120 120) u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3372,Z6411,Z3372,Z3372⟩⟩,⟨⟨Z354,Z4572,(R Z7219 u82 82),Z354⟩,⟨Z1812,(R Z5117 u91 91),Z1812,Z1812⟩,⟨(R u113 Z2632 113),Z5790,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,Z6623,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4786 u72 72) u86 86) u91 91),(R Z7443 u94 94),(R u15 Z630 15)⟩,⟨Z1969,(R (R Z5343 u86 86) u91 91),Z1969,Z1969⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z5992 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3760,(R (R Z6763 u68 68) u82 82),Z3760,Z3760⟩⟩,⟨⟨Z882,(R (R Z4902 u72 72) u120 120),(R Z7725 u94 94),Z882⟩,⟨Z2214,(R (R Z5452 u87 87) u124 124),Z2214,Z2214⟩,⟨(R u127 Z3154 127),(R Z6155 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R (R Z3996 u72 72) u90 90),(R Z6912 u82 82),(R (R Z3996 u72 72) u90 90),(R (R Z3996 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4314 u87 87) u90 90),Z7106,(R u1 Z200 1)⟩,⟨Z1508,(R Z5032 u76 76),Z1508,Z1508⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z5642 u91 91),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3434,(R Z6516 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z429,Z4676,(R Z7252 u82 82),Z429⟩,⟨(R Z1843 u40 40),Z5157,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2717 49),(R Z5816 u124 124),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3645,(R Z6680 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z684,(R (R Z4809 u72 72) u87 87),(R Z7578 u94 94),Z684⟩,⟨(R u104 Z2058 104),(R (R Z5380 u86 86) u124 124),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u113 Z2955 113),Z6032,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3810,(R (R Z6830 u68 68) u94 94),Z3810,Z3810⟩⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R (R (R Z4939 u76 76) u86 86) u91 91),(R Z7745 u116 116),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2250,(R (R Z5486 u87 87) u124 124),Z2250,Z2250⟩,⟨Z3199,(R Z6199 u82 82),Z3199,Z3199⟩,⟨(R (R Z4060 u76 76) u86 86),Z6961,(R (R Z4060 u76 76) u86 86),(R (R Z4060 u76 76) u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4066 u76 76) u90 90),(R Z6984 u94 94),(R u1 Z6 1)⟩,⟨Z1083,(R (R Z4946 u76 76) u86 86),(R Z7759 u110 110),Z1083⟩,⟨Z2261,(R (R Z5500 u87 87) u120 120),Z2261,Z2261⟩,⟨(R (R Z3224 u110 110) u128 128),(R Z6215 u82 82),(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4324 u87 87),(R Z7123 u94 94),(R u1 Z213 1)⟩,⟨Z1519,(R Z5043 u76 76),Z1519,Z1519⟩,⟨(R u49 Z2515 49),Z5668,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,(R (R Z6524 u94 94) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z446 65),(R Z4698 u120 120),(R Z7260 u82 82),(R u65 Z446 65)⟩,⟨(R u104 Z1855 104),(R Z5163 u124 124),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2733 113),Z5828,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3654,(R (R Z6691 u110 110) u116 116),Z3654,Z3654⟩⟩,⟨⟨Z691,(R (R Z4814 u72 72) u90 90),(R Z7586 u94 94),Z691⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R Z5387 u86 86) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,⟨Z2966,Z6044,Z2966,Z2966⟩,⟨Z3823,(R (R (R Z6836 u68 68) u94 94) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4112 u76 76) u120 120),Z7007,(R u65 Z29 65)⟩,⟨Z1254,(R (R (R Z4964 u76 76) u87 87) u124 124),(R Z7805 u116 116),Z1254⟩,⟨Z2318,(R Z5531 u90 90),Z2318,Z2318⟩,⟨(R u127 Z3254 127),(R Z6264 u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z258,(R Z4408 u90 90),(R Z7149 u116 116),Z258⟩,⟨(R Z1734 u42 42),(R (R Z5075 u86 86) u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2534 113),Z5753,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R Z6560 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4737 u72 72) u76 76) u90 90),(R (R Z7288 u82 82) u110 110),(R u106 Z503 106)⟩,⟨Z1918,(R Z5188 u124 124),Z1918,Z1918⟩,⟨Z2774,(R Z5867 u120 120),Z2774,Z2774⟩,⟨Z3699,(R (R Z6720 u68 68) u94 94),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4846 u72 72) u120 120),Z7622,(R u15 Z729 15)⟩,⟨Z2128,(R (R Z5413 u86 86) u124 124),Z2128,Z2128⟩,⟨(R u63 Z3037 63),(R Z6091 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3858,(R Z6858 u68 68),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4169,(R Z7038 u82 82),(R u65 Z66 65)⟩,⟨Z1308,(R (R Z4987 u76 76) u91 91),(R (R Z7849 u110 110) u116 116),Z1308⟩,⟨Z2362,(R (R Z5564 u90 90) u124 124),Z2362,Z2362⟩,⟨Z3325,Z6328,Z3325,Z3325⟩⟩,⟨⟨Z300,Z4476,(R Z7189 u82 82),Z300⟩,⟨Z1788,(R Z5101 u87 87),Z1788,Z1788⟩,⟨(R u49 Z2551 49),Z5778,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3543,Z6596,Z3543,Z3543⟩⟩,⟨⟨Z580,(R Z4758 u72 72),(R Z7412 u94 94),Z580⟩,⟨(R Z1948 u40 40),(R (R (R Z5327 u86 86) u90 90) u91 91),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2824 63),(R Z5955 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3735,(R (R (R Z6748 u68 68) u82 82) u83 83),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z762 15),(R Z4882 u72 72),(R Z7695 u94 94),(R u15 Z762 15)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z5434 u87 87) u91 91),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3124,(R Z6128 u94 94),Z3124,Z3124⟩,⟨Z3880,Z6895,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z148,(R Z4284 u86 86),Z7072,Z148⟩,⟨Z1490,(R (R Z5018 u76 76) u120 120),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5613 u91 91),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3394,(R Z6439 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4580 u120 120),(R (R Z7238 u82 82) u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1818,Z5129,Z1818,Z1818⟩,⟨Z2658,(R Z5805 u124 124),Z2658,Z2658⟩,⟨Z3602,(R Z6659 u110 110),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4794 u72 72) u86 86),(R Z7465 u116 116),(R u79 Z648 79)⟩,⟨(R Z2001 u40 40),(R (R (R Z5350 u86 86) u91 91) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2927 49),(R Z6008 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3765,(R (R Z6790 u68 68) u116 116),Z3765,Z3765⟩⟩,⟨⟨(R Z940 u20 20),(R Z4909 u76 76),(R (R Z7730 u94 94) u116 116),(R Z940 u20 20)⟩,⟨Z2229,(R Z5469 u87 87),Z2229,Z2229⟩,⟨(R u127 Z3166 127),Z6164,(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z4030 u72 72),(R Z6917 u83 83),(R Z4030 u72 72),(R Z4030 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4076 u76 76),(R (R Z6989 u94 94) u116 116),(R u1 Z12 1)⟩,⟨Z1093,(R (R (R Z4950 u76 76) u86 86) u124 124),(R (R Z7763 u110 110) u116 116),Z1093⟩,⟨(R u106 Z2269 106),(R Z5505 u87 87),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u128 128),(R (R Z6223 u82 82) u116 116),(R (R (R Z3229 u94 94) u110 110) u128 128),(R (R (R Z3229 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4350 u87 87),(R Z7127 u94 94),(R u65 Z227 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5047 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2520 49),Z5676,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3458,(R Z6531 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z452 65),Z4706,(R Z7267 u82 82),(R u65 Z452 65)⟩,⟨Z1880,(R Z5169 u120 120),Z1880,Z1880⟩,⟨(R u113 Z2744 113),Z5834,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,(R Z6699 u110 110),Z3665,Z3665⟩⟩,⟨⟨Z695,(R (R Z4820 u72 72) u90 90),(R Z7593 u110 110),Z695⟩,⟨Z2083,(R Z5393 u86 86),Z2083,Z2083⟩,⟨(R Z2989 u42 42),(R Z6060 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3829,(R Z6843 u68 68),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4126 u86 86),(R Z7013 u116 116),(R u65 Z34 65)⟩,⟨(R (R Z1283 u90 90) u91 91),(R (R Z4970 u76 76) u90 90),Z7811,(R (R Z1283 u90 90) u91 91)⟩,⟨Z2341,(R Z5547 u90 90),Z2341,Z2341⟩,⟨(R u63 Z3265 63),(R (R Z6280 u83 83) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z267,(R Z4418 u90 90),Z7162,Z267⟩,⟨(R u106 Z1749 106),(R (R Z5085 u86 86) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2538 113),(R Z5758 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,Z6568,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4742 u72 72) u76 76),(R Z7292 u82 82),(R u15 Z517 15)⟩,⟨Z1923,(R Z5192 u124 124),Z1923,Z1923⟩,⟨Z2796,(R Z5871 u124 124),Z2796,Z2796⟩,⟨Z3706,(R (R Z6727 u68 68) u110 110),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4865 u72 72) u120 120),Z7626,(R u15 Z734 15)⟩,⟨(R u106 Z2166 106),(R (R Z5417 u86 86) u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3068 u91 91) u124 124),Z6099,(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,⟨Z3862,(R (R Z6874 u68 68) u110 110),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4182 u124 124),(R Z7044 u82 82),(R u1 Z89 1)⟩,⟨(R Z1314 u28 28),(R Z4993 u76 76),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R Z2369 u42 42),(R Z5576 u90 90),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3335,(R Z6340 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z309 15),(R Z4502 u120 120),(R Z7196 u82 82),(R u15 Z309 15)⟩,⟨Z1797,(R Z5106 u90 90),Z1797,Z1797⟩,⟨(R (R Z2593 u82 82) u116 116),Z5782,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3572,Z6608,Z3572,Z3572⟩⟩,⟨⟨(R Z588 u28 28),(R Z4763 u72 72),Z7422,(R Z588 u28 28)⟩,⟨(R u104 Z1954 104),(R (R Z5334 u86 86) u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z5963 u68 68) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3742,(R (R Z6754 u68 68) u82 82),Z3742,Z3742⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4893 u72 72),(R (R Z7708 u94 94) u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2192,(R (R (R Z5440 u87 87) u91 91) u120 120),Z2192,Z2192⟩,⟨(R u63 Z3136 63),Z6136,(R u63 Z3136 63),(R u63 Z3136 63)⟩,⟨Z3885,(R Z6902 u82 82),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z159,(R Z4300 u86 86),(R Z7096 u94 94),Z159⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5024 u76 76),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2466,(R Z5621 u91 91),Z2466,Z2466⟩,⟨Z3410,Z6447,Z3410,Z3410⟩⟩,⟨⟨(R u1 Z411 1),Z4600,(R (R Z7243 u82 82) u94 94),(R u1 Z411 1)⟩,⟨Z1826,Z5149,Z1826,Z1826⟩,⟨(R Z2670 u20 20),(R Z5809 u124 124),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3633,Z6667,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4798 u72 72) u86 86),Z7478,(R u79 Z659 79)⟩,⟨(R u104 Z2007 104),(R (R Z5361 u86 86) u124 124),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2935,(R (R Z6016 u68 68) u110 110),Z2935,Z2935⟩,⟨Z3773,(R Z6809 u68 68),Z3773,Z3773⟩⟩,⟨⟨Z1025,(R Z4916 u76 76),Z7736,Z1025⟩,⟨Z2238,(R Z5475 u87 87),Z2238,Z2238⟩,⟨Z3189,(R Z6175 u82 82),Z3189,Z3189⟩,⟨(R (R Z4040 u72 72) u120 120),Z6936,(R (R Z4040 u72 72) u120 120),(R (R Z4040 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4092 u76 76),Z6993,(R u65 Z20 65)⟩,⟨(R Z1099 u24 24),(R (R Z4954 u76 76) u87 87),Z7768,(R Z1099 u24 24)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5512 u90 90) u91 91),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u63 Z3237 63),(R Z6231 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4364 u87 87) u124 124),(R Z7133 u110 110),(R u65 Z238 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5051 u76 76) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),Z5683,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3464,Z6540,Z3464,Z3464⟩⟩,⟨⟨Z471,Z4720,(R Z7278 u82 82),Z471⟩,⟨Z1894,(R Z5180 u120 120),Z1894,Z1894⟩,⟨Z2755,(R Z5855 u124 124),Z2755,Z2755⟩,⟨Z3672,(R Z6707 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R (R (R Z4824 u72 72) u90 90) u124 124),Z7600,(R (R Z718 u80 80) u94 94)⟩,⟨(R Z2105 u42 42),(R Z5404 u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3008 106),Z6071,(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3837,(R Z6847 u68 68),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4134 u90 90),(R Z7027 u110 110),(R u1 Z38 1)⟩,⟨Z1294,(R (R Z4975 u76 76) u90 90),Z7817,Z1294⟩,⟨(R Z2345 u110 110),(R Z5554 u90 90),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3270 63),(R Z6308 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z282,(R Z4432 u91 91),(R Z7168 u110 110),Z282⟩,⟨Z1761,(R (R Z5089 u87 87) u91 91),Z1761,Z1761⟩,⟨(R u49 Z2543 49),Z5763,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,Z6580,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4747 u72 72) u76 76),(R Z7322 u83 83),(R u15 Z525 15)⟩,⟨Z1931,(R (R Z5317 u86 86) u87 87),Z1931,Z1931⟩,⟨(R (R Z2803 u86 86) u120 120),(R Z5886 u82 82),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,⟨Z3722,(R Z6735 u68 68),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z741 15),(R Z4872 u72 72),(R Z7631 u116 116),(R u15 Z741 15)⟩,⟨(R u106 Z2176 106),(R (R Z5423 u87 87) u90 90),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3085,(R Z6107 u83 83),Z3085,Z3085⟩,⟨Z3868,(R (R (R Z6878 u68 68) u110 110) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4256 u86 86) u87 87),(R (R Z7049 u82 82) u110 110),(R u1 Z100 1)⟩,⟨(R Z1366 u28 28),(R Z4998 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2373 u42 42),(R (R Z5581 u90 90) u120 120),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3353,Z6348,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z341 79),Z4510,(R Z7200 u82 82),(R u79 Z341 79)⟩,⟨Z1808,(R (R Z5112 u90 90) u120 120),Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R (R Z5786 u120 120) u124 124),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,(R Z6616 u110 110),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z619 15),(R Z4767 u72 72),(R (R Z7440 u94 94) u110 110),(R u15 Z619 15)⟩,⟨(R u104 Z1962 104),(R (R Z5339 u86 86) u90 90),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z5987 u68 68) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3756,(R (R (R Z6760 u68 68) u82 82) u110 110),Z3756,Z3756⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4899 u72 72) u124 124),(R (R Z7720 u94 94) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2204,(R Z5446 u87 87),Z2204,Z2204⟩,⟨(R u127 Z3151 127),Z6148,(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R (R Z3986 u72 72) u86 86),(R Z6908 u82 82),(R (R Z3986 u72 72) u86 86),(R (R Z3986 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4308 u86 86) u124 124),(R Z7103 u110 110),(R Z167 u20 20)⟩,⟨Z1505,(R Z5028 u76 76),Z1505,Z1505⟩,⟨Z2477,(R Z5628 u91 91),Z2477,Z2477⟩,⟨Z3420,(R Z6504 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z423 1),Z4636,(R (R Z7247 u82 82) u94 94),(R u1 Z423 1)⟩,⟨Z1833,(R Z5154 u120 120),Z1833,Z1833⟩,⟨(R u49 Z2706 49),Z5813,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,(R Z6675 u110 110),Z3641,Z3641⟩⟩,⟨⟨Z676,(R (R Z4804 u72 72) u87 87),(R Z7484 u110 110),Z676⟩,⟨Z2016,(R Z5377 u86 86),Z2016,Z2016⟩,⟨(R u113 Z2947 113),(R Z6027 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3797,(R Z6816 u68 68),Z3797,Z3797⟩⟩,⟨⟨Z1049,(R Z4920 u76 76),Z7740,Z1049⟩,⟨Z2247,(R Z5480 u87 87),Z2247,Z2247⟩,⟨Z3196,(R (R Z6192 u82 82) u94 94),Z3196,Z3196⟩,⟨(R (R Z4057 u76 76) u86 86),(R Z6943 u116 116),(R (R Z4057 u76 76) u86 86),(R (R Z4057 u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4108 u76 76),(R Z6998 u116 116),(R u65 Z24 65)⟩,⟨Z1235,(R (R Z4960 u76 76) u87 87),(R (R Z7791 u110 110) u116 116),Z1235⟩,⟨Z2302,(R (R (R Z5519 u90 90) u91 91) u124 124),Z2302,Z2302⟩,⟨(R u63 Z3242 63),(R (R Z6252 u83 83) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z249,(R Z4374 u90 90),(R Z7142 u116 116),Z249⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5055 u76 76) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),(R Z5702 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,Z6552,Z3489,Z3489⟩⟩,⟨⟨(R Z483 u42 42),(R Z4730 u124 124),(R (R Z7284 u82 82) u116 116),(R Z483 u42 42)⟩,⟨Z1900,(R Z5184 u120 120),Z1900,Z1900⟩,⟨Z2767,(R Z5861 u120 120),Z2767,Z2767⟩,⟨Z3684,(R Z6713 u68 68),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z723 u80 80) u94 94) u110 110),(R (R (R Z4835 u72 72) u91 91) u120 120),Z7607,(R (R (R Z723 u80 80) u94 94) u110 110)⟩,⟨(R u106 Z2112 106),(R Z5408 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3024 63),Z6083,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3848,(R (R Z6852 u68 68) u110 110),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4149,(R Z7032 u110 110),(R u1 Z42 1)⟩,⟨Z1298,(R (R Z4981 u76 76) u91 91),(R Z7844 u110 110),Z1298⟩,⟨Z2352,(R Z5558 u90 90),Z2352,Z2352⟩,⟨Z3319,Z6316,Z3319,Z3319⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4460 u91 91) u120 120),(R (R Z7173 u82 82) u83 83),(R (R Z296 u72 72) u86 86)⟩,⟨Z1783,(R Z5094 u87 87),Z1783,Z1783⟩,⟨(R u49 Z2547 49),Z5774,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3536,(R Z6588 u110 110),Z3536,Z3536⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R Z4752 u72 72) u86 86),(R (R (R Z7350 u83 83) u94 94) u116 116),(R (R Z562 u76 76) u91 91)⟩,⟨Z1941,(R (R Z5323 u86 86) u87 87),Z1941,Z1941⟩,⟨(R u63 Z2811 63),Z5930,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3729,(R Z6740 u68 68),Z3729,Z3729⟩⟩,⟨⟨(R u79 Z751 79),(R Z4877 u72 72),(R Z7691 u94 94),(R u79 Z751 79)⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R (R Z5428 u87 87) u90 90) u120 120),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3094 u28 28),Z6119,(R Z3094 u28 28),(R Z3094 u28 28)⟩,⟨Z3876,(R Z6884 u82 82),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4260 u86 86) u90 90),(R Z7055 u83 83),(R u65 Z127 65)⟩,⟨Z1467,(R Z5012 u76 76),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5585 u90 90) u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3375,Z6412,Z3375,Z3375⟩⟩,⟨⟨Z364,Z4574,(R Z7222 u82 82),Z364⟩,⟨Z1813,(R Z5118 u91 91),Z1813,Z1813⟩,⟨(R u113 Z2634 113),Z5791,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3593,Z6627,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4789 u72 72) u86 86),Z7444,(R u15 Z634 15)⟩,⟨(R Z1975 u110 110),(R (R Z5344 u86 86) u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2912,(R Z5995 u68 68),Z2912,Z2912⟩,⟨Z3761,(R (R (R Z6768 u68 68) u83 83) u94 94),Z3761,Z3761⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z4903 u72 72) u124 124),(R Z7726 u94 94),(R Z886 u20 20)⟩,⟨Z2217,(R Z5453 u87 87),Z2217,Z2217⟩,⟨(R u127 Z3162 127),(R Z6156 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R (R Z3998 u72 72) u91 91),(R (R Z6913 u82 82) u110 110),(R (R Z3998 u72 72) u91 91),(R (R Z3998 u72 72) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4316 u87 87) u90 90),(R Z7118 u94 94),(R u1 Z201 1)⟩,⟨Z1509,(R (R Z5033 u76 76) u120 120),Z1509,Z1509⟩,⟨(R u49 Z2509 49),(R Z5643 u91 91),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3436,(R (R Z6519 u94 94) u110 110),Z3436,Z3436⟩⟩,⟨⟨(R u65 Z434 65),Z4680,(R (R Z7253 u82 82) u110 110),(R u65 Z434 65)⟩,⟨(R Z1844 u40 40),Z5159,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2719 49),Z5824,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3647,Z6683,Z3647,Z3647⟩⟩,⟨⟨Z686,(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z7580 u94 94),Z686⟩,⟨(R u104 Z2061 104),(R Z5381 u86 86),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2956 113),(R Z6035 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3813,(R (R Z6831 u68 68) u94 94),Z3813,Z3813⟩⟩,⟨⟨(R Z1074 u86 86),(R (R Z4940 u76 76) u86 86),Z7746,(R Z1074 u86 86)⟩,⟨Z2251,(R Z5487 u87 87),Z2251,Z2251⟩,⟨Z3200,(R Z6203 u82 82),Z3200,Z3200⟩,⟨(R (R Z4061 u76 76) u87 87),(R Z6968 u116 116),(R (R Z4061 u76 76) u87 87),(R (R Z4061 u76 76) u87 87)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32285 ok32285)
