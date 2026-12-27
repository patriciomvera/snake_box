import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s24682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123157516910646) (lf 57349) (lf 57349)) (node (lf 15637880969) (lf 1062952873400983612) (lf 15637880969) (lf 15637880969)) (node (lf 1843419) (lf 891802890871013412) (lf 1843419) (lf 1843419)) (lf 8658034801)) (node (node (lf 10403029131) (lf 8855446081551400173658) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855654) (lf 129750157590623) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7047274567) (lf 1062947375842623538) (lf 7047274567) (lf 7047274567)) (lf 3326251)) (node (node (lf 10182728842672787832836) (lf 105012756643852) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 532543) (lf 846753699786293260) (lf 532543) (lf 532543)) (node (lf 16175194343) (lf 8560226109981379395658) (lf 16175194343) (lf 16175194343)) (lf 3391835)) (node (node (lf 1319055) (lf 1004403883113906214) (lf 1319055) (lf 1319055)) (node (lf 100949364644900102929432590) (lf 91267250044948) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 66528440393785) (lf 105562780467216))) (node (node (node (lf 2483101701) (lf 138551351017536) (lf 2483101701) (lf 2483101701)) (node (lf 128654538793098) (lf 129755190755396) (lf 128654538793098) (lf 128654538793098)) (node (lf 1843423) (lf 1062939679261343780) (lf 1843423) (lf 1843423)) (lf 9482761497348356702400)) (node (node (lf 702640716170477700) (lf 860285394489851912) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524279136281) (lf 6125057697579801018376) (lf 66524279136281) (lf 66524279136281)) (node (lf 13282196226605860044900) (lf 909828284765208632) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391803)) (node (node (lf 14429642899) (lf 108864469516308) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231119008) (lf 765688910251900940) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7584194641) (lf 3211625)) (node (node (lf 4362346525) (lf 860288695306485802) (lf 4362346525) (lf 4362346525)) (node (lf 5436465169) (lf 101159633616916) (lf 5436465169) (lf 5436465169)) (lf 8255135803) (lf 95667712540696))) (node (node (node (lf 2617434119) (lf 131956025983066) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664227982) (lf 1062972120894373958) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206689) (lf 8560199068592405823526) (lf 15101206689) (lf 15101206689)) (lf 3457297)) (node (node (lf 13892706443) (lf 1062972116733624328) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 801715505965973512) (lf 1531963) (lf 1531963)) (node (lf 8255266859) (lf 103359596494908) (lf 8255266859) (lf 8255266859)) (lf 3342661)) (node (node (lf 828750302635278472) (lf 860278799299035172) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 126458200121478) (lf 846753703544717324) (lf 126458200121478) (lf 126458200121478)) (lf 1153054011597586640) (lf 3277173)) (node (node (lf 8265006124671490523280) (lf 122607492431922) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1080987069898670224) (lf 127550328700948) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 68727329366077) (lf 8265006119719660945432))) (node (node (node (lf 1188963496839159814) (lf 8855446067257749012544) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 16308986035) (lf 1044957723055947856) (lf 16308986035) (lf 16308986035)) (node (lf 7852597349) (lf 909820591002435626) (lf 7852597349) (lf 7852597349)) (lf 3522847)) (node (node (lf 88520417976457) (lf 76972189843468) (lf 88520417976457) (lf 88520417976457)) (node (lf 1548349) (lf 1044909887320522760) (lf 1548349) (lf 1548349)) (node (lf 139104396091627) (lf 936859778536783940) (lf 139104396091627) (lf 139104396091627)) (lf 3457359)) (node (node (lf 33537051025429) (lf 105014366978084) (lf 33537051025429) (lf 33537051025429)) (node (lf 5436432453) (lf 8707908114877520871436) (lf 5436432453) (lf 5436432453)) (lf 1675407239156768868) (lf 3359103)) (node (node (lf 11745419399) (lf 1044940129259290680) (lf 11745419399) (lf 11745419399)) (node (lf 1761433) (lf 747687705881919524) (lf 1761433) (lf 1761433)) (lf 2105535) (lf 100067235512366)))) (node (node (node (node (lf 155659) (lf 105565599039546) (lf 155659) (lf 155659)) (node (lf 1044936279761125512) (lf 122608834625604) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1794205) (lf 1044925280483311652) (lf 1794205) (lf 1794205)) (lf 8657969217)) (node (node (lf 13624270987) (lf 12818571332) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669491) (lf 6936606350433440595976) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577798375) (lf 936846584531517490) (lf 16577798375) (lf 16577798375)) (lf 3244337)) (node (node (lf 1243008891927830532) (lf 122606552645652) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1581247) (lf 76971317035020) (lf 1581247) (lf 1581247)) (node (lf 16040943791) (lf 1044946172009840714) (lf 16040943791) (lf 16040943791)) (lf 3408225)) (node (node (lf 1269903) (lf 122606687125542) (lf 1269903) (lf 1269903)) (node (lf 131405666967751) (lf 93463052107796) (lf 131405666967751) (lf 131405666967751)) (lf 13872528070710259515448) (lf 131951059927056))) (node (node (node (lf 4630618117) (lf 1835104) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 7785406532) (lf 3154468903) (lf 3154468903)) (node (lf 1843297) (lf 8707628905994274553894) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 85771571798148) (lf 74773166587912) (lf 85771571798148) (lf 85771571798148)) (node (lf 16711622839) (lf 738665111182671880) (lf 16711622839) (lf 16711622839)) (node (lf 16712016103) (lf 1062950674377506872) (lf 16712016103) (lf 16712016103)) (lf 3178813)) (node (node (lf 7896026202252887867526) (lf 114362027737108) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 47834057990151) (lf 801717707270930444) (lf 47834057990151) (lf 47834057990151)) (lf 132507192107241) (lf 3178861)) (node (node (lf 6509830169) (lf 122606955561002) (lf 6509830169) (lf 6509830169)) (node (lf 7584096337) (lf 1044936275599491092) (lf 7584096337) (lf 7584096337)) (lf 16980598971) (lf 1245208))) (node (node (node (lf 11208302727) (lf 138553498501216) (lf 11208302727) (lf 11208302727)) (node (lf 7583834129) (lf 936859785985917002) (lf 7583834129) (lf 7583834129)) (node (lf 876647) (lf 801734196724121642) (lf 876647) (lf 876647)) (lf 3277077)) (node (node (lf 7600842263877932630150) (lf 105012755857420) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665754) (lf 828737102790721544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906726091) (lf 8707755018878469062716) (lf 15906726091) (lf 15906726091)) (lf 3293511)) (node (node (lf 6107144219) (lf 860288694903832612) (lf 6107144219) (lf 6107144219)) (node (lf 6107521035) (lf 1044912086343778316) (lf 6107521035) (lf 6107521035)) (lf 7852679251) (lf 3375481)) (node (node (lf 160535408844804) (lf 1062954527366152242) (lf 160535408844804) (lf 160535408844804)) (node (lf 1522266157846519826) (lf 936859778536783892) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 139105067180221) (lf 95667980976156))) (node (node (node (lf 10268778629) (lf 123159664394326) (lf 10268778629) (lf 10268778629)) (node (lf 12685090995) (lf 127550328922194) (lf 12685090995) (lf 12685090995)) (node (lf 7315693637) (lf 828760192534904882) (lf 7315693637) (lf 7315693637)) (lf 3260709)) (node (node (lf 720655664502898824) (lf 909804096918732812) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723839311901) (lf 8560199052099731406856) (lf 68723839311901) (lf 68723839311901)) (node (lf 131957302051044) (lf 111058459639876) (lf 131957302051044) (lf 131957302051044)) (lf 3244369)) (node (node (lf 103914386186381) (lf 1044940127917113380) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730061) (lf 801730896981164052) (lf 5033730061) (lf 5033730061)) (lf 7986667575) (lf 3506559)) (node (node (lf 15503515783) (lf 122607895478328) (lf 15503515783) (lf 15503515783)) (node (lf 1843353) (lf 801730898189238308) (lf 1843353) (lf 1843353)) (lf 2056383) (lf 113261375242286)))) (node (node (node (node (lf 1204357) (lf 136351925076026) (lf 1204357) (lf 1204357)) (node (lf 1342130966965370923) (lf 114355585286212) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 16980385949) (lf 8560181053094384680996) (lf 16980385949) (lf 16980385949)) (lf 17249050849)) (node (node (lf 7453250302387237781643) (lf 105012487421960) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010591510958326464662) (lf 8559919828922833928200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16040911015) (lf 1044932977064820786) (lf 16040911015) (lf 16040911015)) (lf 3277107)) (node (node (lf 3691192343) (lf 122606955347988) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 738667309266403340) (lf 1581121) (lf 1581121)) (node (lf 8855513644349823500462) (lf 1062963869054238800) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3514795)) (node (node (lf 1564823) (lf 105014501195814) (lf 1564823) (lf 1564823)) (node (lf 8781650092566125297862) (lf 93466273333268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17249018089) (lf 113259361976336))) (node (node (node (lf 9463472261) (lf 117661569302606) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 1004413780866187334) (lf 61026049777679) (lf 61026049777679)) (node (lf 12987084341976450596896) (lf 7674674288259443916838) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326211)) (node (node (lf 5301723147) (lf 1004413776705437704) (lf 5301723147) (lf 5301723147)) (node (lf 1581241) (lf 765686708007419912) (lf 1581241) (lf 1581241)) (node (lf 16712081641) (lf 8707773031077955321912) (lf 16712081641) (lf 16712081641)) (lf 3440961)) (node (node (lf 31337759285257) (lf 127556167467028) (lf 31337759285257) (lf 31337759285257)) (node (lf 1468229559387742214) (lf 828739302753501196) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 132507057856721) (lf 3285391)) (node (node (lf 10805813401) (lf 936842187357421610) (lf 10805813401) (lf 10805813401)) (node (lf 12396716473473078771728) (lf 891816085010481172) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16846250171) (lf 123155503644696))) (node (node (node (lf 11208417415) (lf 9150404811357684154414) (lf 11208417415) (lf 11208417415)) (node (lf 167133284139024) (lf 1044946177043005514) (lf 167133284139024) (lf 167133284139024)) (node (lf 1925349) (lf 8707691958588081111082) (lf 1925349) (lf 1925349)) (lf 3424537)) (node (node (lf 44531361882121) (lf 738667311078342668) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916399583387) (lf 846751501300236296) (lf 103916399583387) (lf 103916399583387)) (node (lf 16846250187) (lf 8560226102284798001212) (lf 16846250187) (lf 16846250187)) (lf 3244363)) (node (node (lf 10537361547) (lf 122606552907812) (lf 10537361547) (lf 10537361547)) (node (lf 129207314800843) (lf 891789699818504204) (lf 129207314800843) (lf 129207314800843)) (lf 16577880243) (lf 3539321)) (node (node (lf 1876133) (lf 101161445654584) (lf 1876133) (lf 1876133)) (node (lf 12618104422856248672278) (lf 114356994572308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980484285) (lf 1277980))) (node (node (node (lf 1006739467) (lf 138553498501216) (lf 1006739467) (lf 1006739467)) (node (lf 12617973938) (lf 14966227026) (lf 12617973938) (lf 12617973938)) (node (lf 6778560549) (lf 8560136024794692288562) (lf 6778560549) (lf 6778560549)) (lf 3211559)) (node (node (lf 936836693155217544) (lf 105012756365324) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 139101174472891) (lf 1062924286098554888) (lf 139101174472891) (lf 139101174472891)) (node (lf 1957999) (lf 114356994572356) (lf 1957999) (lf 1957999)) (lf 3227987)) (node (node (lf 12684894365) (lf 1062972118612672548) (lf 12684894365) (lf 12684894365)) (node (lf 7315529741) (lf 909817289648668692) (lf 7315529741) (lf 7315529741)) (lf 16712130743) (lf 7084234350616960499728)) (node (node (lf 11208532105) (lf 1004411581171810364) (lf 11208532105) (lf 11208532105)) (node (lf 1794139) (lf 828752495953510436) (lf 1794139) (lf 1794139)) (lf 1958111) (lf 136351119769646)))) (node (node (node (node (lf 80273610948740) (lf 119859653066816) (lf 80273610948740) (lf 80273610948740)) (node (lf 129205167055019) (lf 127550328700991) (lf 129205167055019) (lf 129205167055019)) (node (lf 794719) (lf 8707773020082839044132) (lf 794719) (lf 794719)) (lf 17249018049)) (node (node (lf 9887580933094851559428) (lf 1004392885984198664) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 828737101985120264) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076870068535266164902) (lf 1062947376379822130) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567)) (node (node (lf 10268893319) (lf 122608163454996) (lf 10268893319) (lf 10268893319)) (node (lf 869299194305118368) (lf 8707601870102859120652) (lf 869299194305118368) (lf 869299194305118368)) (lf 70926084186217) (lf 3260771)) (node (node (lf 8191210140627507527822) (lf 1062954526560845862) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 97862038208532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389615723) (lf 9150593946049359642640))) (node (node (node (lf 1105927) (lf 138552290541646) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 108858027163718) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843361) (lf 91264968589350) (lf 1843361) (lf 1843361)) (lf 3293449)) (node (node (lf 9731956871) (lf 122604673974280) (lf 9731956871) (lf 9731956871)) (node (lf 16711622809) (lf 765686711228645384) (lf 16711622809) (lf 16711622809)) (node (lf 8255283307) (lf 8707908139066776682552) (lf 8255283307) (lf 8255283307)) (lf 3178821)) (node (node (lf 12416393367) (lf 129757338238996) (lf 12416393367) (lf 12416393367)) (node (lf 127008023044231) (lf 846753700323491852) (lf 127008023044231) (lf 127008023044231)) (lf 1153054011731837160) (lf 3539313)) (node (node (lf 12953329817) (lf 105014769909802) (lf 12953329817) (lf 12953329817)) (node (lf 132506252353681) (lf 108856349327380) (lf 132506252353681) (lf 132506252353681)) (lf 68727732084845) (lf 6715398552731947221016))) (node (node (node (lf 1122313) (lf 8855364996966898057270) (lf 1122313) (lf 1122313)) (node (lf 12550856883) (lf 111058459811914) (lf 12550856883) (lf 12550856883)) (node (lf 1990891) (lf 1044928579018194986) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 82209907356971112272592904) (lf 765688908842614796) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9224227824150620029098) (lf 846751504521461768) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1941613) (lf 1062952873937961020) (lf 1941613) (lf 1941613)) (lf 3391821)) (node (node (lf 12550627467) (lf 1004413778584485924) (lf 12550627467) (lf 12550627467)) (node (lf 119860593516682) (lf 909804098328018956) (lf 119860593516682) (lf 119860593516682)) (lf 13724936103172250681444) (lf 3391869)) (node (node (lf 1324114369164197927) (lf 909832140437930040) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 16577650839) (lf 6789149506826970382372) (lf 16577650839) (lf 16577650839)) (lf 2105595) (lf 136349911810076))) (node (node (node (lf 2885804043) (lf 8265123247394833252438) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 127556167565416) (lf 1499191) (lf 1499191)) (node (lf 129757943210148) (lf 909824986230325298) (lf 129757943210148) (lf 129757943210148)) (lf 3162411)) (node (node (lf 5570453523) (lf 1044957718492545036) (lf 5570453523) (lf 5570453523)) (node (lf 16980123837) (lf 738667307118788620) (lf 16980123837) (lf 16980123837)) (node (lf 7584210991) (lf 1062977062656868420) (lf 7584210991) (lf 7584210991)) (lf 3359063)) (node (node (lf 221199) (lf 860280998456541222) (lf 221199) (lf 221199)) (node (lf 1695823) (lf 90167738400788) (lf 1695823) (lf 1695823)) (lf 16577781943) (lf 85771570872336)) (node (node (lf 15637733513) (lf 103360469024828) (lf 15637733513) (lf 15637733513)) (node (lf 12765696389844702937114) (lf 828752499174735908) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 8658067577) (lf 1490998))))) (node (node (node (node (node (lf 90117) (lf 131953610063926) (lf 90117) (lf 90117)) (node (lf 101166211170440) (lf 105015977869372) (lf 101166211170440) (lf 101166211170440)) (node (lf 16980386011) (lf 909817289648930852) (lf 16980386011) (lf 16980386011)) (lf 8658034785)) (node (node (lf 11476770955) (lf 105012756471820) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 6272523563778688778248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047274535) (lf 97864320057394) (lf 7047274535) (lf 7047274535)) (lf 3359023)) (node (node (lf 1243008891927830546) (lf 76973599350796) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 516155) (lf 76970377510924) (lf 516155) (lf 516155)) (node (lf 16175194319) (lf 8707800062571324244042) (lf 16175194319) (lf 16175194319)) (lf 3490139)) (node (node (lf 1564833) (lf 860290894061338662) (lf 1564833) (lf 1564833)) (node (lf 114912858300615) (lf 801734195516096532) (lf 114912858300615) (lf 114912858300615)) (lf 70926621122665) (lf 1179664))) (node (node (node (lf 4630585349) (lf 1687630) (lf 4630585349) (lf 4630585349)) (node (lf 128655344099466) (lf 129749620613188) (lf 128655344099466) (lf 128655344099466)) (node (lf 1827035) (lf 8707908128071660404772) (lf 1827035) (lf 1827035)) (lf 3162371)) (node (node (lf 79174300680324) (lf 860288693024784392) (lf 79174300680324) (lf 79174300680324)) (node (lf 66524816023577) (lf 6567779555349635563528) (lf 66524816023577) (lf 66524816023577)) (node (lf 1621357445551800420) (lf 936849882932084792) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3440955)) (node (node (lf 12282159239) (lf 122608834625556) (lf 12282159239) (lf 12282159239)) (node (lf 178127595151364) (lf 801717704049704972) (lf 178127595151364) (lf 178127595151364)) (lf 7584161873) (lf 3260777)) (node (node (lf 6509830173) (lf 860290894329774122) (lf 6509830173) (lf 6509830173)) (node (lf 62128917192783) (lf 891813885987192852) (lf 62128917192783) (lf 62128917192783)) (lf 16980599027) (lf 100065759117336))) (node (node (node (lf 4765048839) (lf 136354072559706) (lf 4765048839) (lf 4765048839)) (node (lf 4362461201) (lf 108864469893190) (lf 4362461201) (lf 4362461201)) (node (lf 843877) (lf 8560226090190170095654) (lf 843877) (lf 843877)) (lf 3490065)) (node (node (lf 11745222791) (lf 105012488208392) (lf 11745222791) (lf 11745222791)) (node (lf 33539064487979) (lf 8560090965708674318344) (lf 33539064487979) (lf 33539064487979)) (node (lf 7181262891) (lf 1044938474622844988) (lf 7181262891) (lf 7181262891)) (lf 3162439)) (node (node (lf 1269787) (lf 1004393987374891044) (lf 1269787) (lf 1269787)) (node (lf 1035945575865442438) (lf 909804095509397516) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1990771) (lf 3309941)) (node (node (lf 1351717) (lf 891817741525762098) (lf 1351717) (lf 1351717)) (node (lf 1080987069898670224) (lf 129749620391956) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 14020102025499227619388) (lf 8855301930079440338968))) (node (node (node (lf 1188963496839159812) (lf 123159127523406) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 16308920467) (lf 1062963868517261392) (lf 16308920467) (lf 16308920467)) (node (lf 7047258181) (lf 8560226092389193351210) (lf 7047258181) (lf 7047258181)) (lf 3178789)) (node (node (lf 114908697043081) (lf 122604942295052) (lf 114908697043081) (lf 114908697043081)) (node (lf 35738222026781) (lf 1062924286098440200) (lf 35738222026781) (lf 35738222026781)) (node (lf 139104396091621) (lf 111056177938500) (lf 139104396091621) (lf 139104396091621)) (lf 3490127)) (node (node (lf 33537319477269) (lf 90166329491492) (lf 33537319477269) (lf 33537319477269)) (node (lf 7315529803) (lf 1044912087149379596) (lf 7315529803) (lf 7315529803)) (lf 2023543) (lf 3383707)) (node (node (lf 15503581351) (lf 1062954527768805432) (lf 15503581351) (lf 15503581351)) (node (lf 16711950551) (lf 6789167521225479897124) (lf 16711950551) (lf 16711950551)) (lf 2056439) (lf 102266258800686)))) (node (node (node (node (lf 1161938600137375748) (lf 1523770) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 127555698213000) (lf 111063492804676) (lf 127555698213000) (lf 127555698213000)) (node (lf 16980336797) (lf 1062939679261229092) (lf 16980336797) (lf 16980336797)) (lf 8657838145)) (node (node (lf 11476885643) (lf 122608834625599) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669463) (lf 630578719186059272) (lf 135802102669463) (lf 135802102669463)) (node (lf 15638257863) (lf 8560226096787239862322) (lf 15638257863) (lf 15638257863)) (lf 3162419)) (node (node (lf 1237015) (lf 105014500835348) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 1062926485121302540) (lf 1564859) (lf 1564859)) (node (lf 16040911055) (lf 1062960570519355466) (lf 16040911055) (lf 16040911055)) (lf 3440993)) (node (node (lf 1564827) (lf 1004411579695415334) (lf 1564827) (lf 1564827)) (node (lf 114912858267791) (lf 909820588183601172) (lf 114912858267791) (lf 114912858267791)) (lf 13872528070710259417144) (lf 136349106503696))) (node (node (node (lf 2483200005) (lf 1966192) (lf 2483200005) (lf 2483200005)) (node (lf 3154468879) (lf 14966227012) (lf 3154468879) (lf 3154468879)) (node (lf 1585337444088922192) (lf 6936777503711955402790) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3260675)) (node (node (lf 1171471) (lf 122604673859592) (lf 1171471) (lf 1171471)) (node (lf 12953526455) (lf 8560027915313891016712) (lf 12953526455) (lf 12953526455)) (node (lf 136905372803301) (lf 7674737348549831868472) (lf 136905372803301) (lf 136905372803301)) (lf 3244349)) (node (node (lf 1253401) (lf 122609505796116) (lf 1253401) (lf 1253401)) (node (lf 1468229559387799623) (lf 828739301813977100) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 132507192107217) (lf 3244397)) (node (node (lf 4362346513) (lf 891817740988891178) (lf 4362346513) (lf 4362346513)) (node (lf 6510223377) (lf 1062950674377408532) (lf 6510223377) (lf 6510223377)) (lf 16846315739) (lf 113259898847256))) (node (node (node (lf 13355786375) (lf 136355548954736) (lf 13355786375) (lf 13355786375)) (node (lf 167130062766096) (lf 936859779543466058) (lf 167130062766096) (lf 167130062766096)) (node (lf 942183) (lf 801734199945347114) (lf 942183) (lf 942183)) (lf 3293461)) (node (node (lf 1187857) (lf 76972189450252) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550600218) (lf 7453313342881852227592) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906726059) (lf 8560199080687033729084) (lf 15906726059) (lf 15906726059)) (lf 3342663)) (node (node (lf 3959644179) (lf 860290893927120932) (lf 3959644179) (lf 3959644179)) (node (lf 58829174300683) (lf 1062926485121695756) (lf 58829174300683) (lf 58829174300683)) (lf 7852679219) (lf 3424633)) (node (node (lf 160535408844804) (lf 105015306780722) (lf 160535408844804) (lf 160535408844804)) (node (lf 1522279351986053138) (lf 1044946171204288532) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 16980598973) (lf 100066027552796))) (node (node (node (lf 10268844169) (lf 123159932829786) (lf 10268844169) (lf 10268844169)) (node (lf 12416606373) (lf 127558314950738) (lf 12416606373) (lf 12416606373)) (node (lf 7315693605) (lf 828760195756130354) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 936828446616682632) (lf 1004413776973873164) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1423205656265465914) (lf 8707773004689676255240) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 138554573168874) (lf 114354712870980) (lf 138554573168874) (lf 138554573168874)) (lf 3293521)) (node (node (lf 10537361549) (lf 1044925280483532836) (lf 10537361549) (lf 10537361549)) (node (lf 7315480589) (lf 828752495148040212) (lf 7315480589) (lf 7315480589)) (lf 16712130803) (lf 3539327)) (node (node (lf 100617059360903) (lf 105015977476156) (lf 100617059360903) (lf 100617059360903)) (node (lf 2039961) (lf 8560090981101837107236) (lf 2039961) (lf 2039961)) (lf 2023663) (lf 119858445107246)))) (node (node (node (node (lf 1138823) (lf 1572928) (lf 1138823) (lf 1138823)) (node (lf 1342130966160039946) (lf 122609505796164) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 2072733) (lf 891802893958037540) (lf 2072733) (lf 2072733)) (lf 17249050817)) (node (node (lf 1155085) (lf 74773166194696) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 8707493781512778776584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577781959) (lf 1062947375842738226) (lf 16577781959) (lf 16577781959)) (lf 3309875)) (node (node (lf 5838675991) (lf 105015708942356) (lf 5838675991) (lf 5838675991)) (node (lf 4362575929) (lf 7453223273088327909388) (lf 4362575929) (lf 4362575929)) (node (lf 1974385) (lf 1062977063193772136) (lf 1974385) (lf 1974385)) (lf 3539297)) (node (node (lf 1826967) (lf 122606687240230) (lf 1826967) (lf 1826967)) (node (lf 8191291231262545068174) (lf 846774590507466772) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17249018041) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 119860592590926) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943849737030778894) (lf 936857580520210502) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12987084341976450596896) (lf 846767993974652966) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3178761)) (node (node (lf 5301723143) (lf 936853734980976648) (lf 5301723143) (lf 5301723143)) (node (lf 16711688377) (lf 7453250292487068925960) (lf 16711688377) (lf 16711688377)) (node (lf 1117024664621465828) (lf 8560226100085774745656) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506497)) (node (node (lf 10330428900450345598996) (lf 127550328922132) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12027736550504854511622) (lf 8560117989505461846028) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 141303419347153) (lf 3441009)) (node (node (lf 10805813393) (lf 105014769631274) (lf 10805813393) (lf 10805813393)) (node (lf 132506252353743) (lf 909830483788398612) (lf 132506252353743) (lf 132506252353743)) (lf 16846119099) (lf 131951596797976))) (node (node (node (lf 13355901063) (lf 9150449847353957941294) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 1044946171204460618) (lf 1466419) (lf 1466419)) (node (lf 1990885) (lf 846770192997908522) (lf 1990885) (lf 1990885)) (lf 3490073)) (node (node (lf 5435957261) (lf 860278797688422412) (lf 5435957261) (lf 5435957261)) (node (lf 138001394393259) (lf 7453331357280361742344) (lf 138001394393259) (lf 138001394393259)) (node (lf 16846250155) (lf 8707800054874742849596) (lf 16846250155) (lf 16846250155)) (lf 3260747)) (node (node (lf 12550643867) (lf 891817740586237988) (lf 12550643867) (lf 12550643867)) (node (lf 120410416439435) (lf 7674755338759085572108) (lf 120410416439435) (lf 120410416439435)) (lf 16846315699) (lf 3187075)) (node (node (lf 1368103) (lf 122607895085112) (lf 1368103) (lf 1368103)) (node (lf 12618104422856248573974) (lf 1062977062656868372) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1153060609606910140) (lf 113260167282716))) (node (node (node (lf 1812045835) (lf 136355548954736) (lf 1812045835) (lf 1812045835)) (node (lf 12349489316) (lf 1062977068226936936) (lf 12349489316) (lf 12349489316)) (node (lf 15906709733) (lf 8707709977384637136946) (lf 15906709733) (lf 15906709733)) (lf 3227943)) (node (node (lf 1204243) (lf 76972189958156) (lf 1204243) (lf 1204243)) (node (lf 12685107357) (lf 74774575988744) (lf 12685107357) (lf 12685107357)) (node (lf 7584211051) (lf 127550328815684) (lf 7584211051) (lf 7584211051)) (lf 3277139)) (node (node (lf 12684861581) (lf 105014367256612) (lf 12684861581) (lf 12684861581)) (node (lf 7315431437) (lf 936838887815544852) (lf 7315431437) (lf 7315431437)) (lf 16577880279) (lf 8264825971336519286800)) (node (node (lf 15637733541) (lf 909830485197799484) (lf 15637733541) (lf 15637733541)) (node (lf 67626072694859) (lf 7453313358275015016484) (lf 67626072694859) (lf 67626072694859)) (lf 1958079) (lf 138550143057966)))) (node (node (node (node (lf 1089541) (lf 123158187999296) (lf 1089541) (lf 1089541)) (node (lf 129204361715851) (lf 127556167467076) (lf 129204361715851) (lf 129204361715851)) (node (lf 778331) (lf 909817292467552292) (lf 778331) (lf 778331)) (lf 17248952545)) (node (node (lf 86321394720907) (lf 860278797419986952) (lf 86321394720907) (lf 86321394720907)) (node (lf 1515577) (lf 74771354255368) (lf 1515577) (lf 1515577)) (node (lf 1908841) (lf 846777889579302968) (lf 1908841) (lf 1908841)) (lf 3506487)) (node (node (lf 12282175639) (lf 12818350100) (lf 12282175639) (lf 12282175639)) (node (lf 1153027620231151800) (lf 747674508521160716) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 62129722695761) (lf 3309923)) (node (node (lf 1318945) (lf 105014501474342) (lf 1318945) (lf 1318945)) (node (lf 1712209) (lf 1044932977064558612) (lf 1712209) (lf 1712209)) (lf 8389615707) (lf 85772107743256))) (node (node (node (lf 1006706695) (lf 123159664394326) (lf 1006706695) (lf 1006706695)) (node (lf 855780147877691534) (lf 122608834723910) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 17248821457) (lf 1044926379994939430) (lf 17248821457) (lf 17248821457)) (lf 3326217)) (node (node (lf 11745239183) (lf 1044940126038065160) (lf 11745239183) (lf 11745239183)) (node (lf 12953526425) (lf 6936777487219280986120) (lf 12953526425) (lf 12953526425)) (node (lf 7315742795) (lf 891816085010546748) (lf 7315742795) (lf 7315742795)) (lf 3195205)) (node (node (lf 10805780617) (lf 12818743316) (lf 10805780617) (lf 10805780617)) (node (lf 126458200178887) (lf 7453331359479384997900) (lf 126458200178887) (lf 126458200178887)) (lf 1085498367919587536) (lf 3178869)) (node (node (lf 12953329809) (lf 93466273767466) (lf 12953329809) (lf 12953329809)) (node (lf 131956429430990) (lf 111055641018388) (lf 131956429430990) (lf 131956429430990)) (lf 68727732084797) (lf 7084333434206809341976))) (node (node (node (lf 9739988966106397196292) (lf 113262583201856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388627) (lf 114355585302608) (lf 12282388627) (lf 12282388627)) (node (lf 133056612319460) (lf 1062942977796112426) (lf 133056612319460) (lf 133056612319460)) (lf 3359007)) (node (node (lf 79724190736521) (lf 860288693293219852) (lf 79724190736521) (lf 79724190736521)) (node (lf 9224227824150620029082) (lf 909801896486141960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389501035) (lf 108857154650180) (lf 8389501035) (lf 8389501035)) (lf 3490125)) (node (node (lf 14698111115) (lf 936853736860024868) (lf 14698111115) (lf 14698111115)) (node (lf 128656686538890) (lf 8560226075896518934540) (lf 128656686538890) (lf 128656686538890)) (lf 1675407239156768882) (lf 3416479)) (node (node (lf 1324114368627269638) (lf 936853738202202168) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1108007568553853078) (lf 747687702660694052) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105591) (lf 138548935098396))) (node (node (node (lf 2885902347) (lf 8855419057754612645974) (lf 2885902347) (lf 2885902347)) (node (lf 31339772796967) (lf 127551134302303) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892455) (lf 936846584397201458) (lf 1892455) (lf 1892455)) (lf 3195179)) (node (node (lf 12013723795) (lf 1062954524816015372) (lf 12013723795) (lf 12013723795)) (node (lf 139101174472861) (lf 765688905285664780) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449731119) (lf 127551134302276) (lf 7449731119) (lf 7449731119)) (lf 3424599)) (node (node (lf 86441664369572614215221262) (lf 860285396503117862) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535523139655) (lf 828753594659684372) (lf 44535523139655) (lf 44535523139655)) (lf 16577650871) (lf 95667175669776)) (node (node (lf 12416491657) (lf 1044940129527726140) (lf 12416491657) (lf 12416491657)) (node (lf 16846119115) (lf 846766894463025188) (lf 16846119115) (lf 16846119115)) (lf 8658067569) (lf 113261912113206))))) (node (node (node (node (node (lf 155653) (lf 136351656640566) (lf 155653) (lf 155653)) (node (lf 127555698213028) (lf 108864469516356) (lf 127555698213028) (lf 127555698213028)) (node (lf 15101288605) (lf 936838887815807012) (lf 15101288605) (lf 15101288605)) (lf 8658034753)) (node (node (lf 13624254603) (lf 12818571284) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 6567671468958578475016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6912794663) (lf 8707773027779420438578) (lf 6912794663) (lf 6912794663)) (lf 3178801)) (node (node (lf 1243006692703223812) (lf 105014366601236) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 516151) (lf 909804095509004300) (lf 516151) (lf 516151)) (node (lf 16175194287) (lf 1044946171204354122) (lf 16175194287) (lf 16175194287)) (lf 3318163)) (node (node (lf 1826977) (lf 105014501081126) (lf 1826977) (lf 1826977)) (node (lf 131405666967755) (lf 828755793682972692) (lf 131405666967755) (lf 131405666967755)) (lf 66528306077753) (lf 113259361976336))) (node (node (node (lf 1409392645) (lf 1753174) (lf 1409392645) (lf 1409392645)) (node (lf 1053944579064422538) (lf 129757338239044) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1827031) (lf 1044925281288912932) (lf 1827031) (lf 1827031)) (lf 3187075)) (node (node (lf 85771571798154) (lf 860290892048072712) (lf 85771571798154) (lf 85771571798154)) (node (lf 1515703) (lf 738665110243147784) (lf 1515703) (lf 1515703)) (node (lf 1621361843598311524) (lf 101160573239352) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3506491)) (node (node (lf 14429642887) (lf 111057050353684) (lf 14429642887) (lf 14429642887)) (node (lf 1630279) (lf 8560090967907697573900) (lf 1630279) (lf 1630279)) (lf 8657969233) (lf 3309929)) (node (node (lf 2214797329) (lf 105014769516586) (lf 2214797329) (lf 2214797329)) (node (lf 53331750412305) (lf 909828284765110292) (lf 53331750412305) (lf 53331750412305)) (lf 16980599019) (lf 102264782405656))) (node (node (node (lf 9597689991) (lf 131956428636256) (lf 9597689991) (lf 9597689991)) (node (lf 7583834159) (lf 108859436556358) (lf 7583834159) (lf 7583834159)) (node (lf 876645) (lf 8707800042780114944038) (lf 876645) (lf 876645)) (lf 3178773)) (node (node (lf 13892706439) (lf 74774576095240) (lf 13892706439) (lf 13892706439)) (node (lf 67624059232307) (lf 8707664918298619166728) (lf 67624059232307) (lf 67624059232307)) (node (lf 16040960235) (lf 1062952873400762428) (lf 16040960235) (lf 16040960235)) (lf 3211591)) (node (node (lf 1946378259) (lf 860280998322323492) (lf 1946378259) (lf 1946378259)) (node (lf 1663051) (lf 936825693676273676) (lf 1663051) (lf 1663051)) (lf 7986913395) (lf 3342709)) (node (node (lf 19596091396) (lf 1004411580500721714) (lf 19596091396) (lf 19596091396)) (node (lf 131956429430928) (lf 7785185300) (lf 131956429430928) (lf 131956429430928)) (lf 14020102025499227553852) (lf 113259898847256))) (node (node (node (lf 9731907719) (lf 131955220676686) (lf 9731907719) (lf 9731907719)) (node (lf 133603213598867) (lf 114356994695248) (lf 133603213598867) (lf 133603213598867)) (node (lf 7047258149) (lf 936842188766707754) (lf 7047258149) (lf 7047258149)) (lf 3195173)) (node (node (lf 114909770817677) (lf 891817738975625228) (lf 114909770817677) (lf 114909770817677)) (node (lf 68723839311931) (lf 74774575874056) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135039063399416036) (lf 1044946171204288580) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539279)) (node (node (lf 33537050976269) (lf 122606553022500) (lf 33537050976269) (lf 33537050976269)) (node (lf 5436432397) (lf 1062926485658894348) (lf 5436432397) (lf 5436432397)) (lf 8121147479) (lf 3408255)) (node (node (lf 12282290311) (lf 1062950674377728056) (lf 12282290311) (lf 12282290311)) (node (lf 15101255833) (lf 765702101170208804) (lf 15101255833) (lf 15101255833)) (lf 2056431) (lf 105564793733166)))) (node (node (node (node (lf 1106053) (lf 123157785346106) (lf 1106053) (lf 1106053)) (node (lf 127555698196616) (lf 111057050353732) (lf 127555698196616) (lf 127555698196616)) (node (lf 2072801) (lf 90167738662948) (lf 2072801) (lf 2072801)) (lf 17249050873)) (node (node (lf 13624369291) (lf 12818571346) (lf 13624369291) (lf 13624369291)) (node (lf 135801968418983) (lf 7453115184498247565320) (lf 135801968418983) (lf 135801968418983)) (node (lf 15638257831) (lf 8707800049377184710706) (lf 15638257831) (lf 15638257831)) (lf 3195187)) (node (node (lf 1677910035) (lf 122606686879764) (lf 1677910035) (lf 1677910035)) (node (lf 1564855) (lf 76973598736396) (lf 1564855) (lf 1564855)) (node (lf 16040911023) (lf 8707908152260916215888) (lf 16040911023) (lf 16040911023)) (lf 3473761)) (node (node (lf 1826971) (lf 909832139229970470) (lf 1826971) (lf 1826971)) (node (lf 131405532717255) (lf 93463991631892) (lf 131405532717255) (lf 131405532717255)) (lf 16712130793) (lf 138548129792016))) (node (node (node (lf 4630683653) (lf 2031736) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 909835989198389318) (lf 7449468971) (lf 7449468971)) (node (lf 1585320401457250336) (lf 801731997700866086) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3285391)) (node (node (lf 3154255887) (lf 891817738707189768) (lf 3154255887) (lf 3154255887)) (node (lf 12416639129) (lf 8707601867903835865096) (lf 12416639129) (lf 12416639129)) (node (lf 16175145189) (lf 7674755362948341383224) (lf 16175145189) (lf 16175145189)) (lf 3350935)) (node (node (lf 13745439023113) (lf 6376013844) (lf 13745439023113) (lf 13745439023113)) (node (lf 1468220762757849094) (lf 7453313345080875483148) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 132507192074449) (lf 3260781)) (node (node (lf 6509830161) (lf 909832139498405930) (lf 6509830161) (lf 6509830161)) (node (lf 7583965201) (lf 101162854842388) (lf 7583965201) (lf 7583965201)) (lf 16846315707) (lf 117657945423896))) (node (node (node (lf 11208351879) (lf 138554572243056) (lf 11208351879) (lf 11208351879)) (node (lf 167133284139054) (lf 1004417079669555274) (lf 167133284139054) (lf 167133284139054)) (node (lf 1594336947366314084) (lf 7674674290458467172394) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3326229)) (node (node (lf 1140973577) (lf 122604941901836) (lf 1140973577) (lf 1140973577)) (node (lf 103916399648939) (lf 7674674271766769500168) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040943819) (lf 8707773033276978577468) (lf 16040943819) (lf 16040943819)) (lf 3162443)) (node (node (lf 6107389979) (lf 105014366863396) (lf 6107389979) (lf 6107389979)) (node (lf 58829979607051) (lf 76973599129612) (lf 58829979607051) (lf 58829979607051)) (lf 8255332403) (lf 3449251)) (node (node (lf 160535408844804) (lf 860290895269298232) (lf 160535408844804) (lf 160535408844804)) (node (lf 1522279352254488594) (lf 1062960569982205972) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 17249050861) (lf 102265050841116))) (node (node (node (lf 684626317392527492) (lf 138553095848026) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12685041829) (lf 129749620613202) (lf 12685041829) (lf 12685041829)) (node (lf 7852564549) (lf 846774591044419634) (lf 7852564549) (lf 7852564549)) (lf 3326245)) (node (node (lf 936836693155233932) (lf 936853735249412108) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1423205656064114716) (lf 909801899304763400) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 138554371817700) (lf 1044949469739221060) (lf 138554371817700) (lf 138554371817700)) (lf 3162451)) (node (node (lf 12684861595) (lf 1062954526426628132) (lf 12684861595) (lf 12684861595)) (node (lf 7315529797) (lf 90164517175316) (lf 7315529797) (lf 7315529797)) (lf 16712130791) (lf 83572547584016)) (node (node (lf 1035927981531652230) (lf 103360468910140) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16711950489) (lf 8707664933691781955620) (lf 16711950489) (lf 16711950489)) (lf 2023647) (lf 123156980039726)))) (node (node (node (node (lf 1204359) (lf 113262583201856) (lf 1204359) (lf 1204359)) (node (lf 1342130966965346314) (lf 6376013892) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 138553499271324) (lf 7674755351953225105444) (lf 138553499271324) (lf 138553499271324)) (lf 17249018097)) (node (node (lf 1946263563) (lf 122604673466376) (lf 1946263563) (lf 1946263563)) (node (lf 9076653869361651925142) (lf 630578722407284744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577781927) (lf 8707908135768241799218) (lf 16577781927) (lf 16577781927)) (lf 3326259)) (node (node (lf 5838921751) (lf 122607894986772) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 7674584201973245181964) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 62129856946281) (lf 3162467)) (node (node (lf 1564815) (lf 1044940128051331110) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125297806) (lf 97861098684436) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712016057) (lf 131951059927056))) (node (node (node (lf 11074117765) (lf 123159127523406) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 1004417079401119814) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843409) (lf 7674692302657953431590) (lf 1843409) (lf 1843409)) (lf 3211529)) (node (node (lf 5301985295) (lf 936823495659749384) (lf 5301985295) (lf 5301985295)) (node (lf 1515673) (lf 8560054936911655288840) (lf 1515673) (lf 1515673)) (node (lf 1925227) (lf 8707800052675719594040) (lf 1925227) (lf 1925227)) (lf 3522881)) (node (node (lf 10330428900450345598984) (lf 127558314950676) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 127008023109831) (lf 8707691942095406694412) (lf 127008023109831) (lf 127008023109831)) (lf 141303419314385) (lf 3457393)) (node (node (lf 12953329821) (lf 1044940128319766570) (lf 12953329821) (lf 12953329821)) (node (lf 123709085573265) (lf 936852081955274772) (lf 123709085573265) (lf 123709085573265)) (lf 9298289549712696230074) (lf 136349643374616))) (node (node (node (lf 13356032135) (lf 7084387493895012302902) (lf 13356032135) (lf 13356032135)) (node (lf 1378164161762451474) (lf 1044957722653294666) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1925351) (lf 909820588183814186) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 2214731785) (lf 1004393985764278284) (lf 2214731785) (lf 2214731785)) (node (lf 138001260109995) (lf 7674692286165279014920) (lf 138001260109995) (lf 138001260109995)) (node (lf 15772246187) (lf 1062952873400877116) (lf 15772246187) (lf 15772246187)) (lf 3342667)) (node (node (lf 12550627475) (lf 1004411579561197604) (lf 12550627475) (lf 12550627475)) (node (lf 129206509461643) (lf 8560199054298754662412) (lf 129206509461643) (lf 129206509461643)) (lf 137455464243378) (lf 3219847)) (node (node (lf 56628540203047) (lf 891817741928415288) (lf 56628540203047) (lf 56628540203047)) (node (lf 16577650887) (lf 127551134302228) (lf 16577650887) (lf 16577650887)) (lf 1056891) (lf 123155772080156))) (node (node (node (lf 2885787659) (lf 8265105228598277226574) (lf 2885787659) (lf 2885787659)) (node (lf 12617924772) (lf 1062977062656868447) (lf 12617924772) (lf 12617924772)) (node (lf 15638241445) (lf 846774594265645106) (lf 15638241445) (lf 15638241445)) (lf 3260711)) (node (node (lf 3422724115) (lf 1044940126306500620) (lf 3422724115) (lf 3422724115)) (node (lf 16980091067) (lf 8707908112678497615880) (lf 16980091067) (lf 16980091067)) (node (lf 7584211047) (lf 129749620506692) (lf 7584211047) (lf 7584211047)) (lf 3293523)) (node (node (lf 846764701413228684) (lf 90167738884132) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1495239061718728716) (lf 1044925280483049492) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 16577880247) (lf 8855121781696298680336)) (node (node (lf 12416508041) (lf 936852082962071612) (lf 12416508041) (lf 12416508041)) (node (lf 67626072629275) (lf 7674674287159932289060) (lf 67626072629275) (lf 67626072629275)) (lf 9445859000902036996286) (lf 102266795671606)))) (node (node (node (node (lf 872488965) (lf 131954281152576) (lf 872488965) (lf 872488965)) (node (lf 102266259726474) (lf 127550328922180) (lf 102266259726474) (lf 102266259726474)) (node (lf 778327) (lf 8560226089090658467876) (lf 778327) (lf 778327)) (lf 17248952513)) (node (node (lf 86321394720901) (lf 1004393985495842824) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737953558553) (lf 1062924286098046984) (lf 35737953558553) (lf 35737953558553)) (node (lf 66528037642343) (lf 7674692312553558081592) (lf 66528037642343) (lf 66528037642343)) (lf 3522871)) (node (node (lf 14429659287) (lf 6375899156) (lf 14429659287) (lf 14429659287)) (node (lf 9445602264933595545760) (lf 8560036924712169029644) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7584194665) (lf 3342691)) (node (node (lf 2214830105) (lf 91267250511910) (lf 2214830105) (lf 2214830105)) (node (lf 6510223439) (lf 97864319909908) (lf 6510223439) (lf 6510223439)) (lf 8389615675) (lf 7084252369413516525592))) (node (node (node (lf 2617319431) (lf 136353804124246) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260774) (lf 1044943978019749958) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206689) (lf 1062940778772856870) (lf 15101206689) (lf 15101206689)) (lf 3244301)) (node (node (lf 13892722831) (lf 1044957718224109576) (lf 13892722831) (lf 13892722831)) (node (lf 16711688377) (lf 801715505026449416) (lf 16711688377) (lf 16711688377)) (node (lf 7315742763) (lf 909830483788464188) (lf 7315742763) (lf 7315742763)) (lf 3260741)) (node (node (lf 12416458905) (lf 7785406484) (lf 12416458905) (lf 12416458905)) (node (lf 117661570228358) (lf 7674692288364302270476) (lf 117661570228358) (lf 117661570228358)) (lf 1153054011731837136) (lf 3195253)) (node (node (lf 15100813457) (lf 860288695843356722) (lf 15100813457) (lf 15100813457)) (node (lf 123159329751184) (lf 114354578554900) (lf 123159329751184) (lf 123159329751184)) (lf 70926889558125) (lf 8855220865286147522584))) (node (node (node (lf 1188959098322862084) (lf 123158187999296) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16308953267) (lf 122609505812560) (lf 16308953267) (lf 16308953267)) (node (lf 1876069) (lf 93466273546282) (lf 1876069) (lf 1876069)) (lf 3440927)) (node (node (lf 114908697059469) (lf 860290892316508172) (lf 114908697059469) (lf 114908697059469)) (node (lf 9224227824150619963546) (lf 936823494653018120) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389533805) (lf 1062958370958917700) (lf 8389533805) (lf 8389533805)) (lf 3359055)) (node (node (lf 14698373275) (lf 936838888822538276) (lf 14698373275) (lf 14698373275)) (node (lf 128657491845258) (lf 8707800028486463782924) (lf 128657491845258) (lf 128657491845258)) (lf 1675405039932162148) (lf 3506557)) (node (node (lf 1324114369164140550) (lf 105015709155384) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1843415) (lf 8560036937906308562980) (lf 1843415) (lf 1843415)) (lf 2105583) (lf 8265006121918684200988))) (node (node (node (lf 5033517067) (lf 8855446079352376918102) (lf 5033517067) (lf 5033517067)) (node (lf 30239992635415) (lf 127558315049064) (lf 30239992635415) (lf 30239992635415)) (node (lf 7449944167) (lf 97862038356018) (lf 7449944167) (lf 7449944167)) (lf 3244331)) (node (node (lf 12013756563) (lf 1062926485121916940) (lf 12013756563) (lf 12013756563)) (node (lf 16980091037) (lf 801717702841499660) (lf 16980091037) (lf 16980091037)) (node (lf 110620845065368920025317422) (lf 129750157590596) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3490135)) (node (node (lf 1319067) (lf 1004400584578973734) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929465414) (lf 846767993437601812) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9150697582724241866934) (lf 100065222246416)) (node (node (lf 15637880997) (lf 1062952873400721468) (lf 15637880997) (lf 15637880997)) (node (lf 14698504347) (lf 7453331372673524531236) (lf 14698504347) (lf 14698504347)) (lf 8658067553) (lf 117659958689846))))) (node (node (node (node (node (lf 155655) (lf 138550679928886) (lf 155655) (lf 155655)) (node (lf 127554490237064) (lf 108858027065412) (lf 127554490237064) (lf 127554490237064)) (node (lf 2072795) (lf 90165456961572) (lf 2072795) (lf 2072795)) (lf 8657969249)) (node (node (lf 11476787339) (lf 122606687084582) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 6789032397843495747592) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040927463) (lf 909824989048946738) (lf 16040927463) (lf 16040927463)) (lf 3211569)) (node (node (lf 1243008891726479364) (lf 90166329114644) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 516143) (lf 936825693675880460) (lf 516143) (lf 516143)) (node (lf 16040943823) (lf 8707908148962381332554) (lf 16040943823) (lf 16040943823)) (lf 3375457)) (node (node (lf 1269911) (lf 91265841004582) (lf 1269911) (lf 1269911)) (node (lf 114912858300559) (lf 846770192460890132) (lf 114912858300559) (lf 114912858300559)) (lf 113643749955258445950943288) (lf 123154966773776))) (node (node (node (lf 2483134469) (lf 1785946) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 12818743364) (lf 1433647) (lf 1433647)) (node (lf 1827023) (lf 1062939679798427684) (lf 1827023) (lf 1827023)) (lf 3195139)) (node (node (lf 85771370446980) (lf 105012487815176) (lf 85771370446980) (lf 85771370446980)) (node (lf 12416639129) (lf 7674584199774221926408) (lf 12416639129) (lf 12416639129)) (node (lf 16175145191) (lf 1044936275599589432) (lf 16175145191) (lf 16175145191)) (lf 3522875)) (node (node (lf 14429905047) (lf 122609103093780) (lf 14429905047) (lf 14429905047)) (node (lf 56630687948871) (lf 8707664920497642422284) (lf 56630687948871) (lf 56630687948871)) (lf 111225898279995991999184976) (lf 3342697)) (node (node (lf 4362346521) (lf 93464864260138) (lf 4362346521) (lf 4362346521)) (node (lf 62127843434513) (lf 936849882931986452) (lf 62127843434513) (lf 62127843434513)) (lf 16980599003) (lf 105563317338136))) (node (node (node (lf 10134560903) (lf 136354475212896) (lf 10134560903) (lf 10134560903)) (node (lf 7583686673) (lf 122608835002438) (lf 7583686673) (lf 7583686673)) (node (lf 942181) (lf 1062940779310055462) (lf 942181) (lf 942181)) (lf 3195157)) (node (node (lf 13892968591) (lf 122604674252808) (lf 13892968591) (lf 13892968591)) (node (lf 67624059232299) (lf 801715508247674888) (lf 67624059232299) (lf 67624059232299)) (node (lf 16846266603) (lf 103361878196284) (lf 16846266603) (lf 16846266603)) (lf 3260743)) (node (node (lf 3959660571) (lf 860285396368900132) (lf 3959660571) (lf 3959660571)) (node (lf 6107553867) (lf 76971317428236) (lf 6107553867) (lf 6107553867)) (lf 8255348851) (lf 3252619)) (node (node (lf 19596607525) (lf 1044940128856637490) (lf 19596607525) (lf 19596607525)) (node (lf 1522279352254513235) (lf 108859436351508) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 16980599021) (lf 9298239960631389061144))) (node (node (node (lf 9731907717) (lf 119861129461846) (lf 9731907717) (lf 9731907717)) (node (lf 1089973376620322962) (lf 122609506091088) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7852630117) (lf 1062942978333311018) (lf 7852630117) (lf 7852630117)) (lf 3227941)) (node (node (lf 114909770817673) (lf 1004411577950584844) (lf 114909770817673) (lf 114909770817673)) (node (lf 68723570860061) (lf 7674755336560062316552) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135039063399416036) (lf 1062960569982206020) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211601)) (node (node (lf 10478020867438799962124) (lf 1044925280483270692) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7315480645) (lf 747687700647411732) (lf 7315480645) (lf 7315480645)) (lf 8121147447) (lf 3441023)) (node (node (lf 15503646887) (lf 105015709433912) (lf 15503646887) (lf 15503646887)) (node (lf 2040033) (lf 8707628904894762926116) (lf 2040033) (lf 2040033)) (lf 2056415) (lf 1425454)))) (node (node (node (node (lf 1138821) (lf 131953878499386) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 122609103093828) (lf 1400875) (lf 1400875)) (node (lf 1843357) (lf 891802891676336164) (lf 1843357) (lf 1843357)) (lf 17249050865)) (node (node (lf 13624500363) (lf 1004379691844468744) (lf 13624500363) (lf 13624500363)) (node (lf 135801968320663) (lf 630578720125583368) (lf 135801968320663) (lf 135801968320663)) (node (lf 16040911047) (lf 936846586813218866) (lf 16040911047) (lf 16040911047)) (lf 3227955)) (node (node (lf 1677910023) (lf 105014769303572) (lf 1677910023) (lf 1677910023)) (node (lf 1564847) (lf 6789140486433576091660) (lf 1564847) (lf 1564847)) (node (lf 16040714415) (lf 1044949470544724048) (lf 16040714415) (lf 16040714415)) (lf 3490145)) (node (node (lf 1237135) (lf 936853736994242598) (lf 1237135) (lf 1237135)) (node (lf 113813078204559) (lf 1044928579017981972) (lf 113813078204559) (lf 113813078204559)) (lf 16712130745) (lf 8265006115321614434320))) (node (node (node (lf 4630814725) (lf 2064508) (lf 4630814725) (lf 4630814725)) (node (lf 3154436111) (lf 909835982755938374) (lf 3154436111) (lf 3154436111)) (node (lf 1585337444088922144) (lf 801732000922091558) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3293443)) (node (node (lf 5301739535) (lf 1004411577682149384) (lf 5301739535) (lf 5301739535)) (node (lf 16711622839) (lf 738665113464373256) (lf 16711622839) (lf 16711622839)) (node (lf 16712016101) (lf 8560199078488010473528) (lf 16712016101) (lf 16712016101)) (lf 3375425)) (node (node (lf 18143619751945) (lf 14965948436) (lf 18143619751945) (lf 18143619751945)) (node (lf 1468229558850871302) (lf 7674674273965792755724) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 141303419347177) (lf 3211631)) (node (node (lf 6510092321) (lf 936853737262678058) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192721) (lf 103358656905236) (lf 62128917192721) (lf 62128917192721)) (lf 16846250203) (lf 119856968712216))) (node (node (node (lf 13355835527) (lf 138555109113976) (lf 13355835527) (lf 13355835527)) (node (lf 167133283991568) (lf 111057050419274) (lf 167133283991568) (lf 167133283991568)) (node (lf 1892581) (lf 8560118005998136262698) (lf 1892581) (lf 1892581)) (lf 3375385)) (node (node (lf 1140957193) (lf 860277698176778252) (lf 1140957193) (lf 1140957193)) (node (lf 103916399648923) (lf 8707691939896383438856) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040943787) (lf 909830486607085628) (lf 16040943787) (lf 16040943787)) (lf 3195211)) (node (node (lf 10537361555) (lf 90166329376804) (lf 10537361555) (lf 10537361555)) (node (lf 12175328519692063694858) (lf 8560181039900245147660) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 7718199347) (lf 3506553)) (node (node (lf 1351813) (lf 105015709040696) (lf 1351813) (lf 1351813)) (node (lf 1761367) (lf 111058459639828) (lf 1761367) (lf 1761367)) (lf 17249050813) (lf 105563585773596))) (node (node (node (lf 1138699) (lf 131956428636256) (lf 1138699) (lf 1138699)) (node (lf 12685090981) (lf 7785406546) (lf 12685090981) (lf 12685090981)) (node (lf 7852564517) (lf 7674692309255023198258) (lf 7852564517) (lf 7852564517)) (lf 3162407)) (node (node (lf 936836693155233928) (lf 936825694683004940) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12953559227) (lf 8707800026287440527368) (lf 12953559227) (lf 12953559227)) (node (lf 138554573168868) (lf 1062963868517138500) (lf 138554573168868) (lf 138554573168868)) (lf 3195219)) (node (node (lf 10805813389) (lf 1062939679261450276) (lf 10805813389) (lf 10805813389)) (node (lf 5436383245) (lf 891802890870751252) (lf 5436383245) (lf 5436383245)) (lf 16712130775) (lf 6420151563962208682000)) (node (node (lf 12416508069) (lf 122608163520572) (lf 12416508069) (lf 12416508069)) (node (lf 136354475983000) (lf 801730901410463780) (lf 136354475983000) (lf 136354475983000)) (lf 2023615) (lf 131953073193006)))) (node (node (node (node (lf 1204363) (lf 117660629778496) (lf 1204363) (lf 1204363)) (node (lf 102816082649227) (lf 14965948484) (lf 102816082649227) (lf 102816082649227)) (node (lf 1826911) (lf 909817290185850916) (lf 1826911) (lf 1826911)) (lf 17249018081)) (node (node (lf 1946296333) (lf 860277697908342792) (lf 1946296333) (lf 1946296333)) (node (lf 9076653869361651826838) (lf 738665108095533064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15503777959) (lf 1044932977870307378) (lf 15503777959) (lf 15503777959)) (lf 3359031)) (node (node (lf 10268893331) (lf 105015977410580) (lf 10268893331) (lf 10268893331)) (node (lf 106115557171361) (lf 8560027917512914272268) (lf 106115557171361) (lf 106115557171361)) (lf 7584211053) (lf 3195235)) (node (node (lf 1826959) (lf 1044957720237375526) (lf 1826959) (lf 1826959)) (node (lf 8781650092566125265038) (lf 909824986230177812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1153058410315186360) (lf 8265105194513416765456))) (node (node (node (lf 90169349832837) (lf 136353267253326) (lf 90169349832837) (lf 90169349832837)) (node (lf 131403384971431) (lf 108864469614662) (lf 131403384971431) (lf 131403384971431)) (node (lf 2105569) (lf 909818389160558630) (lf 2105569) (lf 2105569)) (lf 3260681)) (node (node (lf 9731956875) (lf 74773166702600) (lf 9731956875) (lf 9731956875)) (node (lf 2039993) (lf 8707628889501600137224) (lf 2039993) (lf 2039993)) (node (lf 7449976939) (lf 936849885348102200) (lf 7449976939) (lf 7449976939)) (lf 3547567)) (node (node (lf 10268893321) (lf 129749620613140) (lf 10268893321) (lf 10268893321)) (node (lf 118211393151111) (lf 828739305035202572) (lf 118211393151111) (lf 118211393151111)) (lf 9445818464107210014928) (lf 3482023)) (node (node (lf 10805780625) (lf 1062954526829281322) (lf 10805780625) (lf 10805780625)) (node (lf 132505178595473) (lf 1044938474622779412) (lf 132505178595473) (lf 132505178595473)) (lf 2072701) (lf 138548666662936))) (node (node (node (lf 7305658333200028598407) (lf 105565330604086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1378164162030886930) (lf 1062960575552520266) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1990887) (lf 93463991844906) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 5435957257) (lf 860280996711710732) (lf 5435957257) (lf 5435957257)) (node (lf 7010609527555859234970) (lf 8707709954294892953608) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224444023324234301610) (lf 8707908141265799938108) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375437)) (node (node (lf 14698111123) (lf 909832139095752740) (lf 14698111123) (lf 14698111123)) (node (lf 128657491869899) (lf 8707773006888699510796) (lf 128657491869899) (lf 128657491869899)) (lf 68727597867109) (lf 3375485)) (node (node (lf 1324087980348203014) (lf 1004411580903374904) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14430036119) (lf 129750157590548) (lf 14430036119) (lf 14430036119)) (lf 115457138689183988937637950) (lf 131951865233436))) (node (node (node (lf 5033271307) (lf 9298167932724164952142) (lf 5033271307) (lf 5033271307)) (node (lf 12617973924) (lf 1062977070374420584) (lf 12617973924) (lf 12617973924)) (node (lf 15906676901) (lf 891810587452407858) (lf 15906676901) (lf 15906676901)) (lf 3309863)) (node (node (lf 5570207763) (lf 1044912086343999500) (lf 5570207763) (lf 5570207763)) (node (lf 12953559197) (lf 1062924286635638792) (lf 12953559197) (lf 12953559197)) (node (lf 7584211023) (lf 7785300036) (lf 7584211023) (lf 7584211023)) (lf 3342675)) (node (node (lf 270359) (lf 122606553301028) (lf 270359) (lf 270359)) (node (lf 1495254455284219916) (lf 1062939679260966932) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 16577781975) (lf 9297843639466133225488)) (node (node (lf 15637880999) (lf 105015977590844) (lf 15637880999) (lf 15637880999)) (node (lf 12765570287405265141786) (lf 8707691955289546227748) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 2105473) (lf 105565330604086)))) (node (node (node (node (lf 1409359877) (lf 136352327729216) (lf 1409359877) (lf 1409359877)) (node (lf 128655344124075) (lf 127558314950724) (lf 128655344124075) (lf 128655344124075)) (node (lf 778319) (lf 8707800041680603316260) (lf 778319) (lf 778319)) (lf 17248821441)) (node (node (lf 702640716170477700) (lf 860280996443275272) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524816023607) (lf 74774575480840) (lf 66524816023607) (lf 66524816023607)) (node (lf 66528037642341) (lf 846777892800528440) (lf 66528037642341) (lf 66528037642341)) (lf 3359035)) (node (node (lf 12282159251) (lf 14965833748) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231151776) (lf 765688907030675468) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 8657969261) (lf 3178857)) (node (node (lf 2214830097) (lf 122606687518758) (lf 2214830097) (lf 2214830097)) (node (lf 7583965263) (lf 846777889042399252) (lf 7583965263) (lf 7583965263)) (lf 8255266907) (lf 8264843990133075312664))) (node (node (node (lf 4764803079) (lf 123159932829786) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 1062958376529264710) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 17248821457) (lf 7674737338654227218470) (lf 17248821457) (lf 17248821457)) (lf 3293453)) (node (node (lf 11745222795) (lf 1062954524547579912) (lf 11745222795) (lf 11745222795)) (node (lf 136902151184537) (lf 7453286321284087955464) (lf 136902151184537) (lf 136902151184537)) (node (lf 8255266891) (lf 936852081955340348) (lf 8255266891) (lf 8255266891)) (lf 3293509)) (node (node (lf 12416393353) (lf 14966226964) (lf 12416393353) (lf 12416393353)) (node (lf 126457663250566) (lf 8707709956493916209164) (lf 126457663250566) (lf 126457663250566)) (lf 1153054011731804368) (lf 3228021)) (node (node (lf 15101075617) (lf 105015306387506) (lf 15101075617) (lf 15101075617)) (node (lf 131955422773392) (lf 5503483924) (lf 131955422773392) (lf 131955422773392)) (lf 70926889558077) (lf 9297942723055982067736))) (node (node (node (lf 1188963496369373188) (lf 131954281152576) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12550824083) (lf 1044949469739343952) (lf 12550824083) (lf 12550824083)) (node (lf 7315726437) (lf 8560199070791429079082) (lf 7315726437) (lf 7315726437)) (lf 3490079)) (node (node (lf 114908697059465) (lf 105012756250636) (lf 114908697059465) (lf 114908697059465)) (node (lf 9224227823600260169882) (lf 74772294172680) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13429788193594314408036) (lf 108859436351556) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3408207)) (node (node (lf 1286173) (lf 1004417077119418404) (lf 1286173) (lf 1286173)) (node (lf 1053962173398212746) (lf 936825696092291084) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1675407238955417700) (lf 3539325)) (node (node (lf 12282355879) (lf 122607895199800) (lf 12282355879) (lf 12282355879)) (node (lf 2040023) (lf 8707610890496253411364) (lf 2040023) (lf 2040023)) (lf 2105567) (lf 8265105201110486532124))) (node (node (node (lf 9597722763) (lf 9298167937122211463254) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 129755190820972) (lf 65424633258023) (lf 65424633258023)) (node (lf 7986815079) (lf 1044932977064706098) (lf 7986815079) (lf 7986815079)) (lf 3309867)) (node (node (lf 97866870866067) (lf 1062972117002059788) (lf 97866870866067) (lf 97866870866067)) (node (lf 1135012671898730652) (lf 828739301008375820) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16175194347) (lf 909835984165224518) (lf 16175194347) (lf 16175194347)) (lf 3359067)) (node (node (lf 1319063) (lf 860288695038050342) (lf 1319063) (lf 1319063)) (node (lf 100949364644900102929465358) (lf 1062940778772611092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2039929) (lf 102264245534736)) (node (node (lf 15637717129) (lf 1062954528037240892) (lf 15637717129) (lf 15637717129)) (node (lf 1126021967331803290) (lf 8707709969688055742500) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 8658067521) (lf 119858981978166))))))
set_option maxRecDepth 524288 in
private def p24682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ea32bc7110cad1b6e38886da8dc71c4437146ad8e221c0a321c7110c85194e388865280171ab4005466d8d5a19b231dc6ad0c751a5635686948c5f1c1431746eb8e0a1baa31fc7050c7d1bd638286f48e6b1cdc39a46e18e6e1b8237dc74d0df51d063ad87588e031d6c38046d98eb61b62350c75b0d411c663b187188c631d8c31846ff8ec61bfa37cc7630df11b763b186dc8d3f1d8c34f46978ec61a5a398c7310e811ba63a386e88da31d1c36846ab8e8e1aaa344c7470d1118f63a3863c89fb1d5427e46e78eaa1b9a343c7550d0d1c563a987148c471d4c31146ed8ea61bb22ebc76b0bad1cbe3b285d68e3b1da42eb471b8ece175a38cc7610bad13f639784fc889b1c6422647178e2e113238ac7150899198638e844c8cbf1c6c226417b8cbe05ea32ec66102f5196e32e817a8c63196c0bd400b8c62002a317c62f001518ae315800a8c4f189c00546238c46002a164c30305910b2e18182ca87a310741e843d3883a0f4a1bec41f06f90e0620f83809c531064217442b883210aa216c419085938060d78e009bf70c2c6fd4ddf8612377a190c1bf064137861858de0886306b42184dc589863712713c1bb1b7938962358d749aef012c6bb4d53861e354a6a5c30b1a9508f6187823c8733109c1cc4393884e0e4a1c8c42707210e5e213839685270c341494297861a0a5a14cc30d05310b7e18582de85b30c2c16c42d786160b5a1edc42507b50a461868290852b0c3414a431b86120c6a18ec30906390c66184831887ff108c1ff42fb836a0bea6b8c30d1ae1388e282853e9c4304cc70fc70b0ca31d343284e1d805a0c8a6f8cdf1020d386e07b8df28dfb1a6c38886fc8d331d3434c4e19809a066270bc5050a7138560db80ee9c271574708c3231c1f1afc3a14e0d81ea37ca705c1b5063d382632587429c0f1384271845a9c0b015424b83428b4716a42d182669c07030c05f80189c031064305842e9bff0c3c05d8d528cb31adc32c4dfd836e05026fdc5a905b110ce20c84329bf3140427f845a9bef1c2c3a5c74d0e9537d620c81a3085d2d661b3837316b137ce01681051be337041914def9bd61f626f6c4d508b537ae40f82e310210b6e18582da9bd305f40c381408d031ab43404de7830a064c0a04de5892a12442fa4de3836205026f0c5a905b5377e309831c9bbb1c9431cc7050c71376e245833e85bb0c2c16e4dd9861616a416e4dd789aa023c1114241861e09026eac309036a0c626e9c4630949374611e8dcf8a1a142422d4dcd80ea0852190c61f0641372e23183229b9307bc14a81ec9b8f034c06b8a869b8b01f410a46bf8e0a1afa6e1c0f7005635ac6b081048c971c143254dc18d821936356864c872b10841da80bd072936fe30f81bf063d36f605d80ec85f70bec6ddc613063d10c620c8607075e10c26dcc467004207326dbc46b097a01d46ba82130cf2198a6dac0f10c8936ce2d2860d0be936c62138425068536be0de80a88d1701f410940f18ea61a2a075c0f1030203aa6d6cdad08de11ac67e4dad9816119c6064283860a0a0a6d5c6350d7536a604283589b4f10942778019029e0662341c7630d05340e38486558eb619522d2c5a519c3168c22d40a9817603ba052c0a5001e02a25a9c08506b52d165a98cef168a33825a9cb5306d20d9c5ae4b539a060dcc5a94ae789a20d5c2d5845a95bb2b74577836715cd369618483209b4705241fc4b4586d60d9c5a24d47884e031c6a34da1810a0d726cfc473099213a26cec6b30e1f1c443874d9b861616c427f85f49b33108c18585b30be9365e0df83209b2b02ec0dd80e89b2703d40834d9188ca072a6c7c48500860cc26c6c1550031362e0e48d8980ba361e33286358eaa18d26c2c5050a79360e33181ca9b0316a42fa4d7f82e6029a6bec6f90ec6193a6bdc6250d7135e62e884ea9aef113c19f4d75804e0732395c7470e55027e070809e9ae717042af462d8c5a1d042af4d718af6049c14a4d6f8a5e14a42fa4d6d81ee041a6b5c46f039935a60d1817b085e196c3b187069acf15246b2c0f70799358e0838d618cd2192639886489abf044c2b28d5d826a162c6adc6530e221d3a6acc5030a79355e0c0817f048217ac14b4d558996116a6a9c5050481354618281110ace0a142c586970ec61d226a7c4b30a8316342c885f48a7714ec2ee85409a9b1354047835a973b09b45ce4d4b8b620b626a4c0051a7d34e634587530e7519be69c866e9a8f143c1ca4d45861e143c120423f861e08fa6a1c7ab0f423506213850f073134fe2a582549a7b109c1ca46cd8cee1b2638286c88d871d4c36646258c4a1b0a69dc6c31a731d4c38f46798ea619e269bc11d0331315625e84bb18a91bce31686f28e43120419746c5894a18a631487208d2318b4348468d8c521b12338c6710eaa1a3269ac7550ce108ee187823a9a6719c43aa867a9a6318042c44d2f8ea619ba696c68f0cfb1d1c33e4d2b8e1a190639b864089df0484092801889d713bc22884ea8233048c08f8018822f046408b8018863f0c2418f4d298a7a11cc29f47578d3e1d8c3ab4d2780ca019c00c4d258a46148465c4d239a4632c41b98ca09a470dac1b48ca89a430dcc65e4d1f8bc217640a982da9a3b14842918cd69a3734643cac86f07561e5268cc3a9073e218a68bc04d00a2066268ac1af0629) (q (ReplayFast.packedGroup 6 0x3bf4485469d9a9207fc44d869d12fe0c4c4c1826d12f6242c4cd801f1df135264858f01132a1a744bf81910bc2060c2f7899b0b2e11842c28d4911360504778c1310f69352634e897f061e0c4c4c1826d12f6152c778855d0e7603c46a48f03853a1ed43f8806b04861e2a780c30910253bfe18487a69dfb1a744bf819103060c2444d814102621e9a77dc30b061e3baa77ccef11deb266c236898492f30c341848713903e0a74402469d84d625ec1378983061606540c1830d061e0c2415a82b703f607f477a8ef712f20b0c3fa87e30f4a20444048243048a069c764877f101e1a7430280ef07721c4c1cd843310193bde185830f1cc93bd64ca899b130617a42f985e10a7226642e9851d1de717044264ef18a9603d477782550d2603c4325873b020a0a8c2ae4eef853e0a740828e090ab93bb625e8dcc8c7b18f43334eeb81060872198c481007e0cc2774c02b020a3b9e6b081ca9dcb12046e94ee389160d02770c54f01f20f2a76fc1cd0aba1cc433446fd8dfa0f4a3b5c3b70ed53b76181859d0e313b6e34b86ae9db3187472845538c2a12c429c45518aa615422e2c59d0b893b5e21a83bc9dab098c07f4ed380560712768c4cb09c93b3e2ed85eb0a713b362b2811307a51b860d680af0dc210ca765c1b906313b1e010846f1d87017c6c3cd870395170e2fe85c29d7702dc05c80188593051c2ce82c89d6715a408a82849d4306ec159421b837602ec10d8eb287a3044c2b283d09cd3094c13a4e2788e20c8a159c2b30c32369232cc2e70cb136562198ec91a871a743894d038232006412d829490db0bbc72d43218106029a10dc1bb0562369418c83090436187417b80bb0bba09040f182ef0642177c2ec80830446114405380351a9e0832190c21b03760ac418c82ef017636942ee824103c20bdc17085d90bee0c24190820f01263ac40188ec710521f440d18d0310da38a4383869f1d85340e0d181491a0638a210dceb1017606ec1848e271b2a3acc1588e911b4a0c8418c85f70bba177c30c861d05c20bdc177821a8ec70a8475d421b8176393c107839b0436211c3da884f10221f640d48e6b0b3a051c3b1421b8176375c727820f00b20e6c113821b0446005c0458ea10332042c1eb8829083239a46a187a50f361e8c3d987b709ee0c0c0d185671cd616746c94e698352397421982a10e0e1fd43e588070d3e39a210dc0bb048207c40338e4f0436349c1f784ef033203f41394ec9854204442b382849d8f375c1ff808b1d8b055c00c4ec3904e1f44405859b02920b2a760c1a902693afe2b285889d7b044408987fc9d77044475a4eb98f6e13743d94eb787320eea75ac6031cbb06a472e4eb3847e17741588da49d630be46dd4eaf801a004c0534ead8616054c0cc4eab82a60b72754c50f018e0e5a74dc1151d353a9e0418ea589960882725c5a11c951e461ce83ab0f213a762878e9c9d4704d4329869a8dc30dfc370870c8b8738a46e885c28baf1a742eb4ea1833204a400981e11cb539262fe8e489d3f380c1204e9d818e090274dc56905053a666a38dd71c611b9632e86e49d230aac6d285db0bba3a4232cc1470b3a19640b34e97807a120c6ab4e9586061a7c31882c90216094c14a4e938c521c5a747c1df047a08ec2f58e8e9d23077c1208e8f831e0a5a718c0c71c613a3602c81d30936082a745c08f044139d61858e749d1337447144e87831203ba742c05307ae124c1a04e599cb20c8a741c6f90e0e10ca0a8c14f02a2349a740c09b1cff02746d34e67828e399a73ec059026939ee0a781510031399e1738e669b7706ec6dd4e798e021b7a73bc5730be913ee1a384fb06fd39d62d682db0aa315442fa4e73836a187418f4e718c521992737c5b105b939b63118d82833f067c73582e70ca939ae2fe84329cd3051c733c59d05953996265821e9cbf141405d853f1cbe03ba731c1af0c1610ca69bc4251a6d398630e853e9cbf07e46a9461f8c3e394272ec4331c3e04d2715c6071c5610c272dc23b048214241114e598cda1b0272bc06b036e393c72ac18f02810fe62d0834707f138de18a8e370269394e2d983fe9ca306e415d8da48cab051c0d187090caa025c0b34e4f80d606dc0744e4d82360a52132c5ad02aa099416f4e4386b62d123afc0b50c6117ee26e85fb0292166c1a385c51c860fe232cc5c50cb21d7a725c14d07f1392671584329c8f125c1a04e458b360fe2721c6ad0eb9390605d823e9a07340c0b34e33817638ca71fcd9d086517562ea84329c7b00c471dc085014d38e60b38d0308651ce635a87389c6f194c3594e35826e0662719c505047d38c6287823e9c5f1bcc35e4e2d86d23012715c5c51ba31d043844da386120c826cbc6bf0cbd1a0634086609b271c643834d8b836a36926b4c045008e06626abc62f0cbd35460dc8da49a2b05ec38e476b8a060e5a3b4c46d1c251d9e2fe8e288ecb141411e476385961a9e35387128ec310646b4475b861e37423acc0211b1510be301842e8eab11bc6b94753854235423a6c0231b951a2e261868a8e8f106c6d147378306355a388c61b1b2d1c160158d6a8e0700b46c94285860a0a12140c305050108ce18382328d6f0c0468a431586020c521fbc41b07ed0fe620d83f886ff107c1bf465d8d6e197235ac6b70d691a9e35b86a68d3b1adc34e417b8e22) (ReplayFast.packedGroup 6 0x340fc81f3132a252423689ab12a6225c482802302623ca445149ab88da3c5a4bcc57f0ab925264a688a7123611bc0108131039619ac31c805b0196033c05188de9243032c05148f580ea01dc4d28f0d14152396239853109d122b6095805a90e7008c1918dab00b91c860fb81f31292273c340c4711e2d136e29884b285fb1a7417e84da894b130c3408dc485fb23d44e481f1132a07bc17e8a05114e12943928639139e22b400f891a894b2654502848103de273c4e484a50b0a289a17ec1ef130a2654185830d061e28f44398023039e23944ea89a10e42120401f805d0196028c052806f0026005c04281ed13b2113c22a84570986099c4de836713c613b427482fd0a26273425182c30e3e19e410a48e5932a28f40f78873039e008c4c2830b061a0c3c45689ab1242017c03180390196033c0f688e508ae11ec0518017010a290c1338a2d0b0a270c2618dd30a963a4a490c131124122b62f085ef1146165c186830910ae25e2390c9d511b600fc390487383e221cc4f088ad1e4f374c789cf130e4927860f889e0947b07c4794802313c300b444848f59392286c0f888bb00463cac0f881ef0386278447a8995147a22ec01f805d01963c9c0524f2b83e222ec0118f298c761b041914f27917606440c18173126205044fd813106263bfa47ac8bb032206540c18931028223d40748efd8262033c3b6498586160c34187821f130a08724e4c9c9143611b453c49c988c6118451344db89b6272423284631299272650d847112d1136e34e899509b6272477e8a1b147a00bc79381f5117600fc0e5866b0c72017c02e8309056e204c186830f04861fc43f086050ea53c9e106830d061e01240f6844f08aa13b478ac5d104ed3c3e22a84e49e0f0adc2cb4efd8d3a272477e8f071e2e2722784c43507813c1e0e3869d132a281424086650c52128c33286290d3a26545028481094a19ac31c869d132a281418783090b0a273c0fa88a7004200fc02e824704921f9277ec69d13923c5c5134ee5889e396622a84e894e7356c09949c9929a27244b4485785420a8c42b4a3f8a26128a51bc4c916a527264ca89531392225c0fa8949146e1c9435f8323005a241251bcee50b0a25ca4e4c481007e1d3435c8625065e0de435d86290d8218ec011805d0946032c1d38513077e256a45fc45509d9228e01f805e90e7230c2c288a28e43033c02e44db9cb2265426d8a051436253451084810e42229c0108f088e432654502848103ea273c28e8585038e39c425044db9cb2265426d87211e2e254a390c72110e625b401789c9117e07d44f181cb0b0a19943148ee4939300bc77e832290e71c842a58f1710e6225c240836712ae3c344a284bd1e2a197a439c5f30bc217bc0fa85391292165c28e858510e51c861298a7289b7396426d8f1712d1136e4ca872112a628fc0178a370a92072c331866b0cd21afc398874d0abe22b426d87148e4327243908f1712d91c86240830b061a0c3c78b89610a921c840f6845508ae099c00b8225120a251401684bd1b2e0c8a390c30b061a0c3c01c8013002a0124133889708b21d3411286b90e42251272cc99514f239640248a271486230c4b98a7f00463c3a72cc30d061e07b423d8e59129a288478381c69e4b00fc098805e9cb326547938f251cb2254a793c96d1cb300bc72c8d909e4b0c3418781ed08f63c94482802d1e0b0c8c78286ba939326544df89c3128e2724792c02f1e1d3c86189881c94e73c8453988ba9e47020c1124a73932a28f401f8969005e29cc186830f0392198c33586250c72017406580cf06ce23d452880851e4607b400680a29e47115423d8b5306f20cba790ca730322062c024837306ce23d45288031010a03fc00c4f1f81c63c7621a83c49e370b0c4054f198c52128a456c995061a0c3c23d848103da01244564f17805e234a78ac0231e271afc1914efd80423bf2788c66d03913c3e6c884811e0d3c36185830f1e17135404782249e130724783c6651e0b18a4780c51d09453bf63608ef98cda364252bc0211b211c8624086250e2a1c8426184bd06f20d6c52b4ef59ce2128a4f0c96903de27824cdc41f016a05ea4ccc62f0cd51e463c8886307421e4a4cac30d061e264624b805503d9261622a8983802607b24bfc4c91b4125ee036890b8026028234ec69d121525061c18d4c91a739640e6432b89020caa42ac04b06811a76469869d128200ac4c286630cd619a4078864b0e62041c0828ef5133621540d08ef90abe157417485ff0546260c18a897f0d6209a434c897b1d9209524c7c17305fd261634e8ed31281215634e894110aa2654232890b0056073433586bf064626124c6c15f1df9215634e894110aa11bc4cd485590aa266a469c0f71321215634e8941121600ac0e686690e6219ac325866301e2234c42a897b01ea152c12a855f0d3a2504015849b0aba04142fc875290ab1a744a0890b0056073433487310cd6192c24d830b061a0c241348ef9130626446b68dc30abe15742df82e70ea62152469c69d1282242c01581cd0cd21cc477c855f0b6e263478088d2931b3c144cc8473130a0dbc1b4898f131a14c426484e49e0b0dcc4c24f018d3a242c77c8277128200ac0e686690e620c2c18481730abe3bf62db82fe9df315244c84d498e56137a44dc3b701dd1a766a481ff0d3a))) (q (ReplayFast.packedGroup 6 0xfba491c92706d2247a486c425084e120c240890d1c0a248a372c6e506fd2956212842709061204523c9891c0a282250fc425084e267c7028a46926b11946ba48f98846109c6d4432f8086121419748bd8a9238246b640b3943e29f42368935025610842128a6b0a9202cc50f88f9117a29f4011846d1c2123e650f8a7714aa0d84530842708420da447c8f4581c60ef27a1c6f30c553d062cb83ee9e7f06a43018e291e7b37dc2c54f3b884635b479cc55f12f3057c4bc4db1809636c279bc425084e391a79ac62d0d7924d653e8935143e11b470d8a6a917f113c45f4f338846109c04784d506bd25e62db8414816725e41f740b1816202cc3114f038e96162a77fc57f07dd3826704855e9ddf15246ab4a778846109c6d48ee711f20dcc53b48e78452076a391c7310e4523564738e0511a93b9e21184271ce313241ab4e4780960cf26dac5b302ba0b722a6c54d0b3a095a6c0c5891bee38a215fc1b9057e36926b1c0551c8d28f617a8de0940b183c6c049ff855a0a5a4fdc0f50a9604144fbcdb504ad279e02181da93bb358c71249d98ba227324eac1651ad9273626584ec9387132c27449b78aee116a4dac165128d26ce264835a935b13541ae49a39ce2072209ec435077504e609e81390331268624e8558931f120c01e81da931b120401f832e92e7290c0b287430c9635b24a4c9490391189e69a862692db1bdc336870492d31bdc326810492c311442278383067e004c1ad495783b6093c339c6890ce5252669a86649237095c38182e70abd1ee63dc868112352376302831511ba162248dc7b901e626fc48d827501ea289c2a58948920324044d24949805611bc4a4494b84521f824a4c1cb06160c2433586690c961cc4083898d0abd251e7738106922f03e448b494588e200bc0e649178a9e0f32489c2290d1524164cd871c8013002412b490184520bf2478c4c909d9237635a87508f7303cc3dc8274919f1cc4396469584ae1a5433046a981e21aa23dcc0f3129a251c1858309120a25cc07a802d0a96233c3a1864b020e057c3dc82fe919f11b4016830b0612157c2db82ff02be37c2464c6bd06451ee64b9854b09af11b401685b71c22157a079ca3d0f7225cc51e87b9119e03cc77d894481e728f43dc89610a923cd4467894d11922414185830d04ce00440798017005a135c46e896d12fe0fc41e686f70c9a23c246eca3d0f7225842a48f35119e2534464890506160c34133801101e6005c480855f0b6e0c2452188dc89af25842a489010aba15fc2af820f05fa17a42f9818b12ae0ffc2618917089a244c23d848309ae0d844b484db12b5245e4ab85b7005a1924083815f082a10d41b0895a92270bf4226847b09060d9c22d896908e625b2480c02d0e86192c478c10711db057c05348c992c2152422c89c3128a23244b688f11202157c39d86ed079a0fc46d0895700fa130c476490188b2114c2db84ec91f7188c32248ed8cf2270c4a288ed05f9232646488f192922412476c2290425232622c89610a9223243a1855f0b6e23b2464c549119123b618583090b8223764c7894a91931bd41e683f106ce36844ab47b98f723cd417e826d04d623ec46489cf1226277446d89cd0a9203dc77d8a4313421cec25e86ed0e2a0f2c23d8485079e27541b683670676276c1c189d8919323ec13687b91e6a232446f89eb1df628144d248c991ba232448b8efb140a243a46ec5e109b217a42e988f1120203dc2a48183031623740ba8a430e761bb41e683f106da105421a88ec92030c2477d8901134617041898820920303dc2a4802d05fa0c3c184822912023bbc3f24901861a0c3c3f048f191e227dc77d8a05136523ee135826d1202280c4f38efb140a26e2429c1311be51ee651e8f331e6e1ee447d826b13c609b44ff8efb140a26da3dccf350f72214c13588da91af34bc0ed485384da237477b8a0511ad1ee677b830b0bc217bc184826d04d61ee448789b31342268c01680f710a635b40828131113e07fc2cb89b50b0a37aa429c0f70a92191432586ed0e860f342ae855f07e216142db897f136a13ac4d6853106c226ba3dcc2fd06160c3c18487b9139a08a43f287e305ca0b8c3f984130f911ee6502891713ee00b42a480f7122e0bf40c88183061a0c3c1148853028222940988eff1dde1ee2429c5e1061a17bc187830903fe165c4fd858510a63c0c4284f3794423bdc4d2826d04d627ac50289ce9e6b28f417e830f06123cd42368467129a2884136826b1dee27ac4e789e113493cd651e8a2708d23cce17e830f061225cc53f826d04d63bdc50189e713c226e251eca3d08e211bc5134f31802e00440514f2f806201b4796c013014525ee018897a9e5700f47614f2982e60292791c017014d36ae22c84530ba213b251ecf17147935ce01e887289b711cc26d4a3d947a237a521c5491ae528f617e830f1df62694516c2290fcd281617e830f0612278611483130fc91d167888744939308a412649c386160c3c79149ab80ba26ac0ed49bd8b0a15724d5c2470945254e00b82668f77148c25147218902128a34ec24704921eea17ec69d0e420bf244bc45904491c8644b8721061a0c3c24681ed007207e40f98953129a229c48d80210262017c4cac6350cca07124a9c68103e625ca4a4c0f712c1225e390830d061e12340f680130072) (q (ReplayFast.packedGroup 6 0x74c2c581778e921d4434b86b5050a05dc18a427f9846148460e8c250a96147c4b58967053611742788aab00b207d46bb8bdd1822010c242827f102609140d381db1abe12e633b86c91b1d09fe28f881f100a09140d3831504fe076c35787191a6a12e438b4aab9846148460e851f1556081c09781d31f5a1d4c3fb8e3f086a20027d6c521103e38fc21a884685a30b440458e5a9f570a6c28e8523183e204c15a87a91f4a3ea621a88289f4f19547144f03862a3c0c3584fa5834e38fa7d1c1af1f153e86041823a9f3f06cc0de87d49c4338842194f9d8f4e09243b64739835e38fa293c5270e720c527cdc41301493e1e7c38f99831e03a27cbc0ef017a14426cece011b3a1ada71fc60b1c7e1ada6eecddd00b93e5640982450fcd3e4e0dd8da49f23207c6c9c2490f1516862d08d929f1f091c3f34f8d8f16091c3f84aef96ba033c5774f819f02091c12287809f031f94124877a9ecb3e047b24f8b9e7a10ca7c4c12703be0a5a7c3c451089e17cc7af80e913ae02ec2884f85819e1e0a7c1c5670b153e062f285dd0ba63df27bfc04b1bb53df641584dd105d3d967b281d104ed3dee3008f7c9ecb20ac7b281d10562204c1248c2303ee2f7c1008aad007a3dea7bec5670e67149c2c5874b0e653dee6058aad08ba21ca7bcc0bb04751cd638687350a4d3dde3c48f7584861fba59dcb3b06ce2ce27b9c0bb1ee306cc0774f6f9eda300c1b58b109edb0dcc1b38b129ed70db41b88b109ed30da459f4f678106028a7b2c1d1093611e247dc8fb020d3d8e009806c9ec3148c4154f5f82fa06240744f5d99fa342c1b48b649eb70b747558159014d3c5e011803d131e3c5c02e4f5981c600c40514f57836605d27aac38516a53d4e025833e9ea303c412b4f4f8b3a175a7a6c54b01ea095a7a4cd2f131d35de1c48d769e8b09ac16d4f3b81763c960d980e89a7f03d469f49ab807a1ae436086bb1a5e18ec31489aa943f008450f49dd804e2772429c46310a526f623089bc9e0300bc7a749b5804e26d24b9c46712e53bd622f8f008dc30e943704a0588c638724eac30b1409266e01289d489f70c1c4cd43f9816a13ea0a6c14d07f110be20c842e9483180c3a94123824629024ffc11b13fd0b2617382c8932f068c735471186121c4235bc60b0d6d1dae05e876a9117222c4cb4e8385620bfa72bc17d031203b2709c17304ed381603a84bd042536c672d821c9b0f121c24485f48507159c1414d61810601fc11f4a6b8bd617942aa8df894ab123c19f4a47809e0662520c1e5052d02e60d980b9033128ee1248812946b120c0ed4a1f9b0e016a4ebc427017a06624e2c1a70265268e26a808f08160d724cfc50708b5264e05783a709ee0e024c5c08d07fa0d724c4c08304450afe30c82be930306f41dc80ec92fb06c472b806b013a026c4a3c11702810f4630181a91d060f424a1c02b128d24e621084271e891be637c87489117126c48c89890936222c23183230d7a1cc4360864d1326267c2a484211e75222e016802f0e46250a37ec6c90cd51afe00f8f248b07160c231890c8b07243444589d709361afc4be8723127228ec37e85831be6222c4eb849b0d7e25f4391813104d6260237ec74d0d721bb407888531be604b437e497d884a109c53546bf9116275c01084650392222c4eb866b0d7e1d34486495582560fba486c425084e291a37ec54f04aa0f2c75985690df923566b08f4891173cdc4868a3511161154211842712aa038c46a835714620da450449559e6e243451a8421084e0ef2486cf3713162434291847f08ca3bd40e3493981ee28ea486c1f112a9222e6d88a091b62222c46a836906e628c47738a40911736c42108423084e36a451883611e8a28d2443c46513461eea2c1c425084e25f223fca550902120c50f8f4d005a3d3c49c84810906243423f847d0886112c23d8425084e384c2c188870676262a443c02d06461af4398855f1c26221c2128417084e3814445871b0d3227c413589c493e300b419186b901e203d412a8ec91be5222e21384251c0a16ec13789f0910f1094213888b1c0a221a7a7c44311a53d3624d89189e9300ac082497d938a38144be4a3b884a109c4c98e05147524362ef85ed0936165c4868f41884210946f383ee921b177c21084250bda126c7a084811e6e28ec4868f4901ee120c4c0812b020a192c3a18a1f0886112c4de4f49805a29524ebc425084e22bc702889c9303109421389d71c0a260246ac425084e235278bcd2f0c6529de22c845309d924e6212842714ed249e0418220923302cc391890908ca3c5c48f47bb88ca1eea488c361124d233674984a28e47233405985e7031a1c8c7a6893908ee09bc13581fb05b6225448f8427084636a4493893f1232118448685e70bda1d342aa86b91e921c5426189109e9b247c21388cd084636a41b38926923315244974723816623342ef85ed0b2e108c2138da9124e1c8c49c8367123d1c8e49f89150b0a11844868035123224bc2a4841309d6144c2ae8723094124662f385df084206140c68423082a029c2e8808312320c7416e8dee9247065c0c280ee919b248c46640f981f2153c34a492392463b9c49c8373123d3d2e2e884149e9317c40cb84cb043e35540f182409e8f0dec1974a7d8996088a53bc483090229ae4a18e0512a929862108425027e) (ReplayFast.packedGroup 6 0x17740dc8e510bd606fc24d84af070a148428f807300b208040fc8da31b4a05fc14b83a70a1e3e344a585671eda091c3b682a1154d0e9e2ee8da503020c6c00783a680e706fc1c281b903862a8428f8451089e1444257849b0bba3944158820303a6077c0394385837e17740dc8e51070a08040fc800f154217746d2818106360e9e228844f10da14421c2c1b9070a0ac41e14385870a2bbc0698782870b2a4c7c582d181ae1e0a0dfc5dd03723944228845d074e003c292851d037e35d4331867905a20efc287838506d6088462f8e05045231040fa83c39b460f12168c51d0a420dcc67641bf8a3a14845ad81bf070a2d541b38b48837f35dc5a785dd1ca2114422e844f0be617c428883c3044e36fc6d181bf03ea2c741688043090a35a40ed806d1a5e006c6c14525837214945b0878312ce034c2878d0d078616061588da28a4b17740dc8e51074e003c4b3850f0a460efc2288e42874f06e418881c308ba081c1d385210a3a2a4433186670cf21a242928967044e08dc1258e05019e2ad2292c58116b50e9e0e1820703a606e410682bd055617747288f8f0a4614941d38af516c2143c0678f649f1f1604577caef0f053e2e2c08b5c91af235c3314015802a01b2548c1c91aea00845484f7b902a09243c24f639ec63b6a7b6c7a10ec61fb27b5c7a91d921fe27b2c94b1f1a1d4c3b64f638bba3c2671580a4874f208c1d387829a933524333494999463c2401789489a5734ac06c4f09986232ac4f3c48513cd3b6e0dc882a9c7f1fdc124877c83d710d4669414f8be617c408c8ead0332396c0a781eb003138de2f285dd0ba538ae17b8e0a9abf0cfc061823a8973121402184b903b534ce1e783ee9a4b0f6c1f74cb382aa349a166c2cd04e530966978a34984718145f94c1d83a20832608cd25196a14746594bf7836e2dca5f9c1a71c6d2fc60218a3497db02140514b1998162c641b48c1897d73dac605836f16312f9e05f8fa08cdf120c4c7866f09451b2630281a70d91233624188cc85a30624168823a97c7014c1eb834097bf14746774bdd8a1e0eea5ecc0bb0a1e2dd60d98b73877603ba5b4c2ef1f4e203a5b3c5670222345258bc603035210ca485c00d12152c3e14d82b7054a0ad442588030f6618142b381a7062a1ac434c874b1d92074c103849b0b1501c6038882a955b0e747d24aab82223972553c76d0f0e06a47c54aa39a66076a339c1db0b8719cc125407380e61ea22c0c9670a1e0efa0bbc5810a4205da2c0cc230a46307a293c08102d2029a0dcca3b0f0505de28e8c1c80e307447b282e108a217742f5807102ee0bbc17c82f71b4636947c9819b02fe06040dc810d08f2149c02c81f9052e160429085c3001e396c7c6894b05421db412387a092971f84123877c801f003c7b145c397ea2f641e1850f1f1a087c5f182290f421fb43b187e08b032fdc5ef85c30a1e087c2c08be704521e822e1cd1b0786307a2c0cf8d043e0a844a58be68a4f13c429385210a3e2a8c55387a50f6e1e6c3d887b50606167420c89970b861c1c2c08718954f14841e28aa702622dca551cbf507862a8628789679f1e1e0a293c82f0f06202c29388288d6b1db43d287b70f62149e2ce8e2a82ef01c40e88f650a4e09fc0bb46719f0201ac3d382450f4105de7b282e103a201c4086847902ee080c2c3c82d1026091414f85870fcd05de5fb8bf10a422fd435a851f17e2080c41681770a422fd4228844f0ce105de0e9849b0b0e159c2c581771025149e23c810d05c2149c0868717905a0a8c409452797ee2fc42908bf50a4e1ad635a8451089e14447c0838501c63db235acbf70a422fd428786b501c60dcc58746b597ee14847848bf48a4f2fdc2908bf50936080c0e985270d691b267648edb0629149e28f87530a4d1ad6101852117ea2fc4228844f0b0e19c6288838506ce2fca2c3c1df0ff1149e40f81a71f5909fe51d87a900d61e0a13ec81f048a0a743f881df1009095614f87a283af3e4403587b4821f09143f8410d8bba17ac257859680e30ac40384073905a1d4c3fc40719eca09a414d81d105c2114422e84f11f5601c42ca820103ee0a9415a80730a42147c08687b51f3a1e9c3d18301048a159c3d0850f1ef21eac20f810f062a3e2c35886af0f621d2c38c81bd0b0e3e1c2dc898905ea1eda087c451033606847c3879b05e62622086c4f108ba0b8414d82691f5601c42ca80730a3e075c5bc8b6916ce152c4098245034e0c543588651138a043408741d789e21174170829b04d23eac038859500e6147c290827d155e2a8c55080f50a9609fc12281a7062a1ac43288135021f044408782550ce2075a13fcaa7103e1fdc3b18435103509f628f852105c201c42ca8fab053611440978813048a092418a8e3f0d621d2c13e858b0ace1f843be88011ef206f47c3898909ba0bd4403427d9f221fc44238fad1b5d04060de8451089e36bc7cb407398162ddc5f68aad17be00b407a803d020201cc7ce81050196191c31a805a80e704bc039410181ae21ca039c0730c12149a039c81f1ef61fda038c2e11f5609a414d84f112ce308c4b58b7517d6148428f80f5183a0adc15282b504fe1ed47ce87a70f4609143d0850f0f561ad40fa8d7701c62f746088b17008609f4242802503b619dc325862f02020dac039807103421b9235ac567040e)))) (q (q (ReplayFast.packedGroup 6 0x208a5b0c6870cc902b63c18071015a090c2eb40ad815a204a5a7ce930e412cce3f282a31f4a0b8471b4b1d8fe2043615b810c94e70b846ce47e9902a090c3f447418f42090c3d34711903612ae12187ec815b01c405684ab0c86140c384c785073a1e1a321c2b10e2118265398588895701c42558609015a12b42818505089e17742f5876d0f0a107c05a878b03a203e41588205041a1de418d8da30092067417082ef05f21e1c0f68af50efe1e3438381470b3a3a52304c0ad00e214143bd40ad80e212b42818505089e17742f5860903a203e425582b10636368c6d2820d040a0b8417782f9033605fc02481ed052a094c05683a187560e8441a40ad80b202b43218b0f00b202b428187090e1a1d0432080d9077a14ec26c80970fb61f342e285f90fb12c3e57a884f132e1f62321c7d51092203404b82c901b2190c3524af58c0610ca35ac0970fa1182603885d78a0a1f9a255c4ab0bad03e617b8e7280e3177407c8e5100e218243d9407181f21774728860901f201c426c85dd0e360ac418d8da305c20bbc17c86b4959f2f9c72d4697908e0a84400464f80b2081a304c609025603e4038847708e6114c2ee864f0d2e0c6c1068205009201b400882ef04ce09ca34bc2b101f1193e03880f90bba0aac18d82f909d5182603880f91d6213aa2ebc5dd0bd60af42cb459f8bba1c6a260c1110c021d8c76085230ca61d3c7c143f7860a15a42eb8eb281f303e441542399afa04d20ebc84d0fae053e1748d9c820306a426040f98372053c080807108e6114422785dd0bd6019c57a851109d63c1c409806b08ee11cc0eb827f10460e7c20f81a7105a1824180805909b211742788acf0ff204442b38c23026a08e4327849d0d2e1bfc38c840308220a0c41387d1058a0d1c0a4859f01f20fda57ac1bd0be602f41da80ed00e6029c577c41109d52b3e23b8473155b077c1528204829f06e414c814f17ba3e5214cc3a91051053e03884730bba17ac783814f1059075e14d81d70409053e08080711026053c14c84ea829f01ac7ca80bb00ca17cc0a78f9f0faa03b474083ee829f02ec033805904fe1f443b181b30ff203b40ef8be7029d0a667ca850f104620a402c85eb04fe1c5c556876305c61fe440581df05311cce12c8a3c8533096451e818705311b6e08882828db3180c1e1c1a91b290dde30384328473180439941019056040411c82490f0508e60808a3b0f0104064a4807106ee08e421a8100847311dc239820d056e2074422860b08ee11cc103823903be08dc0e9820d0536143c26c85e510960f0c1cd84eb159e3e1c15a80930db21eca1e1c81d01de05f40d98b0f0fae0b8417182dd101d0dde4a4807108ee11cc10381df03a6083428783c315de06f47c3882309d60ddc15b882c86ef024c1cd84d9056a3dac34d86db08060ddc1a3882695df0f0c5ee89488db3069c219870b0e121a6436c8ec90ff60ddc1a384070ffd2b3e0be81b703662bbc56788470fb21ce41708dd91bd52bbe3d8879b0e720b841718dd90f492b3e0d9817d03362b3c7cf88011d921a5c357831505c20b8c6ec880c959f1ce421982e10e16376434c8ec90f960b8c3fa4ac990361e9c0d48ac8878701c423b8473041a0adc4a4807108ee11cc103823901de066c70a810103be074c1e14acb85d2201a564c7a710361fdc40a881f0c0e0e8c6ca43c3902620a43d487f9078620b43048d94956b3e043c489e59eea20724a4cf9510551cd63d387a1048a1eca38dc2b11f2519c66ee87208b0f03ec13945258ace0a842c544c18c0e1cd421941bf88661c2c38386990dba0e040df88368727182c72e407180e220aa13ec0fd033101ce05e827c80e3149403980710726091430487e70a1e208c2c38829074613022c3c3e70a1e208c20f806b0f520a6c02c882d054a1fe42b38111034e0c042788bf3026a0b8432786531c6e1c643a7882f0b761622260c06b0f520a6c02c84c1105a0abc55587f8898301ac3d480590ec60a943fc43938a3e01c2163c56702223572038c10d0bba01cc7c9852500d601c40e184f1129208140e985870f52204c4168c11034e0c04122860901c61f9c1c9823703be14743fc8f6b13ca2cd462885670d2e1a6449a86af0e36198c18a84c1058e19e46e6439388a2117465c8b331aea198c33c8e0506d6313c65782371d1509f6040808513ae2f8c1c941d784fa19c40eb81df04a925262ee80731f261494035807108ba113c0fc87a910261c5c12287e70a1e3de47a98823156a0e7c4a44ab581c635345434a9187461d8a543cd23166a2cac1b38b2c8a4b20ac548839b0a4a01cc06580710386114422e85dd1f260834101849b095e074c4098587105a091430487e70a1e077c3fc8ab515922b3c1b98367150e2d4c5654ab58042072433586390ea6018a553c2450fd92a46039807103861774075810107862a447c9820d040612bc553427d854609f2553c4511026161c1228cb519461f9c287836716a632b21e1c8290746208c28780bd0fce03bc12283c295431214199452580e62a4455085250fcd2a86287813c9523040414d85e50bba20a428f82450fce02ec5ec8e150fa21ea47d282e105d2252e2e9882e8a4b091428fc2b110250f0e0dd8812877f008452b803f1b110e9e38f8d2f13cd0e16093829680e701c47b18073105506fe76487fa80e7) (q (ReplayFast.packedGroup 6 0x36940da817f0336180c1d180710c0e140c33982a10c661f2c3fd85bb074a1b843fa46338c0618cc30346e18caa2bd2339c3a30c06177418d8da5033606d4303850302fe01c42f586730fa637e41d28af50e161d2c33a82950f9519ce1d186030bba0c6c6d2819b036a181c170817f00e238a438586510e9618cc2dd8673022219d406b8ec08ceb180c60e46738caa1fd2319c5eb052a37e2303c2e116d21f5a2ddc5dd05de15a40be831e8ad3179416d82611bf11426243820a897f17941798eab0a1205d21d1c3a3097d15363f082450fed0e8e2ee871b0745147e26284e68a1b054c179825905b51426267892687a717942ee83d2890f121c25944bf82023e521f9c2450f910f4e2e983d1898a13a21d1c10112cd0df6285899e865306bc305829f086618b438542bd84c20b6a080c1010a0a20aa0dccccd1ed23312080c1b90202143c206840f105e204c3e882e908020af2193cd5b13890af64118b1d0fa106e610d81010b0206e208ac2a503be045213fc5e50bd61552080c101105106fe1378f44822b09741494101822a04040dc80bb0a0a143c3d4827f17ed050e2ee85eb1e0d040608a8143037e0abc03883a902010abe409829d0ff10406284850d0bca177427885eb10261ce422d82e1056e09c42cb82610936202c08082e509b2252a0dfc0710bd6077c15782bd0525050e30381150a1e0c9c1fa81430a460e8c40a88370ff63e0c3a7870f1c01050e1f983271d7a04541fa81a90c0e1064284850d0a1e01c427883771c421c2c38386990286207c41e880508b60c0412487390ad23a6c2a181bf0e3203d41628f510c65050e1f981a906ee1c2c3a583271d7a181c08a83f51cba1424286850f044e01c42788329019606fc1be863306021ce469781430786263c7c1414383521fec3fe814308b50ca60d483770e161d2c34c86fb0e0e181c1fa8e21083238fc19483050786159c7c1828307a23afc1e98719093e2fc407a85490cea1cc4348854d0abd0fce19383f30c0e141428680710ff20ea4259882d07861d8c0e9805904150fd642b871286533e4471f82a106510fce1e783270352181c08a850f044e13c414d832901961fe41d4882d02220f0c3b1856715ea388401e870b003e1d2c02e858b184a18ca1bec12b0c0e092c3fb8ac90d0a13047a48f82865306a430384191f223dec71f856715220e8c182811106ee0f0c710870b0e0e12e401e801f0e961b7438c899306fa01747c185890a8e12fc319849f093a1c52193c1a90c0e0454284850d0a1e01c427885eb03be204c4118717075228ec41683010b36116c2a183270b762092193c2a507090af612e8dce8287150c2dd41158532147c08a88290c0e1c4420c82b3033610cc38387f90bba0af418d84f105f20bbc412882f101615a476e41159052147c28782990e2217747288311044e13c420c8607022a20f43da8837100a044c0d483050ad210cc38587070df61a6438c83d306520c9c0a1878b0ce63e4c14d8eb2828710642f284f1015e1b84318834507ea050c1ff8842822b086c08a41bf83523af472e8e21003e017401d803f007a06fa08ac6070a3e143c14c87110bba39441f984190bca13c43d587a30eda1eb418281150ace06b405784330dc21c1c1a287190c620fd40a183ff0f5d0fce303851f0a1e0a6438885dd035210cc385874b05620c6c6d2817d18be06a4219870f0832179427887fb0ffa1df41e885650dc20d141ff87ff07e61c7418182ef0fe91c461558e9103be1cda28fc50f0bba14342f5851f05660af40bf818106360f6c19f801303c221b228fc82d053220a43a385eb0e22177472883110a1e1ea428f8601035210cc38587070e961b745ee82b118bf0a8460ec3c30ec63a347c14bdd8efa264c3fd47478e8e20a2599c2b105f20c6a3a3c3cf044e12e430085eb0e22177472887a907861fe228fc51f1f251c461558f888c6f05ac053429584ba0a52316c5e50bd61a6438845bb95ea1c2c3a58707083215943a38ebf0b161c6431b84610b7618b258ec82f0bf6209a3a3c1a915ea1c2c37d86510aca044c1e98eb502660ca400f805c8e233a6c12985548e0315942c546df829a204a2eac78b04861fc2215c7110f0d05362ea87e6815b17f42154071815a01c40a684ad00d6175e15a8c1c829b053403888130bae17561218782819303240cc414d815a04362ee8e50815b02b408680710a0614143db87a10f5610343d887c5080e104c3d7879b07f20d1c0d186df0dba1c0438385d50e8d02b603880ad18be138c256853b07720e6c5ee85030a0a17942ee8b1d1026174c1708407029a20d42cd8b33106d05361708cb905ea053265cc1a70c16166c2198b330e0e32e44214b338bca17742f585970ba60a6c5394b1d8fda2ccc58e4d15810e088265cc6dd07f1053641a880d107e053473c83f898bf043441747c5873a1f1242dc39d10b5314674485c48b370a8c7d2410d821a166c4164c4f924e088404380e897cf17f472e459b80e2140c2828bdd17ce13c440987a90fce208c18081a7083e02d42fc83dd0802103c41288270fa2044c2b2859b029234525f3cbdd00e202b4281850508a217945ec8be698830ba43ea4be78afe204c3d488290e2e3e9417082e505d2202c3e8815303663aac16d89270442021c12c80e90ff201643b14bdd8b3e02b25ecc829073a) (ReplayFast.packedGroup 6 0x1eae01f803d187d1e7e1ce8858899f1e1440941a18342133a3ceceaf1ebd1e261fa87a68f0b1f44171880a8eff073c00c425587ea09543da458985ea0b720a2c2a10289133e2c484ce8ec31d843eb477b9a3221ba38bc7170f511de6137820a8eeb074427442818ace0a023b7c47309d11d5e3ab87d48ec30b8c407475785c62032339cdfb0ce637820d0c589034e06843cf46a7932e1a9c733475382ae0ffa341c4850d051d3e1b48cac8e8f06b404b8e388e6f2cbc0678acc8e27010c0ee46fb81ae3a8a141c2831ccd194e08887531f06074c3a78653040d09f613e80188b3f17cc2f8859f1c3207b2219cd2b086502d630180b4866f159c19b46e1809e0f6a36ec11b0b3d181e2b3829f0c0d194e3298e7c8d6f010c55046af806201b219bc6051f45015e19b80568d3b1abc34e8771048a1dba357c7c30eea090c3de46a98a46290234fc1a10c0d1a0e02189568cb7054c0ba427d8be617c407d827c8c6f05646594633837a02f41da80ec84670c0c119463199a61474668462d86d22f0a304c6030c0a2182303c6051e0516ee2408ef48b4300846c481c48b3f01441d14589835e068c0d4879c8ad3275c1dd450d891e0cea27fc17f1f3113ee6e4820a89e305fc2dd44cf8f8206743ee44bf90be0ea442e43a38be617942f885dd074512e6266835a87f302f41dd43d3810201fc0cc404f809e0cfa1e1c0810c6d0e962678220874737940f64381810201fc09d8198865305f4743430189fe13b2176c85b10b90b262fc8e28852b05fc1d242838eae1712119c4190b4237d2117c2b10635075e267821e83ab14141e8414384d209b4106410185420e0205acaf50aca3cf2057c0af03ae12c40a140af905a02bc1f48071015e075c1f080b5020201ac0db814d1052209440985030ff237e45ec8328820302d4080414d82360ab40a0410d8fc2090c3be40b5821a02be3d4882d015e103c05780b50e2e17942f581d7081a0f743e8819d102607542aa825304c2097475e882f0c0a0ba418a86b10d5e1a6434f828305921fd2080c813020205320ebc3a31055075628084ff00e2116a0a2c1110ace182205ac581015f1ea441684b90746040403880af028a211440d87ed016a104c3ea40b58a0620d405a81a705460c0437d88010222140c41a841f080e20fc0a4865b0d320a0c1298a6a828b02bc209814482c31aa41764145835202bc25c83a300e205841fa81d703aa140c6fc81450f961f4c088839d0c0d05162a185030c0606a42db8101028a0b8c2038e290e161c1c32886990e961b7411781110ace3e0c09982830b12118407a82571a72157a117c7e10ff61ffc1ce83f883ab0c040d484190746040403887ef0fae200c08883d305c20bd435b86c9101e1abc11781470c61058603885e50bd6204c37082a300e229cc1e941458b3e166a057c4b90746040403884f10bd602bc422881b1092140c30282a3034e37e441a841f028a15a440682e5062a1abc76e85670aca200441d82a5024e0a520a2c41f0a86206c0d382a30c0a0c0442487ed09e21f5417483150d621acc35786990e961a0c0b088010222159c364828309f63b7438c81d5028a166434a85570b11058605a85e509e217ac152825d052a0a4c085818703a613ec1198147041e0b7c40640af89720e8c03880af0546215c37d881c815f12e4057850d02c220bc1d1810103660f0c3a3850300e2075c6fc8d9d05ca1fd45ec862c8787054c25f41d78c0606a41e1881c82c3143425c83a3020201c40eb85030c66201c41087db0fe620e41828111016a0582319c603083213c43198301029e1f2c08885671bf229ac129826105063d3c3e646338c0606a41e1c6330785143625c83a30bca1cdc28687130e8f2074426880f0e830b946ce473789720e8c38981d682c32f640b041d783ae2072384c2e50fe915a60a982f30ad119d60a787ca8ce7056411045bb831e03ba2cfc50317b112e62cf80ae87871c2c71443a5831e03b2057c3a3020201c42dd842b0caa19cc25c80af0f121e0428182a30df61df4384838183522bd46fb8674815f04042dd86550ce612e421581a9074601c427889e50a061fa405783a515ea1c2c383874b0dba0e0439b83f5078619d412187f68e6f04041d189e50e2701c437dc5eb0bca1b866fc825d0aa919ce3a0876c8cab175440f44b9853604042dd842b074601c425c87890a0637e4152877d0e1218b608881a90c0f2bd438586990c0d058630181a908322bd439c8e210e0e058431844b9820216ec21581a905360e8c03884f113ca140c3f480af074a2bd438587070dba0e0415283c3048618ca1e1c1a915ea1c2c30187e11bf20f0c31684b88c671a643fb8df90222181e141825304fd16ee1d180710bba181c425878b108e140c0d68837074a0ac46d2831b036a0b843ec85bb05f2204432a8b0e8c0f0e8c08080710bba13c42f58607108a1e1c3f687b10a0606941838df9106a107c1588da5063605fc0da87d50b760be44068849028e17e42ce8295100204442b389048c0f0e8c03885dd0c060ac46d2831b033606d417086070f661db43cd85030b761eac3d283a50caa10ca303c2b10bba0c6c1708da5036a066c30184190746040403885eb0c0e1e243bd87790a060c1c2dd82f90f0a1dfc3c680b5028e167471487610e0e044474a877c8c0f0ac42ee831b05c2))) (q (q (ReplayFast.packedGroup 6 0x6620e5c93d013e0d0c6d086c706de11b424388ca813f0f7428080d30686027c1fd83e107be101c1c085730a6e221420b836d126e072c6b74537813e24f429b846d090d15ce49e85370296027c2368933090f00b44b743818296034c1cd84e5070212cc24381cb0ae514de1ef83e10a02027c1fd83430296034c1cd8a69039614dc25984870ae7122c2b94537911a14dc29788868d8f0dbc479450181a6052c1a1809f07f6105c5a9836d06de23f447b8883039635bc20384e4813f107c20c83dd10c60f74203834301a61064438809f10de139426e8a2283971224280409f927a0fec1ee8a15183a1bb439d86f70cda2474444814b143a10241ef83e10686034c20b839b0a0614dc2ed852f14460dc44b388e113da15cc24583d7013e22a400f845b0aaa072c136894e8ae72c7469245378a06105c6c385f50a0315cc22d434386860d441ee841f0832218a1d8c41b083220fa1a1c41b08320f74435414b927a106c20b84190736126c0a5851b06da1404444836306e228344708a1507620d0c1ea853709a213342fa84370f220d44435453787ae222420b8b531b420e3c1fe819902de02921a1ca0d09b2107420c83431b42100429d887c8687107c20e841908aa133429b8351068621d4202890a8a6f106c20e841910f214dc43d43b18a36032c20f8419183a1bbc37383b08a03052c1b68a07029624f41b6832b0d8e1bcc60e8a148987106c20e88668297052c261893d08c229b44b7802d126d130e49e846101a60e6c1b78361098614042308a4f12de00b44924501899225fc20384ec898723a426484e909da16dc2e384c308b6150c4798c1d0abe1bd43a144c38c1e220c20b85010bea124c2bb84c3072e0224203835c8987107c20e841906ae100c43a4395883e106c03e84c3069d071e20e84191075052e511849b01a60e6c0a588e1038e0e54274861b0d9f02bc29f4395883e106c25a8455098a13242658a0d134e01f41a786cf0d1a0cac503839508bb10144134395814a3abc1ca833e838f106441441578ae626da0a5c0d308361064413882906ca2834264840309d9034e49e841f083222040698a2306e2238450a8c1d0dde1bb4373873b120e14841d840d388e6287423b894f02ae238420f84190a4624d4069814a82af11dc4a786eb115211cc50e845d038e198c312832b02ae281a375c0d708e6287423b894f14ae19ac375841f0832148c1d849078196285461280a48a6f10dc29b4881910224f422e896312de00b41b6890708ee24da4b1c881110e11dc4b1488786da29b2440c881005e3c044434881927a11741b6888112d625be1918e2f183925ae536847314d12206017888108e611d44b74881805e25ac23b838186da29d20abc44f10aa0f847a9804b1112055c35780bd013606cc73f41578062113c42a8f5300962f8c44484510836105c20c839b013e0e0405e80e113ae34f41e985030a4600640ab83dd11010e0601880a1070225ea4ebc0e113ad027e0188da1071e02141fe809f033130960b9896713d930762a4841b083a0f1a548c085003124f649e841b083a28a4016836f06da0d844818a8114b213245a9808514de03dc1e486f30d7a0c8c231847114f625d401a877503fe028c54880a680ff01fc0428d3c8657107c20e832a9833106c20e80f707911ba601f832c82970ec4374866680f719e403d82150296188a5fbc61306352fc62e0846709bd075e0eb8f0b1a79263e18685710be92606282898e90bf186c71983b9130236146948daf1ac2217c4e649ad811e26b224bc055092d2f762b7859680e301c46944b699a2e07b224bc497067d02fe2828d53017e08f25abc46f1dbd02fe05f8222968b18747844b3588e612ca2b5c56d0ad6116a599c6151c0e15ac2cb4b1d831e0e5a589c61b0a7d2c3e30c8f9295eb024c0ba4ac983660edc05e80ed076e02f42818d3d0c1e14f4550c40b12fd2a461db80bd1ee1018e4ed88db06de273a030c06300020182539c46d0e06152c704498181762602535c4930be929566c384b28a1b358c120850f0a19290e00c8e0300920902520c11b028128ee76a801893cb115c02749c5889e3c3a4cfc4d106ad265e2f285d90a7126562f285d90a79264e25384ad0b49263e25886150a7d042607b8ee88207033c4ca805a800b042400281028ce300fc28e845f0ce10dfe0bc837e92e703dc07a8c7c90bb21c4620885c92cf119c521494b804a25ca3d6c4d90f5916262d485888c13180430449058c262cca08ac57502291b6e15086da870b15ec1c2486d899a3d52372c41f0dc921862fc8d8090bf00c442f43898712295242fc411014d215e5a2885706da0dc41b18b4290b7216c42f836d06e22caa42fcb2f06e6328a42dccb519520dbc59a485986c6328242bc85706ca0dbc673485796960d845ab484d809629521c6c48f071a3d4a421cb1506c22c4a41ec46d005a38442b04839817603a22b4c0eb1ebe13fc2b44299853220aa41bc1b701d202ec62747578eae206a3b0c761103920460dd82f91bbd203e0218d56900b08a478b47ff88da386a3fec36106da30623fdcc1f06ce30523f6c0230ed11fa62a4854b15811f760088f228fb715242af47d3854e046c6fe47cd8bd634923e1c4f1065203bc4eb804e873b0e7443247bd8a921ed601687688f5f00ac54d41cb88d6072a3d6c4691b59) (ReplayFast.packedGroup 6 0xd5653e821f010e090211cc3551a79044e08982391d991a1e05d824080db01b401982048cf702f428183b71a7919c62658988894302bc29c41d98d6a1e0a027c37306d631e41b88c7b009e1a1c0ec808f189212f4037845f0ce219ec55e8907185a07c45f48027094119c61b9867118ee0dac63c81d9011e312425e8089011a01bc027845f06e231ec02089c10002010c01f8c2d157a229c0cc8137001e07c40658be90a3a24d4331866b0cce19e431f86890e563bb404c825109be0b040af82e3062216dc17f8c6c914f039c09d800e8ce30dcc1b88c7b086a0dac63c81d901120234009804113820e0c33f83bd067a30b433883d7007a06640738abc8d0f120c2408c2d0cfe31da33dc373009e19c421e8c768ce30dcc1b88c7b06d631e40ec808f1892013c33f8907185912865ca8c7d190625cc77741d986e619c4616804f06e231ec1b58c7903b22af401e843d120e31dc4a08c4883b30dcc3388c2d06d631e4027837118f6249449a8be903f631a40ec8c4909aa35341c388fc83b31474241845f114e08a433d8d350c521a1c0ec84a1053e2722492c04f0a3a120c22f837306e231ec02089c106d631e433186650cf2189431488a7094231242bf84d51a9a25044c58379070e31dc0218333079e10d41f7813b1c69241e45382290cf634d451a4671809e117c1b5837318f20dc463d867f18ee147421e8abd0cfe31dc24081f503e231a45f489350cca18a42508585190510f600e8670809f0dcc1b58c7906e231ec0278c2d0cfe31dc63f843d1729240626883fb06b910f601281f903e607dc55e8be918d200fc21e467f8706125a21ec1310205013e1b98b95004a0dc463d836b18f210f4044838706b6353422a8c4912e6013c03a8c77008618bc33f88a6887b0dcc0e98901087a31241b58c7909aa023c47ecd45044110f61b9843d11fa31da480c373087a31dc1b9836b18f2353462488fd914e08a433d8d3513cd10f61b98c7f06e231ec02089c106d631e41c18ddb0026014c1ac83fd033210f41b9837118f60dac63c8d4d07760ef46248513019608a4453867b0d0e093a47ac45708a612ca470c3fb133d0436114810c91bf0e0c19f48d783be0902465c2bb1d95075e10e80c103ad229e1148e0490cf001c433488d884a39da117c2ef045d22262a88266910f0b3c133465d860a044432e48858c3a0c6a15ec5ad05791d1e1d58746910718747c9488188c621ca43cc87916ca2d341b68b5e90f721ec7168c1490f70d941b78c0290f321e41b783731a2121e667e837119e121de264835c90eb12a4257845a90a30dbc1b48a488f13178c1ed474f8e9e2cac597836116591d3e3a78ca306ca32823a7c36f0e9d095612a87888fdf11a4231846d1a2518f61b78373183d189e01381cd0c7a02622eac45508a212ca193c25b0521076e3028113064e1c020c5ce7b02e9043631381da81e70e0c7bf404180822884086890101e5043618587ee81e701040c589cf0baa043417e8195061a0c3c3f0827b053a26fc3d080f30126393a3f8c29d0f6504362f9830f06123e0408685531eed175617e830b061a0c3c18487e50fee240413d821f043a26fc22c8952821b0c3418785d5053e04320c5c30b008228840c587ef9bae3bec46f836b1415062e02089a51202062c4f58a2104de25346db87b883170c3c18587e306121f942f485e105c20b942e987f280830c2c0c1818b061e0c2402082e11dee269448087e50fc60b0c17189bf0f922bd407942138906128a020c2fd0082229c01e89eb1dee24044d2821304de253401084430f71084e186830f1dee24043f083090fca01040c88183139e0a740a087a080833bdc480830d061e0c2402087e50fc208044e7829f053a1fc43d084b100d63e043f7404180b227ac77b890105fa0c3418788510fc2010413789cf04da21d2020cef712020c3c18487e511ea0bf40e9894d040a009c14d821300820ad415b87a118461fc2428c7b901e626fc50d82fd0bc20c342f7830f04de273c2cb8a2704f616144284213934a0bf4480821290eb09ec4df4255862209523b9c1a703561dca438c53d1a3521ae03a862290d314c42754671819e19c219dc425084e0cea433c22908851d160418f58889311bc3a287da888b15241e6444380ea084e224844508862a8c109444983921bac33184490cf2084a375c8d703911b9e30e85388d8f05fc6d245b39bf214fa19dc48b067515ce0ad8ec48a6f00c454844c383760c62243c391076234f220bc15d0b660b6a200c48b10a90ec60c4838f07fd071e0c483fe82970df41c840d382ba394a04fc401083e106429b83b1013e101c43b409f838e0f7c1cd80d3013e0ec4243809f0296034c20b85dd0bca17cc2818a5509850ec620083b08a6f100420d841910d6100420f841910c60e6c069809f038e121c069809f038e16dc0a584170bba17942f9850307be29545298a1d0a3e0d9c53a44c394a60d8450e440187ba10042614487872234f419a818907030ffc1abc5ab0b5e116a1a1c0bd072d072e236896e838f106c20e81c70802219a04fc09f083a10640e5840110d1072e261809f8296034c20d841708320e6c1a1809f039614dc1ab835d011228744448573072e121c1c045738836105c20c85dd0bca140c52a83e310d514de04f83430a0302341ae4487887221aa1c0c3d7071e)) (q (ReplayFast.packedGroup 6 0x283c19d8a09007e2d4a1afc4210846238c5128a2b1b5a285c712864f01ee19a44ee834d8e623ce20c9c8ab0212223c1b4837311623b9c4604109822610842118109113222ac238802f112a231c45c80f7032619ac334864b0e620d7c0834193821222ac08989451131042636281130212284c340895e8213044c0c986c50b420424059858308fe34ac48c873d08ca295c1e086630cd619b43768a2b142e193c07b83cd0cc20d34317473d8842108c4a884630e9a25dc4b286c10d7a346407b864d0e62157c4bc810682131084213810912a2257c1dd853106ce25c2084c421084e1a0448f8a130776348c298812b1b5a042450b45a191f2044c21084271162283c4ac8a4d078202cc19d83bd1462032c01f85a0878311c42c1875901960f02362c8f902261b144588a0f12b211c439e80b308fe160c52b87590cca0eb478c473d8d8a23e4458811312b20cec39e8a308d8b0e6c2f885df0842109c36287690a7e346a3b4c11306760d84455895114121cf601f80d70b411c8e0b98d2c8d8b0e6c49143c188e21084213847f14ae19943148a3f07811a7633286290e410d7e4bc87da832706140c981410d3906360108f2a8227044c0c6835f0d3b27a4210842507de277c48a857f0a921ed44e945859256299c52e87ff142506362c281f3031a2274463833b1a5622ac45c8895115e03dc2a4846d18ee37cc61287b4831b0d7c2108425031a34ac49f892f123e152477f8768831b04c42c281f3032e17c4120888b06be108421283ef06be044c2f68c5f031a1a722c2c0b30e461b142c288528d8b1c8c2f681130bbe165c1af8ef10166231c230847f117215244de86c50e79222e0898d1690a7231c5158a7101ee214a1afc1131bcd06360cb8421030a109c5b9411383fa1c8c0f7888b031a02cc231802d08fe34e4463818d03fa02cc23181ef11161c8c016847f1a720a6c45c854901ee118c016847f1a720c8c1af8df30f6a1ae436086ed0c9a33346b6819d0225179e15e845a831b07f4059847f03de222c39185f10bce063421184271a5622ac2c1826f04d6270416d80f5140a39c4507810d06aa26a2086c07d021928164f78a2b016617c42f385df0a72289469485d31de526ae2368e0c86bf010c07b847f0846109c5028c3f0d7226ac25a86ed0c463594037834d06be22c269cc9ab0e9934d600b82229a5b10842118f4a984b1ae41508c249a5734ac0168023112934ae48f801f115534a628e8a24827f04fc691c421084a16541f74d1d941e3ccc4d44d198a92259268bc5df030a3692229c45908a613a22c1c03d007e160a556c00d1e59193e2a48a168b3f069c36486070222074c24d864f0b3d045655681df022a073c0e8811f1b9e3a7a163c1a70c0a0b1a688c54b08ce170425e855f0e7619e40788008999b03dc1e54cb984ce09a46da4a47854a09ca029c053148d32ce04784d5044129ae0628018822f02747ab40078362061c0ba809b013a045a000c001000e04121a3c4f7068d17762f585dd0b2d123e2478a6a8d9b1214021822906661b344f34c519cae024261bc36b06e630da34ac0f50a961a52611c5e50a7d28462ff8a1a8bfb068c2fe44c18542130246bc50511ad221e07e88868ee7009c6b54327835e1dca08fc11f064d08e62838238813f027c50848b5813e22d252fc09f14bd26c604f89b092bb027c4ae48ef813e23ba531c09f14c5292e04f8a4a94b7027c52d4a65813e2992519c09f1465194e150865296cf0c145b345fd8bfa3142430c1a910c1196e179865a87ef10741fb459f8546308a248c4910b3d1b2614e86c89943013c5914c79817a34f2579cb1711361c2a4ccc99914ad27d604f89f48d8f0a4c14885db0d8d226e34c8e690db50b5e16d82d70fd3134c4934701817a226a37cc7010df23b322a7c7e9158e153c579480f890a203a219c1a30756025c2194127824e15ec69244e588e6139263bc46d064531a66a18eb287db0fb41e24c5f8c2a12c42cb4c4f8c1a165a622c571052d3106057853c9437286c6e88e0096b33d745ac8ce906d62d320a2c1a5028930fe2318a050902365a371ce1f085d1ab620683ee873f02ec46b437f8c3a362a1a3c6e30d5a0e7c1a3837f1c8930b605e8398984b34bc38942578586095c6968dc497bf054c16b4b53804e01dc7364443804e110a596c0af1c812c7630c831a8e271214389485f8a0a217a0dac1b505652c660af841485f30be45fb4b138562241a4d2c2e713492bd610786a69547031c6a042c983520b246a186da859b0b3413b4a919ede2c6253ac5210d4d29a62e685c70be90a0e173828293670e0c4d94a498c1e22fa513c5c9117d28861dc8b1294370b942e24a0b817a0edc076449383463922169c4930ade2152112c4d305a60892426c5031099131626284c70be927ae08882a11d8103261e980c893af02bc34349cf8bb215524e4ce7b03660664076809b023126fe26284cb1c8126962fe8282933f0db41b18c0292df06042ee823e92d70d9c6564239818208e24b1c9630a462f7a4b1cced0a4233e24a9c1bd01d9253640f8d93109524f674e8d4c8c633474318493786f23532492c36d124924ce28e8c44924b0d8c67247538ea610521aac4cb06a9241e17b8dd486b702f405b835a91fb14ec05784ed0c1e14fa453cd61014d1ad62ed85eb0a7d002616180090429) (ReplayFast.packedGroup 6 0x73c4a344fb89f60832178ced11cca0bc455a4a6787aa0e42530c5751c99297615a827294af11cc2764a55831e07dc12041919bd2290444e4141830606440a04a2588e6295a2c5c6010b1515a60dd83090ad11eb623684710f5a309a228c451027d227624684208eff175449346c584b20bfa2d8c5ad0b6221d203fc1ff12e20ca4278862f006a1f0c0d98ddb00fe029a31bc30b00ce01ac29f80e701be0edc1dc83ef14aa18dc04881091ce226a46cc45ed8366282c2ed861b0bda09b645f8f531a490486136806700ca048450b82950efe28940d986c4824309b423b81f100ce01ac07380df076e0ee41f784ed113a1324512815112be048407f4a57898a139a52ac63709de042244ec30b0c6e042416f85e30b6216b422d889d0931293630785388eff09b416f815902aa1dfa1e9c3d3014d04a60098128947f0f541f7430189de0fba038c53f00e20c02518c183032a03a2515ca25117e26dc16f47798ef2081a512c2ff1d06220a50bc5d918450aae155820c9413014c1a049dd833210822e5c5cb13b926164c281811411284e07280dd0211283e4c28f5f1e4a06cc504cd1508aa1082502c4e10c1e138c2e489ef8aea044a4f5c2a90b2d034e06984148ea71d4c00c457b8af60fba4dbc4c70b5a116a219c88d136d05e60bc84328ee306a43b849e989022d3a4efc0351ecd27762e781128c5b18b45e6457996062c2c1b38b04887305c421c81c0867f123c19f45758af215d422d49d589a2044a4e9c067014d27264468dec938311642be435586aa08f2094c017025126a61ec83ee8d531aa436c45938b1e164c089499988ee26fc276498f89a6109a4bbc455098e109c59a4971830606540774965870a0fba4afcd271d7602424acc5e10be614e24aac4c90cf5254670481069287054c48f433986720fba49fcce109d924e630a856b0b2d24be262854109d924ae2be854092473d7c7ab45e785ba16c42f348eb91d6178c627491f81060b5c10e49199bf6352c31349158bba154a488c189030205d2486c60f094124264428bf709d523fe0e982fd06be0a34262845a91f30e0420a48eb8c1a174a457c477115d238e10c85e783a2179a37dc111035a1bec76448d58bc617642cb48c782de05ac08448c186be09d2458c129021108de1878237091a22c245cc4e7116312cc2b58196915f26fc27448ab87ae0cf244ec3d71c8d22661528990912b22fc0f6488f837603b2143c2871321222e263813e911311cc72c84b290e306640f6485387a6028a3ffc30b04be0f4c00c47ed91aa3b4a3dec7810efa0a7c3c54769815e065a3acc183032a03b23a1c5db0bd614f239ec0fb02511c8e05782410e462ad2211c3df07b6176c2f185eb0bde14f421147238c3614f2362c0ed1cae03fc75d466182b23632327ceb10b12133a317c0b91d5d189e0e884ec8beb060472a45af8c2a12c470b41b1861e04740d88d37028201a473d41c786a216bc0e38398854f0a9c6f145f187c2049a2f6c5330529177e028804d021116862a48ccc8b0b11b470e45838e06370463b45518c0614946ad89ea8167022c08440538166014a247c0b3091d032605980c8898b02cc2624541816629a223fc0b31391109e0598540827302cc09c442581662222211c0b314a90f4e05983d2884302cc5b443c18166263a05cc0b301710dee0598d8686cb02cc4ea435f816615421a6c0b31d590cee0598e7485db02cc6b44199816637920cbc0b31b65064e0598d9a827f02cc6a74113816617d2084c199016702cc089836f027d02ce08488f9022602cc488813e821304fc0898423084e042447f8e7106c223aa084c11306da04fa059c113005a065c0848dcb016504260c9833b0211065e0c981090d7618a4176857f032e02cc19dc1ff027e044c1b0836d0846109c4b88e7112b1065e0cb811285db04fc0848421084a109c1f7806b0f21065e23f8dd283271a0408941859632250a09fc421084a04fc0c283ef025616120c2c421084a0fbc0848421084e01ac1de413f8afe177c2f6813f0b2e044c08481ff0d02259448487bd12ed04fe2bf81130b2a02cc48c847f08c600b47934113821217c42ef8421084e04fc0898951077606140ff8538830b04fc0c988e3123e009450b81850e86192c4cd8d6d13de057c6964185827e10840848427077614c405981851456193c2ae89bd0afe29844e94185884204fc21383bb1456118423380b30a622892089c13f0842109c1de813f0326238c0138a2b08de044c32784210846032c0e68627069a19a209fc1091e6e28245098197141e0dec210842710c6284c0848f371412065c507837b027e109c1d48864827f065c5078a13027e0d94471413f8676284c08485f10bbe10840c284270a7e04fc4e98da505da0c4c39189ee8677284c0cb8a0f06c628920cbc8f91dce284c2f881970bbe10840c2842701da21c20c9c9390211044e03b80751a39042608488ab0d02044a084c10902261a0448f8a2b0262044c340846f1d8e063401f890c8227044c0c9833b0afe25444bb8d190f690cee08989088327042414d8f408213044c08489510226042444c81930afe25dc68c87ec8327044c0848909084210944bb896508da255470d41098d02247c0c980210212044c211842706be39c44718a0f00ee28ac50b846f01ee0cec059858313310cee21384231ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x79c29d84d90d6a074c17e809d110629dc03884f1041a03ac27d847704b609646fc8c251016133c510882f105217f43e840718a7601c4024809d11061c5c05681f1013a0974219cbf50d02328a12ec0ad00ce05440f281d305fa02744418bd9017a11fc0a74151942e14ec05681d300920274441815101d60ca475387a9102620bc41687f90d920b8417282dd10150546056853b00ca2252056c049013a02b429d83b912ca02b429d809d0736082c02c83b911061ac2090c95f0f4d02b6024809d015a0ee4102820b12ca11dc27684cb076e038c02c852b0a660ee41cd809d1106095431b81210cea05444af81a7026902b6024809d0d6a08141058477015a0e14149825d1bf228841f740ad88ee016404e8049110602b430d856f0f4e10cc4af456f8092027423b80ad0c361784441825500ca01642b783ef0f52069c09a81b30bda036c740456f88ee02b430d84338c4e25545ec40ad94ee16ca024c4b1013a245421985dd117e18541dc839b03a60bf404e888313d607b4024820d0c4e13142b7882f0f52204c41487f9104a02b414e8c688bbb027458c443389620274102820b16320ee402c84330c2a220c48a85dd0c4e131c1e086b0869b0d3472e46b18f52204c41787f9105217fc14e8aaa88670e6c30a809d096222c204ec2b505620272155c60f03a60bf444e41a18866044a04ec2a505560adc04e81ef07720e6c14d81a089231b6440342ad96e61b22155c09d03a60bf415586b1036e177c0fa81f7055a3854194853b142e02ec4388a4908410aae04e861d037607d40f781f70556397c19484911cc1177e0e982fd00920ca42ef46b1813a07dc367809d03ee285c0fa832903a60bf435881bd10be186c15289dc8d6302740fa81ef05360a9415b86b113223dcc211470996c20712358c76b0c0f2f640d041e9881620fa0acc67b14161c045648e3c813b0ad40ac8dff053607a4758820103fa0a9415b86b1081a0ca451584e101d6249c2c4897109e218bc25684a71d62181c3d88801108e206c2cf809d0ead181e1948a2b09c203ac493858909361ea40d48606813b13c419480eb0136027400c8ed508b5181e75888130c0e06843c28ac917b107a61528159053607f415b82b103d21ac61cd83b90343068441441e982b20adc15881fd04020a6c0f484238f5220b43fc8813167a167a0f4c40f03d109b63d287a683d337fc41481b3095a25c425387c309e22cec21180eb14ae3a9c0b984c71d5609b20d0c7a9105a1fe45a982e115e505660ac81a11bfe07a410386cf07720e6c14d8779121a3ac413584e10ce62f320f4c41303430ac40f483b90d6206820c3c17d030e0f4c7af46b183d20ee441482b11bfe05640f4829b040e073c3bc826b1246037404d88550d62265c7ad826c8d632464136c82f10161d0440941e98a7637fc0ac80eb1d4e285c194820708ee1de415882dd0a76136453b85b30bee186c414882f1026286c405415982b206ec0de80e703661b3c0d0c29b029d0566152815880e3186c03841599bfe07a415b80af07720e6c14d815900b23ac441688130c0a313a0acc0df01c60ee41db839b00ce019402c829b02b2256429c86e70bee068414d8e7b0cb60424085867504da206c406884905ca2fca33ac7a70f621e94384415987720edc0ac426d9d6a2f9c42741598736016414d82b102b206860d0826d026b04d408888010fee19d4403426d8f4e1ec43cd8708826b04d432886b104da257e3fb881f0ec6206a136cb690726217418a41598562037c071806700ca39ec1f7815104d20bcc73284091ce205644af84ef01fd07a60f4826c829f1f444178829029e204a0f4c0af03d2016414d8a210a7e2f642fb8c4e83d314ec03380650cf6140c71d853f1592178445f81e884db0adc5058295015e1ad429d8a210a7e183c1364c4f8f521fe45558828987f125c5854c258136027400c4c238f361e9a5e6c4cf16a523c675780ea8fb30c4459e8b528f8b19ec4788d588b9307e42e447098f8a1ce215cc7d905d2213a003c2b9000e378a1a6c10b02220d3438488068f4b1edc17287a496e70b944064b698c0a17fc427479b8f6e0ba43cd4b3d905e0ba43e8469f99a62cf41b98cbe8acb20b434f856510492cce1b683711671198673d86608b0f0bb42c381088adb2ccc2b68c4e8d3f204c416869f0fa1181e409882d0c0e1fe20ccc2fd03312d4e40987391051064e22a84590afa064a5a7c48f14112cee20783ee8233061c048811890f715cc280484390f6210c58849eb8ae227aa58cc61511631ad42cb42ed85da22c257cc02d15f115de2bb8498908721ec4214159812239ec0ac82fe85bf0bfc12c82de9617049c1f746618cc20bfa582c4d3043d29c6269811294d3290c59d48ab80a622ac0844a4386d634824a1cde307a51226244857c8447022c111822102aa1414521489d83ce050a42ac9431b61172619481d305fa06cc7b9889c83d3036c070876b0cf621547408e3a82a3039c071815102e9050e27084e30b4a27ba006c6150962082c0e982fd14d211dc295814302260f042b589bf0019050e2e484c709d90036258820b03a60bf430a8a27001a004c02881e91d4a2ccc0a185271ebd29a62588914941f3cec5074a2b8c1e31020a1c8bf1c66082c0f68143017228aa367c60f0d9d289e0e982fd03da289c4384947856a) (q (ReplayFast.packedGroup 6 0x49c00386de853f1f9414f87e08167021c059433b867615ca0f2c1e504150abe1ea856083cb0abc25881e51b461c5a157c2af0a6207942bd874f0992103452b457b800e103c05242af855e10d40f242af83ca186c62041e583ca082a148c3870211052e69e814b018a0d02121c2af0f51079625881e4824b12e46d04057824a015a0f2c1e50f5220b415083ef070a1fe20f2c20b052214c40f2857b0433001c3c141e5852214bc29480070f0607943b287e704862d1440941e588e63a9c3388e9d04321e440f24575845219ba02bc0c500ad0a46148839b07de0e140f242939df629c44c442918406001c2f6411985260a442ba818f099204621ffc0890211056e1ff841501a6056c10e43ff81a62c14006421984320ffc2ba82d50525181e78689c88bfb0e1412a45ed90b604d42efc03517d917762828e9e8b9335240e44135826a32a442c8ca28b6737b419d8dd68b2f3a141cc4587800e0ef22c1c48b141115ee6e387368af313bc39e45739cde116a2b7c2ef11091586089848f0af9156e177821b1dd5111e011802d15310b662b084470ab5085e16c82db042e36322b6c36f198913365f584cc8acb26b46a3455182e205b408445078992262a07dc02d1be102d607d80b48713001c1c484ea8a0715e4316836b06e62eea266cc050c7a2c5225cc4cd13a90e8e25c83a2888708a422144fb91b60dcc4f142a3805e0a8a246cc37163511fe59e881288470e6409e43ff861a27ba1e0c5cd0b8e06821dcc417135907164a282a303890ede2b980910ea50e8e5738112871302bc2a0434d860a04440a3875e866f225c13342c79c62375c55142b98ae2340a155c2770d8a09ca112c1130d0e0892153c02915f10a8e013802b16050976025838884b70bcc0e042358bca15541be422380861baa0edc007115d04561528114838f02dc62841a7846a26120d1c02d0b05066615181da830f068c3b341838a0e071a08dc11b054d05d60178e2682b3074c0cc41038042040a0a8c00716e9053e161869482870ae440f4135826a0db44b5413599620d8465a41278c3a3542091c6230d720c8a07ec8cf09bd02d607e8108815b18542cb409d80ce13bc1ed404980922a341b38a9280930dcc1b48aea801b0ffc20a4007800e012404e80b4800f003404e8883000e01c403f4007813a0034441800700ff20b4409829f0ff1001e03f809d009201ac258800704190036024809d00fe0ee405a8829015a0274006807f0736126c4418813105a0cdc3fc40b5836e01ac520407f813a0124035807e815b02d4024806b036e0274105820d015a0ee4006839b03a60bf44418813105a20a45a98e630e1602bc4868699055613843fc8567050a042c0e78de31286061c41b864e816b0124035809d015a0ee41cd8883102625f43ec40ad8092027403fc4f11bf900362588049036e02740358a4100920274035820d041601c430a81b700fe001e006891500d6082c0e982fd041a06dc45f899903da1084003879c80ff388c29f85df0745012604e888300fe1c5c05a807f0092183c056830d02460ee4296857b1326044a056c07f013a02b4091c049145601242068049016a14a403f84a7013a048c5ec89db024d048e05a852900fe129c024815907de060c09040b580fe0124307809d016a04d41db83b902863b3c29c812307122c2a0a1c30d0c1e138c270852b028615d4155820b070a391c24c41358d9e0122093c3ef0243138c3078e070b4a223205ac07f0092027436780ad87360ee40f2407f813a0124038c4b10ada2452024c0491bfe0274441807100fe077c12a407f809237fc0ef804900fe01c46ff885f0a0a38cc04e888303f207cc0f083ef016a108a03fc0491bfe077c03880491bfe074c05d885f1c660274441807f07360edc6a683ef03c2049c02c8121015a1ea2093cdff03c21414719809d041a02d44cc81cf114e2a1a05ac0bb061e06cc5078d611cfd02b60d38b690736016407380e300ce04d40568e7b108e20040ba82e10d9101fe038804910be0274441853b137e13b423b860700e2012404e853b137e13b423b8e33110619ec4d68409084501c625880490c2a141404e853f0a7226fc27688d517ba11dc1e080bb1c660c3c04e820d01ce019c11185868093012404e88830e2e027403f83dd1106204c03f804900e2126c04e8883081e2cf42b2407f813a220c024871700fe01c424d8049013a220c0a7839b076e1ea40a8849704b6206c40f81a9016a049c40b425b905202740a7807102a207cc1cd873903cf0b8413b415180fe012404e8964829f01fc0248071013a053c65183ef070a07cc3408bf4829f01fc038809d11062f643b581510e0206cc0a7415183f20e14200407f809202743d4807f07360542056c34d0e7101fe038807f091a079a03fc25b00920274441825500e2144c065807f17b2328c65a8c3108d202b46b98acc815b3dfc65580ad06ce31346598cac80ff0274441804900e2126c3d4825500fe0164416825d0ff101fe038876b0916140c04e80eb00fe080a12ec2c70aa2206a12dc049013a220c12a80710a26032c2978a57117e11cc3e284cb17b231344ed84c507de0f5465580ad1862079e0fc85c911e207b2056c2290d0501c60248071076e0ee40568c3f009201c41dc839b013a07963d48151905220b4080c1010ff101c6056815103ca) (ReplayFast.packedGroup 6 0x1dbc49388f501260a6c3ee84ff197206f405480ef000e0244119819d0d8a052218ac00701de04f20a4c42316d20522104c81b154e21120b3c8e70452170a074c2b701d20fba0a4c23308460c54359865702ce05243f58245108103be0de80bd076a03ba0f6c057056e0ac415282e103ee07f40578687022f02e40484057822e104c1fd80eb00ae0fec2e5811704123abc0038ee500ae0a941fd820703da0d34103420984d20a9419c8407054a01ac10384f10412125c44c8565089d0ce63ee84fe822f172c1fd805706720adc152820701d60ca427888990a1607b424a85a3040e0a9407584f10652142c0f6845708aa226413482b1037a0efc2028117086e1ffc2da89dc877f001c27583be867309a415882b7054a01ac003820706523dcc6d781d303c61884275847906720e740a14339800e13ac19c83f288f3351c718850f08f216ca2e5c057040e074c13a82e105620adc152806b0601168e0358d24869b074c6d7834c84bf005c12f8a7c8b27001c6bc44ff8c22168c2e944239042207440a87cf0bf620621fdc057040e10d40e9834c86af200c4258af310890d3615b82a505ad0c0641687f910261b243d442d780d6001c3fc882d10521ea4354882a84130adc10441438f52050c42e86d90f962b2c3fb4209841234920cdc7a9017320b43fc859f1025015e0f78015006a02e415282b7056209bc13580af00ae066c003841309d5066e343832905ae38ec63c84f1000e13ac1e9840d0336001c048823305320c046f787610eae0b8c20c8b170fca1fdc4048815069a1c1a180ccd1197e30d424c8ad480af02bc01a800709d6103400384eb01ca01ac1ab830100ae39ea1abc3d3014e04a41ec85408603026c00384eb142613bc36e40b9802a00d40f7826f056e0ac4135830106520d5c19484f107f602e407f8c2487f70ca416b891f09e2001c1e980a7037a021414c8add0e6e0fcc3b0896309321cf21f9c6310e010d5e0f780bb0d0e2b3c2f281be8673001c1ce4301856e0a9400a80350672103c04d80dd00d60c044634339815e039406e806b000e029c1e9808502520f5c211432789ba1efa119c3f30f9d015e035800700ae0eea0adc06b07dd03a61ea85ca802b005400384eb000e005423b85c70b9a103427483d10992044c00380eb00d603a41dd81810732164c51f409180d6001c39a401581d610d419381ef015e1a1c075843504de248c27f8f5f00d6001c15282b703a2073c13580ff0122056c20a801507f6044c1dd83ef06a2055a0adc0eb086a13fc035800704120eec1c18d2481233aec057843500d6001c119815b082a005447c800d0122178c00c833906ad08ce2038a3d03721d5c6f787610c120b8c3e787e51032202411987f685c709143e482e30fc51d4e542804f15891d1e003813c8e0301ac00387b3108a212c2cd881c8dbb114c772892a877f001c0658f7d08fe0efc5ff46c5899e11fc2d486110ba5123e24783408b131fec602404980921c022c1cd99058d0fce1f987d6877f2b5c66b83bf199114463d68dac8a1325a46b343f98a22065a1f5c7ef08be119c67d43db82ae0f6a0a0c2650d0501ae03581408413176c2f185d282831f4c0358140836f1fbc0db8cfb08ce33e20dbc45f08c233f20a0c2b51bfa13c41fc82b507d60fa41f081408323162420a4141800e0eec6f481411bfa06dc0c881d1128e020c0428e310b061b7428441919bd205040db82090321160e00386c50b06113c1054191800e06dc1dd820d0406064471882cd058d1d061038e9d0efd19ce3398ed087f301ac1fc47379a1e318c6868c8b1a2233420dcca69037115a62368f3489a70dac2698ce487f30fa40db80e9800e03a407542098b06358c1044327800e15a2074c3f901d106b619381ac834b0c9c39b81a50f1d03060c780ff01811cf64998c428e3b1df43c585670e3a1db239bc327035a1f022b6cb330ad91c763c38f3f0f1515b62b68b3e8e2f330c67d8c7f18b2344467c470195c62b6c1b58a8a895712ac3c346cf814a05bc429462f815e2ad41878112835b06b43b842af898e0abc26244f582fa23e2062c0c5073105e60bc874682b305640f6449988c613d21abc11309320d5a0c8c1f90321142e3178aac89eb008c27a42b9800e13a2154c2a905710cd62858334834f06240d34191828206422f3c8e30bcd13d62418d38842f098410b44f389e613d438a431b8e620b6218cc31b12de0c62119c4f9046519ee0578355156919ce26586731cc90b5616a81128a1b1e1c4228249103514066568ca306d22cba21fc93d19650ffe28083ff10ed06560ca85f31a79005621f86208023004400a4223804e088a02bc05707dd113e4c8833d9c62113a132c50d0186031c19e423b8eb6099411d444f8cf6125c2278d5e8d8b037475b43ad95ca033c5a6423b9c0608ea1d4c795075a0ea43c946b1960e0da45e4410d89060432341ce31135a2a8a062c0c503d90e763bd83a9073919ee71884970eb6279411d464f9c0608fa2bbc4f90e3903060608a6a866b0cd42bb429193160a4231ecc8706d22ca231bc5db0bc617ac0d0462d97c20cbc609450189921402269c36906e6341a064c16f02d6032216ac4d305aa34d421245ed8c3612822bdc36d06c632f2119c567046515ce3c380970fa915862d285d280a7014c0848087003107960f285f51aa6))) (q (q (ReplayFast.packedGroup 6 0x1a1c3f3863d045232cc62541bf837e07d461741bf8906014c3dd8c8e832b07ec02b41698342123a0b3c59d05ce124a0adce371499055630684a9095e15820a1c1fd028504d623585c882670f545a7411f972e0d9c5ca410b831e165a076c27100a6038c02b40df80d60fb206dc47701b607541aa40db839e11dc11d84cb01b6141427440db88ee08ec2658e9f02aa097c51e8626817f11dc01a80db017e19c426580830b520bd406f89d70145037e0f081e3042e116a06dc03508ee036c6b084eb000e028a06dc5050a3d02fe01a8477165a3cc40ea864e817b0c3c307811306ca16940f180be813b152c07a8950813706a43718132811f12f410a408185460a9a032c06b0f5100660fc8007003201941dd8e9d013a3a844a440738a3e222c2724065803207e40ff8201000e01cc7bf808101360194047839d196e32ac6188bf5165e11bc12284850445023e04d820103fe07e400c809d00e63dfc04087591d42001c06584bf196e32ac6188bf5165e11bc242810b0086009c62686eb044e023c13b858d0b220e941124065813608040ff81f90032027404084af1d42001c0658065017a12fc5fa8ca304a22d844a24065852a395c03280670d0e3de46e78a3b011f023c3a740bd813a3a8405e80910136016410081ff03f202740398081052a311400381e70c161ce45f981110f3d02f600c800710dd026e10081f9013a020414a8c451d42026a05bc007103a01ac00387f11005026e03582428103026c049809d095e12a400c81ff0402099c040808507021ee42c687690829026e04e81ff0402026c07080db01260194033806b055209dc0b487b904e615e40844073816e019405e80730a6e0652039c09d095202dc05e80e100e6349a05ec0bd00ca02dc0708017013a019c25780df0686100427782d318f202742c880bd03fe024c3dc806501c2019c08484b910f5037e2f5827d046902de04e84af016e037c1be826304fd037e04e8759016e005c63c80df08b2109c2d5835c81bf1d6463c887509a2109a05bc019013a12a425781f91d3a349c11c8875016e349c11c856b1d4202f407681b301be0bfc13085ad0aa9037e05e80ed0366395c15e81d7038e0d4c20a40b79a4e08e42b587590ed102a634b87b0813b001c2ea806b0402019c0fc80190ede027405480e101b60a6403280df016e130c4088da50a4e176417b80a7010a003205bc06b003207e410080b681bf276c09a808507de369c71d40a980d6216c42b835b07de223c2fe409d800e175400c83bb0152039c1008da50bb6176440884c303f23a7406f80e300ca019c17782f7043e10541db8353037e02740ad410b890a010c0b340a980d600640fc800707763a7407380e30baa1dbc10080590412024405480b7073606a4216870b0ca22a1c760810b052102de4b2825481530c34020825509f500660f681f9015208cc3198953016e006425484af0c2e16343ac8f79000e0e8c42b84c507f2289200cc23312a602dc1008da303f2019403380070baa006408f806b000e0d6c3b7828684671034035820103fe036c1198081010a026c04987b9002e368c0de800709d60aac17683e3050f095409a42679c26274a119c067081e029a054c1bd040208cc13380db03fe02a418780b504e502a61338233002e001c49383a51df61fa405442678466005c0de8dbd0eb2099c1d2898f0441099e0038233002e17540de8dbd044108ce0338ebb1a4e020c4a941ed876a1d1a0dfc48b11bd06461c88397031e0ffa0a1c1f303fe079209ec0211d85045e1328aa281ff10d4074c5870279030623b89c303de07f426580071aa602fc0c480530173285c0df405581720154029851305620adc15282b5053602bc29f860f0dbe20a43fc8783105a1ea441782270ace04441d588610aae3cfc5f3866f0db102e61588eda80ab0ac476d8053142e1ad430d80af0225014e029830f06121b7a029c0530a620adc4444053806e3b5c0fa8e9d022d00de01b8aad014a10d41e283bd0a6602e413782f30ce238c410382a5144d00de0608f1d0a6614ac21a82b5054a0adc15881ef006e02e402983ef077a174421c88bf0466141c0c8842107b2160c341405384d20ad415b83ef0562226402a83d7067a03a421c866101fe014a05cc0c11e3a14cc2958435054a07bc15a82b707de0ac413a81ed0a5614cc1cd83bd07de08cc26480b909c60f0205cc1d3117e02e42048683130621da05cc7a9028602e2119caa3073206240c0818f0f1227720f6c287067a0f5416a419189920e1c283829102720c5c21c41218f021df43c5859f0ed9030678e82b5054a0adc103826b086a0fbc0e7852b0a660ef419a81210c4e29dc26482af07320624060414984ea2304133833b1bb222fa08bc2b10dbd043e2ed89ce81531154228405780ae165402b80071112015c05480eb03da045c1cd81f703fa0a9415880af0d0e043a08bc05703da02a40fe82a5037a20e44918dbf0d8a045a087c007021d02a61588057000e175405481ed03ee07f40358149065213c428581910e82249c6ed87cd0d0d06460fe8275054a001c47a8233017a231c3ee826719720642119c00703fa07dc7bc82a5073a043a0a4c2a5000e0e6c1dd8e9d021f024410481a9085a1c2c1ab810f11361532087c10f103d02a602b81fd03da0a9413a8315081e06f405480070baa) (ReplayFast.packedGroup 6 0x2a7c06782188173001c5ea800f153e144c49d8b81041600f42418957044e08a45c88ea51cca022c01b80b8801f2f140078bd501e62de4232818d178e21340258191161a0dcc1b78bd717a214cc0b6419181e62de4017800f17aa012c0038513127600c43578d910cca18a4251847b06820474367418d81e62de45e2800f17aa144c0bec02f08ca1a746c8417188c6263469d872082db24ec1b48bcf12c213241c188e102d1021e0e18059000e021a0b5c00f1ec22f52079c1f10066003c5ea80f3087e05ac7b380831eb2001c7b08bd082d72f3c5868369178903ce0f88b81015e2e4411e8a2c801f003c0ff8b7881bf0de4079400f978a003c5e881f91702251433186251a5e037c7bf8bc7008612147a388e7179e03ce6a68b9081bf2f140fc8b81128a198c697867912763a7406f8bd700c603cc5868ea7172208a44f3868b178e2f3c1c6848b099205aa079cbc5001e0dbc5e840df978a003c1b68bd0801f2f1400c81ff03f208045bc8b81175a25143318d2f01be004400780f3178e010c24289e70e26239c113827904f62e4400682cd066d03ce06f8019009603cc3578bcf06d22c320b5c4731171037e0ff8b7903f22e044a286631a5e08040b5801901be05b45eb847309b611ec2458bc70086279c473822717220bc413b416d82d60dcc78f8b0c82d707e429a852d0a622f5c5e2816b178e2e042428043127607fc10084a7095a2de45d6894506ce198c5e78d2f0e26239c13d8b91001a0d7c6f6416b8a622f5c0798367179d05260188bec828b18a477a4133890600f40108d910cc634bc0ee86650c5219ac31c84651ba60174109818d0c020512069c383146d031645f8a7709da3554264844f1c620312064c00700c6014c0288054808f1abc4bd8045008e231a028c5e1019101360e982fd1216013402888c6819317cc29f40818ad60fba031c00700c63e6c03180930286001c3dc8f290962129c23985290a6214bc49780a51e6204142768a7702de05ac204840f099639bc099814d032203241aa81df0291018e0a185290a5e018c04088c10102001c297852908e6129c0a1845b1aaa381c26480d304ee07dc11e86de81a7382c6df84f5063d02060a184b105c2020452e8273054a0ac40cd40818a5e12c40a184730ba214a40318dab0a62001c253845b020a13240698843125e05b40af817102660e441348e2b038a1d3c335864b02fa15f412a83f50f7a0f941d0808082fb001c297847302da276471582691d1e1b7a0b6c5d10a6214bc6d584a708e612c40a1806308b6132406988f902da08bc1348259038e1d3c1f2825482db190c17f40d382fa05b406982cf110e0a946d282fe81a705b40698e8304e5034e06983dd148e064a040c081177a33c46e18cea810300143584063828614c43dc80410962018c10082fd06160c3c1b7885112b622cc785803d039d018e02080810f720bf4185830d061e0c24031825502560dbc428892912b63c2c4d788670fd9073e22189ae829b0f644d48137029a12220e3c4b1094e11cc297845b1c0e13142f18a77139a0b7c2be41679ae223fc1c2405f848e0c9a001c71f0e4a19e431c82150006017a0aec41103d101ce23989c500e504fe30d8e228237184c08d412980ae0832093c2e30ec1046e0dd831c823315b434f4117825202ca05ec30f09c2138c29580bd0c6e09942998e311d3a050408b82c703c6057417a85b281932ab406480a4820b131c49f40a982ca1f42051c54901ee192439887db020a15742fc81310df1021e029820c801b00345f78681190500360068c99010e013c5944087801a32640518c6b0152001c035808703e607c464b8ac70a3a1ecc0988b9d18ea130c7904087810e2e7461780a9000e028c63580af0d0e04640988ac703fe038c64b8f61191d046603580910f42156c0eb4087985e02a4003800d1932028c63589cb18ea074426180af06261a1c40e80870a3a312c64b87e9124e115409f40a981463ca4138400d81460034138408798ea31ac26189e0801b003459480178b263ca2006c00d1af2028c138400d802e024c23b80a3001a021c01981f10231021e0578087001a001c00b8477014631ac4e58ac7019e1e041898c75173a281477e8a61023637a426382de810f003400380a318d6049c44286c7173a07c477e8ac6801b001c00b8c4b08ee13640518c6b010e18741bf87d105f2049c4428da3015e2e7477e8ac703fe07c4617800d045e02a429f876504520e6c3f981670fc500366d182f9056605f449c88d509920032043c08708ee028c25889390992321c1b48c82810f001c00b8c4b014631ac3de80cf158e07c4617822901b60a7c32a40178996189c0f38007038e021c0458017014631ac0e78a3d1cca235c2ee82f900e207c43de80cf158d079e2658774838f132c3ba8a7d1d4a028c63581cf099611dc00380db03e2078c0ef81e103e62b1c22d89b71272033c10b82ef0f79028e0e3849b014506fe0608ea48147028c0df8ac71396065415a81ef05620a9415b803701b602bc6478655156a14fc06b860f0c361db43c6877d059210aa0ebc2291895028e0518b29009e32620e3c1fd192d028e6418c9903f600d44e58367190e021402b80a2837f071c0fd820117de325c0df87270cda251464141c7838e323c00c8c9703ab001c7b041c783ea30bc0718c83015e)) (q (ReplayFast.packedGroup 6 0x1a9435086990e9605ec39789f10a4a02c423e8515096e08c427e41bb828e171432c82830eba21ac01d817a8147028c1e5416182c23d320c9c0f11e99023e161807d011d05b621e8cba82b731cc0b28b26829f03dc284411f8cba1d4429240db88ce11b4662409182ca009407a854b058627dc083408b9a22029c673405388da03d42a5891a809f07ec029847704de09ac15881ef009e022c064816d0cf5018656c8ad103462aea029c0530166001c0308477000a09bc13581fd03f6065427482fd1186010445d88a5113e228425a848308da053a030c061012103062b48c768123016415881ef00a2036c0648ab4811725c40ca4061856202fc0b5405194620652027c1fd08ee09bc13580b3037e0304029808b0ce6399450b82da800b07ec002804f153a2f0c0fe8bd303de12645bf404f83f60ac40fe804f00a601542f785e10bd20144317404f83fa032c0ca80b305fa01044878931100a2242002c11f06e609ac0028afd001e01840278d1115f5013e135800515fa013c048800f00c217044d683f1001e119c2af873b0dda245c584411f823e0014581411f823e0dc45de411f83fa2f0404881fb153610f401b8bb8809f0014007826b0a96013c57e4091800a1364281400583fa0244007806104d6001408f80dd0a961704233815b17762e2462a82c302521294394873b13422fc20adc367171612f409487290a3a2fc2094c67901e2152c00440dd93be3bec0ca409180c2003c137826b0252024406e8d1103fa2e3a06ec26b012207f45cd409184d609bc094800f00c2170428e8091170612f407e8549173102462e084670a9634442af80fd0e7612d43768da107e2245c5c64061801e09bc135806101222ecc0fe8bb701ba2eba07ec46701fa157a094c4d50772262206ecb930a96037425a84bd1b422e1c20b898881bb03741b68bb481bb119c28e80371762120474981ac812312ec007826f04d62e4c2a5846703de07f45be8bb70a3a2332030c26f175e09bc1b98b00808f157c707874c803711ac78886f6800b01841b3836b169202440e1806106ce010400280310252001400d809108d601841b3836319da0734333872b19f612ec7948cc317e2144c78e400580c20d9c67d806106ce28741b18a19012212ec5e0804715c203740af8173198636e42e0866b0cd2199c32587310e5600143aa82d917e204c42a385450c02145c38c87490b150376030836706c602440238041038604a4052404799da01040718047026e1b3a041c0831afd0246030836718122f0402fc06106ce0dac5a4836319da03746618cfb0b8202440c98ca713be136418981bb15c204c421a815b0f4e0c6402f415b9d9620840ad83c480bf1e9c5fb88850eee017c3e341bb9986277c62c8cfb097606ec48981f1187506ee33c872917e2144c78f41939986277c62c8cfb014e09ac63f40a781ea152c12b409186ce0dac5a4836319da038c570801f01ba330c048815f19f6064c2e088bd19e50246057803509b2029c4538083038e06ec6dd8090838f038c57081310e2e09ac65340dd806a01040b98f29014e038c07280dd01062b84057823f1782071c098826f194d071e0dd80910b9e015c6d2406189b201842698b5480c301840528d0919ca05cc665815f179600b423485c1117a3412030c92500c23392000c001143d01865e580cb1a02038c5748469005a0c8c360863b00c2071c6574061826201820e3c0e314a2015a0e2c96d1acd06ee03580071d7106b62318720834b0c440b5410b8bd6042a0cdc2b10add064e26c83ea8323069421481ac831b3d9c059c0070165052e1be814a82db352c6fd84e682d71b7c003894882af14fc031853c81e714fc02985388167055c05984eb03b603ca0abc4eb016602ec057824103ea3c540f889d681e703cc05941179d3a03a2079c30f0996015c106820308e608da059c4eb0166132c110808b0e663992040c157010102ce03584cb1dee08840598117037a3bdc2e8806b13860fbc23b83890b1e09da059cef7099608841c483d9016606ec4a440ed80c6398205cc2b104150056036820a801f02e45e8801517ae1484007882a81732f1400a8bd708d2003c1b98367161a2f3c78f8a9f006e2f1c01f8f1d019621ca01bc38301fd005601b8bad002a003c05c84ea810f038c06f4037978a00545bc8471005e003c49d81c90cc61894697803700ae07d40b58b8117a2038c58683691dca2f3c0768bc70086021a076c3831ea500de01b805317a1037e27583c50822029200ac00f1276037c00a80bf0562065455a401581be03cc54f893b161a033c0fe80150f05037e06f800f12761dd4057897681bf11dc5e2800f01da037c58640ed81e611dc01a80bf04162f14007893b09d63b94274890509922ad45e7836117a203942e883890786108414680ec81bf0da427484c9179d02e614d8f14806f2f14007836f06c213ac5868bcf15420292007c00f02da2c32007c00f179e00dc5eb83671789003e01b8bd7017214ec43685390c362f5422f800f153e144c5e2802301be2f1c789872081bf0e0c07440b98172050c5bc40b98d022f12043c485065e239c06f403780c6003c54f8007006e2de404382d117a1021e0078087153d00de01b816d161a001c05f81ef014a0dfc36f403780c6003c54f80071276081c10580b9006e035c5e8416d801e) (ReplayFast.packedGroup 6 0x11e01a801f01ea1914083815f00f2316c71d808a80830034001854b00760014004801f01ea013c0db8041008e05940248cf90122041c62d86450c4a014466e803f0902263447d871506f20d2c6a68ce680a3001401d81650012007c00680f5020e191c31a804f00a207bc6778c3d01a200f402e4051800a00ec0b280030012007c00680f5009e02440838c5b0c9225040f78ce7187a01dc01e862a8093011c0b280f501f5011e2a5801f01ea2d2c07d8323023e058c35c85bf0cb2064a020c03b0006170402781b7001a0014020805f0b82152c08f8b48808300ec00185c1009e06dc006854b000a0104023811f1a222c7a023c5c100bd010601d80030b820034002804102ca05841608dd7008200ec00185c1001a00140b28a73008e07bc2464047809e06dc01d80030b8201040238005001a05940b082c1001200f451a8227001a000c2a580050012007c07a821f043a12d40378e96808f0014001803b001a05940b082c10012007c13786770c7e07bc3e889111b6201bc0678098808300ec001804f036e00340028009053617042a580f50abe011c39d873f01e21cac69f8f4d058a2d1c376854b088a3b841f889ad168612ec5f887150a3213cc24183f68007000c0278049000a00ec02080a916c9012601d804f00060104006826f04d601245ac83b91bad01266338bdf1e350106001804f0082277c6338035000a002400f800d01ea2fb468581ef03fa311c689803d02190106027800314fe0652001c1fd00061e0c0048003009203740ca82fd008229e440289b88093000c0fd80510f05000e01d8009001a013c00280d7019e01245a68b5f08d207f45b1851d16b200dc5a8800302e224dc590404983fa032c01a8005001a03d402781b700f633ec1b38d09010a012203dc009009e06dc06589df01ae00ec006800500f6000c158816b067a337c2ef836719fd01ee62e8c6506ce318407f8f1d10da38c4373816a800712f4161851d019a035406b801f007e1c8438f80030cf2189403d812d011e08444c68307045a1b9201dc03b04de07ec0278cd9198e11a45018005001a03d41b983671682333c01a808500ae0126050815f01f500ee1378005001a002403e803b009207f4661404984de00140068009009201f401d809506e232fa04aca43006e05b203ec04900120034027800504de33140d18093198a04642a580f502be02540dc84d70736007c0f58037082a332466a83f1007e3d0c6b3404984de013c02489fd140200342a580050012007c07a8cc501b607f466b80470e9a068c4d587b50bf21ae4097812d01e206ec7a6404983fa0034002800904de00ec137804902be2ce4053803500fa38ec137857b197d01f625e826f1986119c006854b000a002400f80f500f900ee00f803b039627e2053cb3900f2314a01dc4670a96007c06085850f6a16f42dc86b900761aea024c46704de029c02481fd198632fc28d80050012007c00680f504de041c32381ef0c52084c619404983fa119c02484bd014e00342a580050012007c07a826f1672330c03ec0b1197a01f40f78c32816300d41378cc3008207ec28e80b113d232ea058c057010a0e0c05080e9080a0d6203ec07d1d2d029e00681a3000901864fa803713e501260068005034609bc59c80dd18a50026024826f001207ec568800504d60dcc1b38a8915a600d471d815f00c100260248005001a03d40fd826b014e05145728ab9005a12f405881070c8a19e4078854f001102c60a28165152a2b940af80350161051623385c1028a29cc688805f02be2a0c01a83671c762aca0a2cd111561029e02481fb014e2b9406e83731529029e024800d0a96119c2e080a70e76157a053c04903f6001437680dd014e2a2c4a58ade814f0dcc1b38a8d135a0fc46b38a8e809300340fd804f000a09bc57b8ad715c6029c55b81450e06191437680dd009226b41f88d6715e1029e02781fb15ee0014571800d04de2b5c16180911e9a2a4c34980350c961c0c0af80a71c762baa0a2c15f02ca01e4549411f805a0302058ce3b06ce2bb203cc0350641017e0128165013900360fe826b03f6013c002807900be32545628c81001a11843a686b90dda1b0432686bd0e62324c00f80f7088a35b43ed83f102be16dc21a841480bf09ac08f81fb000a02c456189c718fe007c02b805f06e62c9202fc00d0b82119c01a805f010a02840af88bd192102c6135811f03f6013c00280b111421d4c02b8035157a00b400685c108ce0d9c55f80850142057c45e8ac0816309ac006811f03f60014058804100ae147463e85c10a92252c07e8b23097a277c62440b1800a007c135800d023e1704058411f84d600340fd804f000a09bc6388abb023e120c0f78c2a823f31b400f8c7308ce3c12058c461008e0c8c22581450d7501e6135804f00f23204135807918f631fc650851b04d609bc636800d01ba312425e8bf10e5a1cc44b38c7c80f30014135800d03f6161435c86ed009e1fbc137807901ee152470d80fb0f6a02c4095815f02b615fc64685a1088a0f3c1f883ef023e0d84642411f806a36a404280ef014102c60068549005a03042e0836d18dd01e6135804f19260db4644403b834626ac0ce80f11e9a051c69f854b01ea00b405882cb097a1c5401d811f08fa2d9a01dc03b00f2188a058c567060a044407a802d0d46)))) (q (q (ReplayFast.packedGroup 6 0x74012c02511dd018629985cd09d501260e58a4e808701cc525802588323ea2004c073003a002c03a8009011200940248a0d008628bc21a807700c2059420d8419107e10243e8407781fe0e2c21a84191af2174400388bf17c603d42b9404980160074039808906d201dc03a841f0836023433486d3069e12d4024408d811a0222024c773129e11dc024408d86d2106c3798d671429022603a88e9011219a4369839511b2132c024870508ee2342044c41b0de6359c479400980ea022400488f681130224529800988e614c444480090b1a3b941e8809481130da403b8a1d0a62107c20d886911ca16dc25a85d5069e15fc18d86d280eb23bc5258369013d01ce00e800b00e623bc04f807514be02342e385cd005213240218a33011219a435e87730e9a257445a8477071a012c086408d899213b423b895d011219a449a40898de6022203ac4c900c61dba039c43500e613ac0578419078a02cc7208eb1041101ce20c807310510126057841f083a106427484ed0a6601242d380f110620ecc41d4049883e106c20c8833076620fa021cc771af60caa00ec043083213ac00e897f080620a200ec075011a038c00e804309d6106402480e91c62082402b88108093107c20e83b500910236525801d13620e5436986f30016022660e8a5a80eb010c27580a5083610640ae40438086001c00e841900ea03a471880a501f210aa03ac04300e70ecc20f841d00930f74418404382460074003841f083202bc41a8e3101da10aa00ec0b30832007402188450f0e092402e84eb05f6206a021caef00b90076057841f0832208c41483b30c36055a005c41b0832044c540800b1206007402e845d10510076005890302262a045148a65003a144c02188c5083e14c453d8171148a005c23189bb067a01242ba816b12ea26740f78884803b29940898a810016240c00e80df09d602bc7208eb102d5012653281131502002c4818a29008623142388139128a291433180d30d860e5452c401d8166037a005c14514b2044c5408a65001601cc522401381d2238421d80cc8017004c4ba814514b2010c462801d02262a0401f815f0d9601244dd8075001629bc07b800e809311dc26480b303b2268c27640139452051452c8a65002626ec4a08a45008623142388138802701d40a28a5900862314514847114de01240968043118a044c5408a650cfe26cc1c1899d0026376c0998a7a8093051452c8043118a007453280f70112012401e816d1489022660c80f71e85010e0b18a6502262a04021808d14f6022452c8a29023a25d4017874513760e5477c86d482c7240c0448a59028b0da4514408d891600642988401078a0f8c59a40898086044c5408a6500e726cc1c18089011a01ca08ec043009629940898a810066047452c84c913660e0c43d808900e701cc0744043948a010c4ba811d14b207c420f841d133a1b3421f89ba823b044c5408a651452000c019841d08320da4481801701c63cbc08380bf121204741f484ab102d010e5228a29083e10740b18a7b03f226740218485028a0cca0b1ca4514520cac0a2c6250d7205d2096c1391489044e0b18a6502d229641c1814512ea136420f8419025a231412e81ff14f6218c28e811310c905b633f899c82d30d9c5144163948a28a40a28975083a003c0b186b90c4a363c195899d03e629ea0b1c02d02c311a4191412d825a28a20afc41f083a1ba20a2c1451451056e0718148828b003c53789450cc61bb460c4139805e107c20e803f03921bf4196412d88d2008c0078a6f183204a637988c8824b0a3c14581e481fb368422a8da1138203f2091c61b01b90466018805e8227186c29c40dd815e055a039c44101b900260048072821b00240b440578012015a02ac00900a9042600482ae820f002436740fd8012049207dc009118d02d600480b481eb00242a840f180120682075c00905d9037600488aa81b700241e940d58012284a066c009067d030600489dc8163002449740a780121502050c009027102760048424813700241bd409980120d7a04ac009032d02460048112811f0024084408b8fce1e0c123882a80fb063c370407b8012109a028c6db04a60142006c1870e161d2c27c870f0e0e106430082a10592159c08886a90a4a3b74698800d0136120c24f85990d29017e004885280bb02cc052405383120e1c1c0405184ea000c138404f803203aa023c0af1db639040b54041874e06b201dc5d117ed0036183857680130c3c184816a800b02bc373400383fa0034001854b00760014004801f0082011c23385c1009e047c028809d0abe057c39d80790dda147407e84b518aa36841f88d6718ad01462e084670a960b0c25e81290e521cec26f8559093a1a52027c04f0076000c02385c1001a152c08f8004809f00ec001804700820034002804f1e9a1a3c39586ab0cfa1704233816102be01e41758c59097a137c1228210809f010401d800d0586037462c4047808200d4001800d000a011c027806f00a23d34349864b11da1c0a028c00d0006152c01d8005023e0b9c0d1404f8006001401d8009003e00340278051007a014c0788f4d058603740f78c2880a71ae42c2405181ea188c31586450e761a440294049807e048a023c0050006003402080491e9a03c4027803b008e0022024c03b001a013c16180dd18b5) (q (ReplayFast.packedGroup 6 0x50c00d802301d200ac28881c90cd6192c33186ed003e02041c38cf500fa14b429a84ad094e0214480809100a20d4401c845b194a026403b40818046018c67a8001086a006c0a185110392199c395851301d214b425684a719c612ec1b5813517e22d1c2db8cc1005a05cc1cc818911f1008e00d814300c6008a034c54308b50146042835d096a116409a85b7082a03ec0b7814c80730ff41a880a1010100b6000843501d20e2c2538be3000e025a011c02f0a22234a00fc5491aca11246b683f112f1006e00084350a5a14d403181430a22017c25684b1094e006c01b80e906f2007c0168b6f152e00fc0118050805b129c03184b1095a017c0a180010a6a14b400d801f086a03a41bc80370a2200b404a8039181e2aa401f805186461ae436086250c760cb403488a2807310d40288038812b00b45578c1306461ae436086250c7618b435f81f717f100e607b803901d1014601685110251007e0038aa5003e3e14588401f96da301c552801f006e303421a80e9070e0d141cd8093010a0dd448086d701221bfc04a83ef0256053c552801f068a0fc472580fd13f601445f44095810a24040488c0106f20f3c2f8860707b22f9471880fb0d9a242c0ac8bda8037000429680630286144402f84b1094e001c2898a91012a2db46038c0d1816300c2a480f70976006c1e783cb0de21cac5f88f2917f5006e5b680f70a922a9400f8c03086a03a41f7801b18020e642fa81f717b61214407865f06921bd46b34095800210d4074806302862a4425884a7000e02541b38c1718362dc404e83ef1db2006c551816a803710d400d80e8813b001c1e785a10dda1cec4b38f2917f9025603181430a222ddc01681290129025e07d80a4812b018c0a18b77184203dc6138001086a03a42588039888a16841f883cf07de050476c816a80372f8c1c5801b1dc500060318143013e00046058c05133e050c0008063094e02545f180dd0c36183c30e80af132a001c04b4001813e017c00080210f5d000604f84a7012a2f8c25880dd0c36183c03181430a22017c0e486630cd61bb431c807d000233c467e800f19ee035c07b8039079e0f241f8836310f2027467440399dc60fbc01c88ac800312c402f80dd0c36027c03181430a22072433186ed00fa199c34484a7012a2f8c192860f095a144c0008bbd177e2f0c06b82510a92035c0e486630dda126c1b18b571776028c1e781991dc600e450f40a3878e0fc41b8809d160500060e486670d1219ac32586630dda19a424d80a319d633d406b8363049e00046718227026232940fb8c390452315c6f68f0b04c2043a051c54901ee028a03eca9b15be01f4572409f8d02129c04a8be301ba186c307861d015e018c4ca8143000e027c04b87fc813f129c04a8be301ba186c307861d015e018c4ca8143000e307c1b38c15012f133404e84091216376c77183e1012d0276042841506b20e3c07d40958962037430d861d015e018c3a181430a22017c003816b1d521e4404e81e5012a29540958d24813b12c406e861b000e1e4430e816b028607dc0ef807f0865025675487651a9a2b7404a8588812f102424383b103820ff404740958f5604f2046c27305e60272044c6670d12093c1288227034901f607b85491b860f2c034c12b1a65017e03180890e8607e410084b1000e017c1c289ff052e0fbc0c78da30e45017e02f808903f212c403184a70e86001c06e861d0c360fbc36f8e9d00fa354a02fc089040204dc09d8ed900d2018c258800700be01fc42d4089840210d429a81f903fe12c4057800701123b6400883ef070a066c04e8272811305ac0fc8435022d020e003802880ef04c44b98ee880eb1ea441687f90db220a2039c80b033e20ba014c03100510146144828d040500260048e948097002438c40498096082a021c2b711d500ce2778140804b1db40d480250e1610ba012c0250ace0a8408886030ca21a643a58ec1050a149402c81d3093602e2012c7810542367470082e10e161a64028401d96b614745ae401b81f6242a009c4c905722fb2005c3830096004a004c00b00120094511801d006605cc4f685c1003610d420d8419107e102c42440338066009400e891d001600d44a7841b038a2852019c025003a24740048a230016106c50a8d670de21bb4368873b12ce27b404189a7072a38ec5064025803a006c012803101c600a67978137020d009600d8009001600940e58029147200dc024836714d900a60058025039624b42c286b90c4a057c45b4025804600b4449401d803a009200dc09f00160024531802912ba296c017801a80530074477800b0012298c52d8035183a1bb41b3873b1496259c0428d7f13e9007600e800914c60dcc04f401d803a0dcc021800b003a119c5068073142a152460e86ef0de61a3421a80e90706281c0148987006626b44d384bd089a12040f98a1c8067010c5068435001600740748383070e01cc1fe818306a6101c20e8419081200cc43f87df09ba025c43e80070f2d00ce5038a15183a1bb439d86ef0d1a1bdc3268549006605fc1ed8475123a28744cd89bd13da09bc4e840338052261c20e808f03e613bc50e8033066222a2039c01d0016253c50a80270037006c60e404386d60072014c41f083a1ada00ec00914460024014800b039629b2004c01d0012247200ec04306d2) (ReplayFast.packedGroup 6 0xa9414d80c70046008400f800e804706240e981a705ba19d4011802710020ab440d40278db21fdc3fa82e50b35008e2488848803f00740578001002e03cc3078003054a007c02c80210046201c3b187b68047005c00e80210006007c02c80c3031e060405580af000203cc30782b103220a940138023162e1d8c38687f70c820ba417280d90fa21fd4049865a8047308c136865b0046347a013c017003a0084001801f00b20a94158829b004a004e00987a6804b1d8c2cd87f680430a9440080310f6100761588019802e006415b894c803300dc00b850d05360ad415280030322006400e802500420b842cf881d075e0ddc35484c10e16074c02c874b040e126c2924021802e00b457981d31d3a346a00ec02b0ef900667ce87b2802f005c20680af073e006434381d305ad00660578021073e005c1f38ea100d6090c0138b5305c200e200bc21b015e0e7c34381d3002e0b5c00c8065002e00ec057868703a60e7c035800701de20b4415882f0602208c764847f0d3610141a388268033005c03280af073e0fd434381e103a6008403580070032019c0fa882b06020b5c60882e108fe06f4071818a802f01941f3801d00ae0074057868703c2390401f88391ac2005c1068035008202ec73d808f02a210240194041807e02bc00e88391c82005c020403f8366009c75080af073e01ac01f40178b22005c2c68292808301e4106403f848600f623f8b52804f001c14c401d9d4200ec0578687073e0084003822703e207d4020803f01c20a6400c8111019600f40bb8c11003a0a740138709049500fe03580af0d0e07d403381f11d42078405d839f007d010603580af0d0e07d403381f11d42078405d839f01ce00fe13b827307be198405a80ea807b01640038845103a02dc1c9403b815e0e7c3fc403982aa010a01bc6050c022072018c2b1015e000c000801f01e6186c307842b1aa606040c7803102322442018c81b10ba167a017c0af000e0004079861b1052001c15a8003053600943d4802d8df62bca015c7f70492200a014c0010bd9006e15884c28017104c00d802b0ba216dc01680ff086a0f142038277001611dc01483d101ca25fc01a80a70216036a016c01b0ba2171c2db840d080e002c01480a500ba25fc08d8277015e00d463c8f5b17b2133c64e4029966e2cac5988549023d006e00d85d10056024c206827708ee13a401484c917b2140200dc5d10056173400d802d17ba104c0ec8ee508a603fc13b847707a213a40b384c9021230b2016c413005a15fc2e885b7001602a464f883d193500b620981d900d61ab2015c4e10036138c01d816b11fa02f407f401b8b9a171c04d8473003601ec29483d08053114c77283d109d2029c2648a670295008e01887fe8037000425940178b6201ea009c7390f61002e5d08013174e006c5d5800b0a62005c57f83691b3e2e92005cba900362eac0058a99002e2bfc0098ba7019e0da45d28881007e00a200bc02b00362eac00b8b9f00262e9c005803508ee02fc0c683c3015e01844848b850162178c16e802316f6082c0f2822910d21f9420981268047178c1e1802301ca035414780c08047178c0268107156a04940ac401b8036008c01684471752058435d862900262e9c2dd802880471a045b581f3005a2a641b38ba506e62bfc3408b6b006a02145bd8921004500b61b98aff00262e9c1b3815b174900a601b8ba280272e8401480130a462ea2009c02b002600b45d5800b15322bfc068839b009e1e0a016c521005100ae3408b6a805300a45b5802f08e20db45d5800b1532035c04481c880530dbc57f8013806a0db41b08bab174a11dc009400b815e002c239801903f200044e1823d0115002e5d08ba900162e9c0ea802a80172ea45d0802d0a2600a40f88b7b01062bfc1b48ba5087e002c5c28ba304520102014cba9005a001c2898ba116d608140be8ba30cfe2e941b4802915fd00b65d084eb010e2bfc1b48ba5099213a423b8f1480570dbc1b08aff02922e92011c03d08d221ca00dc36717490056172873880230a6c1bf801104aa000408a829b06fe05aa008c0010046001c14d8b190a5602b42b886150826004423b862709920f9c07480c5041601b400a801a8023083413b80110119008e000829b122900860598e40803f0004103401b808a0e6200ac001000e012400a400f804a1df2000c14300be12c403180070a26144400084350036008c00f8bbf1536003c5e185490042072433586690cce18e439886890eaa00ac2818b03006e033c5dc8251007e0c4402d812b16160482015c01f0046006c007806317862efc2a4805f153600840a18511000e072433487310eaa3ca45d7401f803600ac00084350a26018c0a1802301d214b428884ad094e007c67e8cf701ee00e45ac8ce9005a12ec1cc813500a616dc0c240398046007c67b80f700c633f400084350036144c258805f028600ac28881c90cc61bb403e86670d1219ac31c80e90a5a14d41cd84ad094e00dc1c38cdf007e188c03789010122158c01c805107e20d4403483cc807300ac0038513075a2d3402d8251136a04c409788dd0e721e6200fc001086a006c011849b00c612c402f8143005614440e486630dda01f4335864b000e007c040803719b600fc01c8b47019e040c095813116161c7201cc001086a144c03184b100be))) (q (q (ReplayFast.packedGroup 4 0x4e03f803c801f00140b585af09b2204c414882f1422202a002c00f0002001400c837f03361f440078001000a00646d1861d01ba0e6c482878300e620a2007c00f0b0220a2007c021002610a468d800f01161ea441680030e220402010c0130852346c15981b50c320604057808b0fa208fc482822f041e0092009c2b11b462414589800f01160ea4414882f0fa23a747188021041e2c7415986a70026202a007c8cb1ca20aec30f8613001e241c17787d101160ea4414882f10162bd4718400f9ca2184c2fb861f11960afc177808b1056208c4148783105e20b4405871109ee10c4181859d001e1fe2012c82f0d4e202a010c1d30116077c03a400f8ace003a00dc01b003d00760d581af0f0d00660648021003a0ac400c4021804a008423980548043015c0598020804b00944e1802100ad009627586111dca04141e880910b1e222402a402383a60a02010c1f505623de40b5401f802e05aa00ec2b10166011a00cc0191569004e177825a801f012c3834003905a007400085130536005c11380af05620a9400180f3032217dc00782e10042007c009402190021ce43fb401f8b3e194c40d824d004a1b647a48684801f20a4152801d001e354c0e9801f0db21fe200fc1d3003a0a9401787a2801f00740578001002e03cc30785d90562) (ReplayFast.packedGroup 3 0x4fa007c001000a05ac08a8505001e204c3c1847f10521f4441785ff00220eac0bc87390042016412180e90bae03141054011800214ec2a9839b0025003e007815305e60004002816b022a204c3c18829105e00741d58e6b0e161a6400888bf0bce09da008c7f902d6141400084a10a76154c68f80e900fe20b412980231d39003e012800f000a05ac00a80e91d3a07840638813105220bc40582c705ca099439c81b1002100560128001000a05ac08a8981102601fc414882f002a202a012c00502d60e6c012400f800a05ac0078021004b3a645ec4021800200140b58981022a004a007c001000a05ac08a839b001e)) (q (ReplayFast.packedGroup 2 0x1ac3d482b11b4620a40d480170fce2c3c4168811105e001c415871b0bb60b840c3800d0e0e1fe4177880b0b3a000c0a3822b0011000600080051db5000e53a89a4800300140b580010016006415a82b70a7600a41cd800280170004002816b022a14140078a4d00e201fc005400f800a05ac000800f086a) (ReplayFast.packedGroup 0 0x2006c000801f00062c4c3e840038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24682 : (runProg 6 (evenMask 217) (s24682,get4 s24682 0) p24682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h84 h86 h88 h90 h100 h102 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u38 := (R (R (R (R (R Z5373 u22 22) u36 36) u86 86) u100 100) u102 102)
  have good : Claims4 f s24682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5348 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1016 84),Z6527,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z7248 u98 98),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z225 65),Z5863,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1363,(R Z6711 u122 122),Z1363,Z1363⟩,⟨(R u49 Z2597 49),(R Z7595 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3525⟩,⟨⟨(R Z480 u26 26),(R Z6098 u122 122),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6890 u74 74),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2837 127),Z7800,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3735⟩,⟨⟨(R u79 Z744 79),Z6248,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2002,(R (R Z7067 u74 74) u122 122),Z2002,Z2002⟩,Z3075,(R (R Z4788 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5372 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z6562 u98 98),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7281 u105 105),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3316⟩,⟨⟨(R Z295 u102 102),Z5978,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1404,Z6748,Z1404,Z1404⟩,⟨(R Z2669 u20 20),(R Z7644 u98 98),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3591⟩,⟨⟨(R u79 Z551 79),(R Z6134 u74 74),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1657 u88 88),(R Z6945 u122 122),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u24 Z2875 24),Z3794⟩,⟨⟨(R u15 Z761 15),Z6302,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z2034 38),(R (R Z7108 u74 74) u98 98),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u63 Z3140 63),(R (R Z4937 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5409 u22 22) u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1180 u88 88),Z6596,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2498 108),Z7374,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3395⟩,⟨⟨(R u79 Z341 79),Z6024,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,(R Z6812 u105 105),Z1447,Z1447⟩,⟨(R u49 Z2718 49),(R (R Z7691 u98 98) u105 105),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3641⟩,⟨⟨(R Z612 u74 74),Z6170,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6991 u122 122),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R Z2911 u88 88),Z3847⟩,⟨⟨Z810,(R Z6412 u98 98),Z810,Z810⟩,⟨(R Z2080 u102 102),(R (R Z7134 u74 74) u98 98),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3195,Z5008⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z5747,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u90 Z1268 90),Z6644,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2543 49),(R Z7467 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3467⟩,⟨⟨Z390,(R Z6063 u98 98),Z390,Z390⟩,⟨Z1500,(R Z6845 u98 98),Z1500,Z1500⟩,⟨Z2781,(R Z7741 u98 98),Z2781,Z2781⟩,Z3684⟩,⟨⟨Z677,(R Z6210 u105 105),Z677,Z677⟩,⟨(R u38 Z1925 38),Z7034,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R (R Z2991 u26 26) u42 42),Z3880⟩,⟨⟨(R u84 Z949 84),Z6482,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z7187 u122 122),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R u127 Z3252 127),(R (R Z5314 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5352 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1020 84),(R Z6536 u98 98),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z7254 u98 98),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z233 65),(R Z5915 u98 98),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1371,Z6720,Z1371,Z1371⟩,⟨(R u113 Z2622 113),(R Z7612 u105 105),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3547⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z6104 u74 74),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6895 u74 74) u105 105),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2847 127),(R Z7816 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩,⟨⟨(R u79 Z748 79),(R Z6256 u98 98),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2009,(R (R Z7072 u74 74) u98 98),Z2009,Z2009⟩,(R Z3094 u44 44),(R (R Z4796 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1130 24),(R (R Z6567 u98 98) u122 122),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2454,Z7305,Z2454,Z2454⟩,Z3320⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z5991 u98 98),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1424 90),(R Z6758 u105 105),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u84 Z2682 84),(R Z7650 u98 98),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3598⟩,⟨⟨Z562,(R Z6142 u74 74),Z562,Z562⟩,⟨Z1783,(R Z6970 u122 122),Z1783,Z1783⟩,Z2886,Z3810⟩,⟨⟨(R u15 Z765 15),(R Z6312 u98 98),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z2044 38),(R Z7115 u74 74),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u127 Z3154 127),(R (R (R (R Z4942 u22 22) u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5414 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1202 24),Z6602,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u49 Z2514 49),(R Z7413 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3417⟩,⟨⟨Z349,(R Z6030 u74 74),Z349,Z349⟩,⟨Z1470,(R Z6819 u98 98),Z1470,Z1470⟩,⟨(R u113 Z2732 113),Z7703,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3649⟩,⟨⟨(R u15 Z622 15),Z6186,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1880 38),(R Z6998 u98 98),(R u38 Z1880 38),(R u38 Z1880 38)⟩,(R u49 Z2920 49),Z3858⟩,⟨⟨(R (R (R Z887 u17 17) u20 20) u22 22),Z6442,(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z7145 u74 74),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,Z3212,(R (R Z5073 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5775 u36 36) u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1315 90),(R Z6663 u105 105),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u49 Z2547 49),(R Z7568 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3493⟩,⟨⟨(R Z400 u88 88),Z6071,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1516,Z6860,Z1516,Z1516⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7747 u98 98) u122 122),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3691⟩,⟨⟨Z705,Z6222,Z705,Z705⟩,⟨(R u38 Z1931 38),(R Z7040 u74 74),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u63 Z3037 63),Z3885⟩,⟨⟨(R u84 Z953 84),(R Z6492 u122 122),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z7217 u98 98),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u127 Z3256 127),(R (R Z5319 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5361 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z6543 u98 98),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u110 Z2390 110),Z7262,(R u110 Z2390 110),(R u110 Z2390 110)⟩,(R u127 Z3293 127)⟩,⟨⟨Z244,(R Z5958 u74 74),Z244,Z244⟩,⟨Z1388,Z6728,Z1388,Z1388⟩,⟨(R u113 Z2633 113),(R Z7620 u105 105),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3559⟩,⟨⟨(R u15 Z518 15),(R Z6112 u74 74),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1606,(R Z6907 u98 98),Z1606,Z1606⟩,⟨Z2855,(R Z7832 u122 122),Z2855,Z2855⟩,Z3763⟩,⟨⟨(R u79 Z752 79),(R Z6270 u105 105),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2024,(R (R Z7081 u74 74) u122 122),Z2024,Z2024⟩,(R u108 Z3114 108),(R (R Z4860 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5391 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,Z6572,Z1148,Z1148⟩,⟨(R Z2478 u46 46),Z7336,(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3327⟩,⟨⟨(R u15 Z315 15),Z6000,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z6783 u98 98),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u84 Z2691 84),Z7665,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3616⟩,⟨⟨Z579,(R Z6158 u74 74),Z579,Z579⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6976 u105 105),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2897,Z3823⟩,⟨⟨(R u79 Z785 79),Z6323,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2055 u36 36),(R Z7119 u74 74),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u127 Z3165 127),(R (R Z4948 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5441,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),Z6618,(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨(R u113 Z2526 113),Z7432,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3434⟩,⟨⟨Z366,Z6035,Z366,Z366⟩,⟨Z1481,(R Z6829 u98 98),Z1481,Z1481⟩,⟨(R u113 Z2743 113),Z7715,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3665⟩,⟨⟨(R u79 Z646 79),(R Z6196 u98 98),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1911,(R Z7008 u122 122),Z1911,Z1911⟩,(R u113 Z2953 113),Z3864⟩,⟨⟨(R u90 (R u84 Z905 84) 90),(R Z6455 u98 98),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R Z2212 u44 44),(R (R Z7157 u74 74) u122 122),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u110 Z3223 110),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5785 u36 36) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R Z6672 u105 105) u122 122),(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R u90 (R Z1337 u74 74) 90) u122 122)⟩,⟨(R u49 Z2551 49),Z7585,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3500⟩,⟨⟨(R Z405 u88 88),(R Z6078 u105 105),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1530,(R Z6872 u105 105),Z1530,Z1530⟩,⟨Z2806,(R (R Z7753 u98 98) u122 122),Z2806,Z2806⟩,Z3701⟩,⟨⟨(R u110 Z713 110),Z6228,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u38 Z1940 38),(R Z7045 u74 74),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u127 Z3051 127),Z4740⟩,⟨⟨(R u84 Z999 84),Z6500,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2295,(R Z7228 u98 98),Z2295,Z2295⟩,(R u127 Z3260 127),(R (R Z5325 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5368 u22 22) u86 86),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1064,(R Z6557 u98 98),Z1064,Z1064⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7270,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z268 u22 22),Z5964,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1393,(R Z6736 u74 74),Z1393,Z1393⟩,⟨Z2645,(R Z7632 u122 122),Z2645,Z2645⟩,Z3575⟩,⟨⟨(R u79 Z543 79),(R Z6128 u74 74),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1653 u88 88),Z6915,(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2870,Z3771⟩,⟨⟨(R u79 Z757 79),Z6286,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,(R (R Z7101 u74 74) u105 105),Z2029,Z2029⟩,(R u63 Z3126 63),Z4899⟩⟩,⟨⟨⟨Z88,(R (R Z5396 u22 22) u86 86),Z88,Z88⟩,⟨Z1174,(R Z6579 u105 105),Z1174,Z1174⟩,⟨(R u110 (R u108 Z2493 108) 110),(R (R Z7356 u98 98) u105 105),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,Z3357⟩,⟨⟨(R u79 Z331 79),(R Z6008 u105 105),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1436 90),(R Z6792 u122 122),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2705 49),Z7685,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3632⟩,⟨⟨(R u108 Z601 108),(R Z6164 u74 74),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1811,(R Z6982 u98 98),Z1811,Z1811⟩,(R Z2907 u88 88),Z3832⟩,⟨⟨(R u79 Z790 79),(R Z6346 u122 122),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2076,(R (R Z7128 u74 74) u98 98),Z2076,Z2076⟩,Z3182,Z4953⟩⟩,⟨⟨⟨Z141,Z5629,Z141,Z141⟩,⟨(R u90 Z1262 90),(R Z6627 u122 122),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2534 113),(R Z7450 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3458⟩,⟨⟨Z375,Z6043,Z375,Z375⟩,⟨Z1495,(R Z6838 u122 122),Z1495,Z1495⟩,⟨Z2753,(R Z7732 u122 122),Z2753,Z2753⟩,Z3672⟩,⟨⟨(R u79 Z658 79),Z6204,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7015 u122 122),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R Z2987 u26 26),Z3874⟩,⟨⟨(R (R Z939 u17 17) u20 20),Z6462,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u108 Z2225 108),Z7176,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3248 127),(R (R Z5086 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5853,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1341,(R Z6706 u122 122),Z1341,Z1341⟩,⟨(R (R Z2593 u98 98) u122 122),(R Z7589 u98 98),(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,Z3517⟩,⟨⟨(R u1 Z426 1),Z6092,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1539 90),(R Z6884 u74 74),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 Z2815 63),(R Z7766 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3716⟩,⟨⟨(R u15 Z732 15),Z6234,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1977,(R (R Z7052 u74 74) u122 122),Z1977,Z1977⟩,(R u127 Z3062 127),(R (R Z4752 u22 22) u86 86)⟩,⟨⟨(R u84 Z1006 84),(R Z6511 u105 105),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2319 u46 46),(R Z7237 u122 122),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u63 Z3265 63),(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5349 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z6530 u122 122),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u110 Z2377 110),(R Z7249 u98 98),(R u110 Z2377 110),(R u110 Z2377 110)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z226 65),Z5879,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1364,Z6716,Z1364,Z1364⟩,⟨(R u49 Z2598 49),(R (R Z7596 u98 98) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3536⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z6099 u122 122),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6891 u74 74) u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2840 127),Z7801,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3739⟩,⟨⟨(R u79 Z745 79),Z6250,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2004,(R Z7069 u74 74),Z2004,Z2004⟩,Z3082,(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z6563 u98 98),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7290,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3317⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5982,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1413,Z6751,Z1413,Z1413⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7645 u98 98),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3593⟩,⟨⟨(R u79 Z555 79),(R Z6136 u74 74),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),(R Z6961 u98 98),(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,(R u24 Z2878 24),Z3797⟩,⟨⟨(R u15 Z762 15),Z6306,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2038,(R Z7109 u74 74),Z2038,Z2038⟩,(R u127 Z3151 127),(R (R Z4939 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5410 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1190 24),(R Z6598 u122 122),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u49 Z2509 49),Z7380,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3397⟩,⟨⟨(R u79 Z343 79),(R Z6026 u122 122),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1452,Z6815,Z1452,Z1452⟩,⟨(R u49 Z2719 49),(R Z7694 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3642⟩,⟨⟨Z618,Z6172,Z618,Z618⟩,⟨(R Z1817 u97 97),(R Z6993 u98 98),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2912,Z3848⟩,⟨⟨Z864,Z6414,Z864,Z864⟩,⟨(R Z2081 u100 100),(R (R Z7135 u74 74) u98 98),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z3200 u46 46),Z5009⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z5764 u36 36) u100 100),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u90 Z1271 90),Z6647,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2544 49),Z7471,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3488⟩,⟨⟨Z392,(R Z6064 u98 98),Z392,Z392⟩,⟨Z1503,(R Z6846 u98 98),Z1503,Z1503⟩,⟨Z2790,(R (R Z7742 u98 98) u105 105),Z2790,Z2790⟩,Z3686⟩,⟨⟨Z683,(R Z6211 u105 105),Z683,Z683⟩,⟨(R u38 Z1927 38),(R Z7035 u122 122),(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z3018,Z3881⟩,⟨⟨(R u84 Z950 84),Z6486,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z2274 108),Z7190,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3253 127),(R (R Z5315 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z6538 u98 98),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u110 Z2384 110),(R Z7255 u98 98),(R u110 Z2384 110),(R u110 Z2384 110)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z237 65),Z5918,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1377,(R Z6721 u98 98),Z1377,Z1377⟩,⟨(R u113 Z2623 113),Z7615,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3553⟩,⟨⟨Z512,(R Z6106 u74 74),Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6899 u74 74),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2849 127),(R Z7817 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3760⟩,⟨⟨(R u79 Z749 79),Z6260,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2010,(R Z7074 u74 74),Z2010,Z2010⟩,(R Z3096 u44 44),(R (R Z4797 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1132 24),(R (R Z6568 u98 98) u122 122),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R (R Z2475 u44 44) u46 46),Z7321,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,Z3323⟩,⟨⟨Z300,(R Z5992 u98 98),Z300,Z300⟩,⟨(R u84 Z1425 84),Z6761,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2684,Z7653,Z2684,Z2684⟩,Z3601⟩,⟨⟨Z565,(R Z6144 u74 74),Z565,Z565⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6972 u98 98),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,Z2888,Z3813⟩,⟨⟨(R u15 Z766 15),Z6314,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z2045 38),(R Z7116 u74 74),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u127 Z3162 127),(R (R Z4944 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5415 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),Z6603,(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨(R u49 Z2515 49),(R Z7422 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3418⟩,⟨⟨Z353,(R Z6031 u74 74),Z353,Z353⟩,⟨Z1471,Z6821,Z1471,Z1471⟩,⟨(R u113 Z2733 113),Z7709,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3651⟩,⟨⟨(R u15 Z630 15),Z6190,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1887,(R Z6999 u98 98),Z1887,Z1887⟩,(R u49 Z2921 49),Z3860⟩,⟨⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R Z6446 u122 122),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z7149 u74 74),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,(R u110 Z3213 110),(R (R Z5075 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5779 u36 36) u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u90 Z1316 90),(R Z6664 u105 105),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u49 Z2548 49),(R Z7577 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3495⟩,⟨⟨(R Z402 u88 88),Z6072,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6861,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7748 u98 98) u105 105),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3694⟩,⟨⟨(R u110 Z706 110),Z6223,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u38 Z1934 38),(R Z7041 u74 74),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u127 Z3045 127),Z3886⟩,⟨⟨Z960,(R Z6494 u98 98),Z960,Z960⟩,⟨(R u108 (R u106 Z2284 106) 108),Z7224,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R u127 Z3257 127),(R (R Z5322 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z6544 u98 98),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z7264 u122 122),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,(R u127 Z3294 127)⟩,⟨⟨Z247,(R Z5959 u74 74),Z247,Z247⟩,⟨Z1389,Z6729,Z1389,Z1389⟩,⟨(R u113 Z2634 113),(R Z7621 u105 105),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3560⟩,⟨⟨(R u15 Z519 15),(R Z6122 u74 74),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u24 Z1617 24),Z6909,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2859,(R Z7852 u122 122),Z2859,Z2859⟩,Z3764⟩,⟨⟨(R u79 Z753 79),(R Z6272 u105 105),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2025,(R Z7096 u74 74),Z2025,Z2025⟩,(R u108 Z3116 108),(R (R Z4864 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5392 u22 22) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1155,Z6575,Z1155,Z1155⟩,⟨(R Z2479 u44 44),(R Z7343 u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3351⟩,⟨⟨(R u15 Z318 15),Z6002,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1433 90),Z6785,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2694 u100 100),Z7670,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3618⟩,⟨⟨(R Z588 u44 44),(R Z6159 u74 74),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1791 u33 33),Z6979,(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2899,Z3828⟩,⟨⟨(R u79 Z786 79),(R Z6326 u105 105),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2064,(R Z7120 u74 74),Z2064,Z2064⟩,(R u127 Z3166 127),(R (R Z4949 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5462,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1235,Z6619,Z1235,Z1235⟩,⟨(R u113 Z2527 113),(R Z7434 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3437⟩,⟨⟨(R u24 Z369 24),Z6038,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1482,Z6831,Z1482,Z1482⟩,⟨(R u113 Z2744 113),Z7716,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3666⟩,⟨⟨(R u79 Z647 79),Z6198,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1912,Z7009,Z1912,Z1912⟩,(R u113 Z2956 113),Z3866⟩,⟨⟨Z917,(R Z6456 u98 98),Z917,Z917⟩,⟨(R Z2214 u44 44),(R Z7170 u74 74),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z3225 u122 122),(R (R Z5080 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5786 u36 36) u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),Z6702,(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨(R u113 Z2568 113),Z7586,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3501⟩,⟨⟨Z406,(R Z6079 u105 105),Z406,Z406⟩,⟨(R u90 Z1532 90),(R (R Z6873 u105 105) u122 122),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 Z2808 63),(R (R Z7756 u98 98) u105 105),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3703⟩,⟨⟨(R u110 Z717 110),(R Z6230 u122 122),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u38 Z1943 38),(R Z7046 u74 74),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z3056 127),Z4747⟩,⟨⟨(R u84 Z1000 84),Z6503,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2312,Z7230,Z2312,Z2312⟩,(R u127 Z3261 127),(R (R Z5326 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5369 u22 22) u86 86),Z35,Z35⟩,⟨Z1065,(R Z6558 u98 98),Z1065,Z1065⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7271 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨Z275,Z5966,Z275,Z275⟩,⟨Z1394,(R (R Z6738 u74 74) u98 98),Z1394,Z1394⟩,⟨Z2647,(R Z7633 u98 98),Z2647,Z2647⟩,Z3578⟩,⟨⟨(R u79 Z544 79),(R (R Z6130 u74 74) u98 98),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1654 u88 88),(R Z6922 u98 98),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2871,Z3773⟩,⟨⟨Z758,(R Z6290 u122 122),Z758,Z758⟩,⟨Z2030,(R Z7104 u74 74),Z2030,Z2030⟩,(R u63 Z3127 63),(R (R Z4905 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5404 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1176 u88 88),(R Z6580 u105 105),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u110 Z2494 110),(R Z7359 u98 98),(R u110 Z2494 110),(R u110 Z2494 110)⟩,Z3359⟩,⟨⟨(R u79 Z334 79),Z6018,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u84 Z1437 84),Z6807,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2706 49),(R Z7688 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3633⟩,⟨⟨(R u108 Z609 108),(R (R Z6166 u74 74) u122 122),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6984,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R Z2908 u88 88),Z3842⟩,⟨⟨(R u79 Z792 79),(R Z6347 u122 122),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z7129 u74 74) u98 98),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z3184,Z4955⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5709 u36 36) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u90 Z1264 90),(R Z6631 u105 105),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7451 u98 98),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3460⟩,⟨⟨Z380,Z6054,Z380,Z380⟩,⟨Z1496,(R Z6840 u98 98),Z1496,Z1496⟩,⟨(R u38 Z2761 38),(R (R Z7735 u98 98) u105 105),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3677⟩,⟨⟨(R u79 Z659 79),Z6206,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z7019,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R (R Z2988 u26 26) u42 42),Z3875⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z6466,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2241 u105 105),(R Z7178 u98 98),(R Z2241 u105 105),(R Z2241 u105 105)⟩,(R u127 Z3249 127),(R (R Z5087 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5854,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1343,(R Z6707 u122 122),Z1343,Z1343⟩,⟨Z2594,(R Z7590 u98 98),Z2594,Z2594⟩,Z3519⟩,⟨⟨(R u65 Z446 65),Z6094,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1542,(R Z6886 u74 74),Z1542,Z1542⟩,⟨(R u63 Z2826 63),(R (R Z7767 u98 98) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩,⟨⟨(R u15 Z741 15),Z6242,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1978,(R Z7056 u74 74),Z1978,Z1978⟩,(R u127 Z3063 127),(R (R Z4784 u22 22) u86 86)⟩,⟨⟨(R u84 Z1010 84),Z6522,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u110 Z2329 110),(R Z7238 u98 98),(R u110 Z2329 110),(R u110 Z2329 110)⟩,(R u63 Z3266 63),(R (R Z5344 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5350 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z6534 u98 98),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u110 Z2378 110),(R Z7250 u98 98),(R u110 Z2378 110),(R u110 Z2378 110)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z227 65),(R Z5883 u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1366,Z6718,Z1366,Z1366⟩,⟨(R u49 Z2610 49),Z7610,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3545⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z6102 u74 74),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6893 u74 74),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2841 127),(R Z7805 u105 105),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩,⟨⟨(R u79 Z746 79),(R Z6254 u98 98),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2006,(R Z7070 u74 74),Z2006,Z2006⟩,Z3086,(R (R Z4791 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1075 u81 81),(R Z6564 u98 98),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7291 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3318⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z5986,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z6754 u98 98),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7646 u98 98) u105 105),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3595⟩,⟨⟨(R u79 Z556 79),(R Z6139 u74 74),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1765,Z6968,Z1765,Z1765⟩,(R u24 Z2879 24),Z3799⟩,⟨⟨(R u15 Z763 15),(R Z6310 u98 98),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2039,(R Z7110 u74 74),Z2039,Z2039⟩,(R u127 Z3152 127),(R (R Z4940 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5412 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1191 24),(R Z6599 u122 122),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u49 Z2510 49),Z7381,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3412⟩,⟨⟨(R u79 Z344 79),(R Z6027 u122 122),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1454,Z6816,Z1454,Z1454⟩,⟨(R u113 Z2727 113),(R Z7695 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3644⟩,⟨⟨(R u15 Z619 15),Z6174,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1871,(R Z6994 u98 98),Z1871,Z1871⟩,(R u49 Z2914 49),Z3849⟩,⟨⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),Z6416,(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R (R Z7136 u74 74) u98 98) u122 122),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R Z3201 u46 46),(R (R Z5013 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5765 u36 36) u100 100),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1280,(R Z6651 u122 122),Z1280,Z1280⟩,⟨(R u49 Z2545 49),(R Z7473 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3489⟩,⟨⟨Z394,Z6066,Z394,Z394⟩,⟨Z1504,(R (R Z6847 u98 98) u122 122),Z1504,Z1504⟩,⟨(R Z2800 u102 102),(R Z7745 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3688⟩,⟨⟨Z688,(R Z6212 u105 105),Z688,Z688⟩,⟨(R u38 Z1928 38),(R Z7036 u122 122),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u63 Z3024 63),Z3882⟩,⟨⟨(R u84 Z951 84),Z6487,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 Z2275 108),(R Z7192 u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3254 127),(R (R Z5316 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5359 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z6539 u98 98),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R Z7256 u98 98) u122 122),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z238 65),(R Z5931 u105 105),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1382,Z6723,Z1382,Z1382⟩,⟨(R u113 Z2624 113),Z7616,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3555⟩,⟨⟨(R u15 Z513 15),(R Z6108 u74 74),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6900 u74 74) u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2850 127),Z7830,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3761⟩,⟨⟨(R u79 Z750 79),Z6262,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2015,(R (R Z7076 u74 74) u105 105),Z2015,Z2015⟩,(R u108 Z3105 108),(R (R Z4798 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1133 24),Z6570,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z7322 u98 98),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3324⟩,⟨⟨(R u15 Z308 15),Z5994,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u84 Z1428 84),Z6762,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u84 Z2686 84),Z7660,(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3613⟩,⟨⟨Z567,(R (R Z6147 u74 74) u105 105),Z567,Z567⟩,⟨(R (R Z1787 u33 33) u36 36),Z6974,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,Z2891,Z3814⟩,⟨⟨(R u15 Z767 15),Z6318,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z2046 38),(R (R Z7117 u74 74) u122 122),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u127 Z3163 127),(R (R Z4946 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5416 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),Z6604,(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7427,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3420⟩,⟨⟨(R u24 Z359 24),(R Z6032 u74 74),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1478,Z6822,Z1478,Z1478⟩,⟨(R u113 Z2738 113),Z7710,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3661⟩,⟨⟨(R u15 Z634 15),(R Z6194 u98 98),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1891,(R (R Z7000 u98 98) u122 122),Z1891,Z1891⟩,(R u49 Z2930 49),Z3861⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z6450,(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z7150 u74 74),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,(R u110 Z3217 110),(R (R Z5076 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5782 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u90 Z1319 90),(R Z6667 u105 105),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u49 Z2549 49),(R Z7578 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3496⟩,⟨⟨(R Z403 u88 88),Z6074,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6862 u122 122),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7751 u98 98),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3697⟩,⟨⟨(R u110 Z707 110),Z6226,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u38 Z1936 38),(R (R Z7043 u74 74) u98 98),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u127 Z3049 127),(R (R Z4735 u22 22) u86 86)⟩,⟨⟨(R Z969 u81 81),(R Z6495 u98 98),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 Z2287 108),Z7225,(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u127 Z3258 127),(R (R Z5323 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5365 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z6547 u98 98) u105 105),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u110 (R Z2398 u102 102) 110),Z7265,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u38 Z256 38),(R Z5960 u74 74),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1390,(R Z6730 u122 122),Z1390,Z1390⟩,⟨(R u113 Z2635 113),Z7630,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3561⟩,⟨⟨(R u15 Z531 15),(R Z6124 u74 74),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1629,Z6910,Z1629,Z1629⟩,Z2860,Z3765⟩,⟨⟨(R u79 Z754 79),Z6282,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2027,(R (R Z7097 u74 74) u98 98),Z2027,Z2027⟩,(R u108 Z3117 108),(R (R Z4865 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5393 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z6576,Z1167,Z1167⟩,⟨(R u110 (R u108 Z2491 108) 110),Z7346,(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,Z3352⟩,⟨⟨(R u15 Z320 15),Z6003,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z6790,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2700,Z7671,Z2700,Z2700⟩,Z3619⟩,⟨⟨(R Z590 u44 44),(R Z6160 u74 74),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1808,Z6980,Z1808,Z1808⟩,Z2902,Z3829⟩,⟨⟨(R u79 Z787 79),Z6338,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2065,(R Z7121 u74 74),Z2065,Z2065⟩,Z3175,(R (R Z4950 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5587,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6620,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u113 Z2530 113),(R Z7445 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3452⟩,⟨⟨(R u24 Z370 24),Z6040,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1491,Z6832,Z1491,Z1491⟩,⟨(R u113 Z2745 113),(R Z7721 u105 105),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3670⟩,⟨⟨(R u79 Z656 79),Z6200,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1913,Z7013,Z1913,Z1913⟩,(R (R Z2961 u105 105) u122 122),Z3868⟩,⟨⟨Z935,Z6458,Z935,Z935⟩,⟨(R u108 Z2223 108),(R (R Z7171 u74 74) u122 122),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u63 Z3232 63),(R (R Z5084 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5824,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u122 122),Z6703,(R (R u90 (R Z1339 u74 74) 90) u122 122),(R (R u90 (R Z1339 u74 74) 90) u122 122)⟩,⟨(R u113 Z2571 113),(R Z7587 u122 122),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3503⟩,⟨⟨(R u1 Z414 1),Z6090,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1533 90),Z6881,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 Z2811 63),(R (R Z7757 u98 98) u105 105),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3704⟩,⟨⟨(R Z718 u74 74),(R Z6231 u122 122),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z7050 u74 74),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,(R u127 Z3057 127),Z4748⟩,⟨⟨(R u84 Z1004 84),Z6507,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2315,Z7231,Z2315,Z2315⟩,(R u127 Z3263 127),(R (R Z5340 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5370 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z6559 u98 98),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7275,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3299 127)⟩,⟨⟨Z284,Z5968,Z284,Z284⟩,⟨Z1400,(R Z6746 u74 74),Z1400,Z1400⟩,⟨Z2652,Z7636,Z2652,Z2652⟩,Z3579⟩,⟨⟨(R u79 Z545 79),(R (R Z6131 u74 74) u98 98),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1655,Z6929,Z1655,Z1655⟩,(R u24 Z2872 24),Z3774⟩,⟨⟨(R u15 Z759 15),(R Z6291 u122 122),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z2032 38),(R (R Z7106 u74 74) u122 122),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u63 Z3128 63),Z4910⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5406 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1177 u88 88),Z6590,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u110 Z2495 110),(R Z7360 u98 98),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3375⟩,⟨⟨(R u79 Z335 79),Z6020,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u84 Z1438 84),(R Z6808 u98 98),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2707 49),(R Z7689 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3637⟩,⟨⟨(R u108 Z610 108),(R (R Z6167 u74 74) u122 122),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6985,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R Z2909 u88 88),Z3843⟩,⟨⟨(R u79 Z793 79),Z6402,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z7130 u74 74) u98 98),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3188,Z4963⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5713 u36 36) u100 100),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u90 Z1265 90),(R Z6632 u105 105),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2541,(R (R Z7452 u98 98) u122 122),Z2541,Z2541⟩,Z3463⟩,⟨⟨Z383,Z6058,Z383,Z383⟩,⟨Z1497,(R Z6841 u98 98),Z1497,Z1497⟩,⟨(R u38 Z2767 38),(R Z7739 u98 98),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3680⟩,⟨⟨(R u79 Z660 79),Z6207,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z7020,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R (R Z2989 u26 26) u42 42),Z3878⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z6470 u105 105),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z7185,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R u127 Z3250 127),Z5144⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5857,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1355,(R Z6708 u122 122),Z1355,Z1355⟩,⟨(R u49 Z2595 49),(R (R Z7591 u98 98) u105 105),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3521⟩,⟨⟨(R u65 Z449 65),Z6095,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1545 90),(R Z6888 u74 74),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2829,(R (R Z7768 u98 98) u122 122),Z2829,Z2829⟩,Z3722⟩,⟨⟨(R u79 Z742 79),Z6244,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1998,(R Z7057 u74 74),Z1998,Z1998⟩,Z3068,(R (R Z4786 u22 22) u86 86)⟩,⟨⟨(R u84 Z1011 84),Z6525,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u110 Z2330 110),Z7240,(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R u63 Z3267 63),(R (R Z5346 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5351 u22 22) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z6535 u98 98),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u110 (R u106 Z2380 106) 110),(R (R Z7251 u98 98) u105 105),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z232 65),Z5890,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,Z6719,Z1369,Z1369⟩,⟨(R u113 Z2621 113),(R Z7611 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3546⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z6103 u74 74),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6894 u74 74),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2846 127),Z7815,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩,⟨⟨(R u79 Z747 79),(R Z6255 u98 98),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2007,(R Z7071 u74 74),Z2007,Z2007⟩,Z3093,(R (R Z4795 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R (R Z6566 u98 98) u122 122),Z1129,Z1129⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7292 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3319⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5990 u98 98),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1423 90),Z6757,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u84 Z2680 84),(R Z7649 u98 98),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3596⟩,⟨⟨(R u79 Z557 79),(R Z6140 u74 74),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1782,Z6969,Z1782,Z1782⟩,Z2880,Z3800⟩,⟨⟨(R u15 Z764 15),(R Z6311 u98 98),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2040,(R Z7111 u74 74),Z2040,Z2040⟩,(R u127 Z3153 127),(R (R Z4941 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5413 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1192 24),(R Z6600 u122 122),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u49 Z2511 49),(R Z7397 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3413⟩,⟨⟨(R u79 Z346 79),(R Z6028 u122 122),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1456,(R Z6817 u122 122),Z1456,Z1456⟩,⟨(R u113 Z2731 113),(R (R Z7696 u98 98) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3647⟩,⟨⟨(R u15 Z621 15),Z6182,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1873 38),(R (R Z6995 u98 98) u105 105),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u49 Z2917 49),Z3854⟩,⟨⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),Z6438,(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R (R Z2104 u33 33) u42 42),(R (R Z7144 u74 74) u122 122),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,(R u110 Z3211 110),Z5055⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5774 u36 36) u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1287 u81 81),(R Z6652 u122 122),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2546 49),(R Z7488 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3491⟩,⟨⟨Z397,Z6068,Z397,Z397⟩,⟨Z1510,Z6856,Z1510,Z1510⟩,⟨(R Z2801 u86 86),(R Z7746 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3690⟩,⟨⟨(R Z695 u46 46),Z6221,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u38 Z1930 38),(R Z7037 u74 74),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u63 Z3025 63),Z3883⟩,⟨⟨(R u84 Z952 84),(R Z6490 u122 122),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z7200,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u127 Z3255 127),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5360 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z6540 u98 98),Z1023,Z1023⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z7259 u105 105),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z239 65),Z5956,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1387,(R Z6725 u105 105),Z1387,Z1387⟩,⟨(R u113 Z2632 113),(R Z7617 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3557⟩,⟨⟨(R u15 Z517 15),(R Z6110 u74 74),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6905,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2852 127),(R Z7831 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3762⟩,⟨⟨(R u79 Z751 79),Z6266,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2016,(R Z7079 u74 74),Z2016,Z2016⟩,(R u108 Z3107 108),Z4855⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1135 24),Z6571,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z7331 u122 122),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3325⟩,⟨⟨(R u15 Z309 15),Z5996,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u84 Z1429 84),(R Z6763 u122 122),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u84 Z2688 84),Z7664,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3614⟩,⟨⟨Z576,(R (R Z6148 u74 74) u105 105),Z576,Z576⟩,⟨(R (R Z1788 u33 33) u36 36),Z6975,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2896,Z3820⟩,⟨⟨(R u15 Z768 15),Z6322,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2050,(R (R Z7118 u74 74) u98 98),Z2050,Z2050⟩,(R u127 Z3164 127),(R (R Z4947 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5417 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),(R Z6607 u105 105),(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨(R u113 Z2525 113),Z7431,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3432⟩,⟨⟨(R u24 Z365 24),Z6034,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1479,Z6827,Z1479,Z1479⟩,⟨(R u113 Z2739 113),(R Z7711 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3663⟩,⟨⟨(R u79 Z645 79),(R Z6195 u98 98),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1897 u33 33),Z7006,(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u49 Z2932 49),Z3863⟩,⟨⟨(R u90 (R u84 Z904 84) 90),(R Z6454 u98 98),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2189,(R (R Z7151 u74 74) u122 122),Z2189,Z2189⟩,(R u110 Z3219 110),(R (R Z5077 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,(R (R Z5783 u36 36) u100 100),Z194,Z194⟩,⟨(R u90 Z1325 90),(R (R Z6671 u105 105) u122 122),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u49 Z2550 49),Z7581,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3498⟩,⟨⟨(R Z404 u88 88),Z6075,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1527 90),Z6867,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7752 u98 98),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3699⟩,⟨⟨(R u110 Z712 110),Z6227,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u38 Z1937 38),(R Z7044 u74 74),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u127 Z3050 127),Z4736⟩,⟨⟨(R u84 Z998 84),(R Z6496 u98 98),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z7226 u122 122),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u127 Z3259 127),(R (R Z5324 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5367 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1063,(R (R Z6548 u98 98) u105 105),Z1063,Z1063⟩,⟨Z2401,(R Z7266 u105 105),Z2401,Z2401⟩,(R u127 Z3296 127)⟩,⟨⟨(R u38 Z262 38),Z5962,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1392,(R Z6731 u74 74),Z1392,Z1392⟩,⟨(R u113 Z2636 113),(R Z7631 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3572⟩,⟨⟨(R u79 Z539 79),(R Z6126 u74 74),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1644,Z6914,Z1644,Z1644⟩,(R u24 Z2863 24),Z3767⟩,⟨⟨(R u79 Z755 79),Z6284,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2028,(R Z7099 u74 74),Z2028,Z2028⟩,(R Z3119 u122 122),Z4890⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z5395 u22 22) u86 86),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1168,(R Z6578 u105 105),Z1168,Z1168⟩,⟨(R u110 (R u108 Z2492 108) 110),(R Z7354 u98 98),(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,Z3355⟩,⟨⟨(R u79 Z328 79),(R Z6007 u105 105),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z6791,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2701 49),(R Z7672 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3620⟩,⟨⟨(R u108 Z600 108),(R Z6163 u74 74),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1809,(R Z6981 u122 122),Z1809,Z1809⟩,Z2906,Z3830⟩,⟨⟨(R u79 Z789 79),Z6342,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2066,(R Z7125 u74 74),Z2066,Z2066⟩,Z3177,(R (R Z4951 u22 22) u86 86)⟩⟩,⟨⟨⟨Z139,(R (R Z5598 u36 36) u100 100),Z139,Z139⟩,⟨(R (R Z1260 u17 17) u26 26),Z6622,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u113 Z2531 113),(R (R Z7447 u98 98) u105 105),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨(R u24 Z372 24),Z6042,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1494,Z6837,Z1494,Z1494⟩,⟨Z2750,Z7730,Z2750,Z2750⟩,Z3671⟩,⟨⟨(R u79 Z657 79),Z6202,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z7014,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,Z2976,Z3873⟩,⟨⟨(R (R Z938 u17 17) u20 20),Z6460,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u108 Z2224 108),(R (R Z7172 u74 74) u122 122),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u63 Z3247 63),(R (R Z5085 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5834,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u122 122),Z6704,(R (R u90 (R Z1340 u74 74) 90) u122 122),(R (R u90 (R Z1340 u74 74) 90) u122 122)⟩,⟨(R u113 Z2574 113),(R Z7588 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3505⟩,⟨⟨(R u1 Z415 1),Z6091,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1538 90),(R Z6883 u122 122),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 Z2814 63),(R (R (R Z7758 u98 98) u105 105) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3706⟩,⟨⟨(R u15 Z727 15),(R Z6232 u122 122),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z7051 u74 74),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,(R u127 Z3061 127),Z4750⟩,⟨⟨(R u84 Z1005 84),(R Z6510 u105 105),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2317 u46 46),Z7236,(R Z2317 u46 46),(R Z2317 u46 46)⟩,Z3264,(R (R Z5341 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5371 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z6560 u98 98),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7276,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z294 u86 86),Z5970,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1401,(R (R Z6747 u74 74) u122 122),Z1401,Z1401⟩,⟨Z2658,(R Z7642 u122 122),Z2658,Z2658⟩,Z3589⟩,⟨⟨(R u79 Z550 79),(R (R Z6132 u74 74) u98 98),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1656 u88 88),(R Z6936 u98 98),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u24 Z2874 24),Z3793⟩,⟨⟨(R u15 Z760 15),(R Z6292 u122 122),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z2033 38),(R Z7107 u74 74),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u63 Z3138 63),Z4917⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5408 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1179 u88 88),Z6594,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2497 108),Z7363,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3378⟩,⟨⟨(R u79 Z340 79),Z6022,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1439,Z6810,Z1439,Z1439⟩,⟨(R u49 Z2717 49),(R Z7690 u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3639⟩,⟨⟨(R u108 Z611 108),(R (R Z6168 u74 74) u122 122),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6990,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R Z2910 u88 88),Z3845⟩,⟨⟨(R u79 Z794 79),(R Z6410 u98 98),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z7131 u74 74) u98 98) u105 105),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3190,Z4965⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5714 u36 36) u100 100),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u90 Z1267 90),Z6643,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2542 49),Z7465,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3465⟩,⟨⟨Z386,(R Z6062 u98 98),Z386,Z386⟩,⟨Z1499,(R (R Z6842 u98 98) u105 105),Z1499,Z1499⟩,⟨(R Z2775 u22 22),(R (R Z7740 u98 98) u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3682⟩,⟨⟨Z671,Z6208,Z671,Z671⟩,⟨(R Z1923 u97 97),(R Z7021 u122 122),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R (R Z2990 u26 26) u42 42),Z3879⟩,⟨⟨(R u84 Z948 84),(R Z6472 u105 105),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z7186,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u127 Z3251 127),Z5179⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5859,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,(R Z6710 u122 122),Z1356,Z1356⟩,⟨(R u49 Z2596 49),(R Z7594 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3524⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z6096,(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨(R Z1550 u86 86),(R Z6889 u74 74),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u127 Z2834 127),(R Z7775 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3733⟩,⟨⟨(R u79 Z743 79),Z6246,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2001,(R Z7066 u74 74),Z2001,Z2001⟩,Z3071,(R (R Z4787 u22 22) u86 86)⟩,⟨⟨(R u84 Z1012 84),Z6526,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2347 u105 105),Z7246,(R Z2347 u105 105),(R Z2347 u105 105)⟩,(R u63 Z3268 63),(R (R Z5347 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24682 ok24682)
