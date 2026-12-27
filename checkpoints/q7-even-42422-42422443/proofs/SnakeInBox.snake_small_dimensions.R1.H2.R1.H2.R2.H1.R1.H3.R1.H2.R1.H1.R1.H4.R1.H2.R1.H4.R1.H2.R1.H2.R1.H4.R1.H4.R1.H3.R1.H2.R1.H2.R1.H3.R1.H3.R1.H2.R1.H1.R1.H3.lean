import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s26118 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668787241006) (lf 57349) (lf 57349)) (node (lf 56628540137479) (lf 113260972589108) (lf 56628540137479) (lf 56628540137479)) (node (lf 1513271052884099088) (lf 1004418176765280294) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 68727329366077) (lf 936830091722784788) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9731907719) (lf 1080977171206242382) (lf 9731907719) (lf 9731907719)) (node (lf 64325255864371) (lf 136353804124246) (lf 64325255864371) (lf 64325255864371)) (node (lf 1826911) (lf 1004421476776607804) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 9002983975657512042532) (lf 3178773) (lf 3178773))) (node (node (lf 720655664502898824) (lf 79173159125008) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 67623924883483) (lf 1004379691844468744) (lf 67623924883483) (lf 67623924883483)) (node (lf 2040037) (lf 666607516205088776) (lf 2040037) (lf 2040037)) (node (lf 3195205) (lf 134148203774000) (lf 3195205) (lf 3195205))) (node (node (lf 6107144219) (lf 864793387331960856) (lf 6107144219) (lf 6107144219)) (node (lf 56630687948871) (lf 122605479002132) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443662515) (lf 1062926485121531916) (lf 16443662515) (lf 16443662515)) (node (lf 3375481) (lf 1098992666072973380) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335435) (lf 13087719478) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 131952670539872) (lf 12416524455) (lf 12416524455)) (node (lf 16309215443) (lf 105015306240048) (lf 16309215443) (lf 16309215443)) (node (lf 2105595) (lf 6789167521225479897124) (lf 2105595) (lf 2105595))) (node (node (lf 10403029131) (lf 79166716444688) (lf 10403029131) (lf 10403029131)) (node (lf 64324987297813) (lf 7084369475098456277038) (lf 64324987297813) (lf 64324987297813)) (node (lf 876647) (lf 129749620613188) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 9002857875967457067046) (lf 3490079) (lf 3490079))) (node (node (lf 14161191059) (lf 1116971880478933008) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311931) (lf 74773166587912) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906726059) (lf 828737101985349640) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 7674674294856513683506) (lf 3359055) (lf 3359055))) (node (node (lf 221199) (lf 1376284) (lf 221199) (lf 221199)) (node (lf 1630345) (lf 1062930883168428052) (lf 1630345) (lf 1630345)) (node (lf 16712114405) (lf 8707800028486463782924) (lf 16712114405) (lf 16712114405)) (lf 3441023))) (node (node (node (lf 9463472261) (lf 16644595832) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 14362001460) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 134148203995184) (lf 1761367) (lf 1761367)) (node (lf 8658067521) (lf 7305712384087305895972) (lf 8658067521) (lf 8658067521))) (node (node (lf 79174300680324) (lf 837748699420655632) (lf 79174300680324) (lf 79174300680324)) (node (lf 9076653869361651925142) (lf 113256140750900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990851) (lf 972888583004946506) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 828755794488393770) (lf 3309867) (lf 3309867))) (node (node (lf 10182836931262867980292) (lf 11275304984) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 516143) (lf 860277698176778252) (lf 516143) (lf 516143)) (node (lf 7584210991) (lf 7969822176946659196936) (lf 7584210991) (lf 7584210991)) (node (lf 3211609) (lf 8707836078174203740210) (lf 3211609) (lf 3211609))) (node (node (lf 8191210140627507527822) (lf 100059182432284) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509461643) (lf 860290893927120932) (lf 129206509461643) (lf 129206509461643)) (node (lf 2039929) (lf 6789167512429386874900) (lf 2039929) (lf 2039929)) (lf 1116982327450206224))) (node (node (node (lf 11208302727) (lf 927841589735833654) (lf 11208302727) (lf 11208302727)) (node (lf 1369155863667154960) (lf 12483035194) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 53332287348761) (lf 122607895085112) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293443) (lf 7969840206738331500580) (lf 3293443) (lf 3293443))) (node (node (lf 1187857) (lf 100065222246416) (lf 1187857) (lf 1187857)) (node (lf 106115288719529) (lf 1080977168588996686) (lf 106115288719529) (lf 106115288719529)) (node (lf 7449927751) (lf 1098997064119607384) (lf 7449927751) (lf 7449927751)) (node (lf 3277113) (lf 936849882931986480) (lf 3277113) (lf 3277113))) (node (node (lf 18143619751945) (lf 963865983540641816) (lf 18143619751945) (lf 18143619751945)) (node (lf 1153027620231151776) (lf 936825694683004940) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13577312605488510795824) (lf 666609713886167052) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3162467) (lf 9002983986652628320312) (lf 3162467) (lf 3162467))) (node (node (lf 417827) (lf 11678318638) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 1062954526426628132) (lf 61028197556295) (lf 61028197556295)) (node (lf 141303956283577) (lf 7674647256766074994708) (lf 141303956283577) (lf 141303956283577)) (lf 10939531288)))) (node (node (node (node (lf 155655) (lf 105564391891008) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 1116992774421282870) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448465) (lf 1098969576328912934) (lf 14027448465) (lf 14027448465)) (node (lf 14020102025498824900668) (lf 9002920916466635718676) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 11342585993) (lf 117658683703382) (lf 11342585993) (lf 11342585993)) (node (lf 29140480991253) (lf 16643981402) (lf 29140480991253) (lf 29140480991253)) (node (lf 778319) (lf 111055641018431) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 91264028901414) (lf 3326229) (lf 3326229))) (node (node (lf 936836693155233928) (lf 837748701971038224) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916399648923) (lf 860277697908342792) (lf 103916399648923) (lf 103916399648923)) (node (lf 1974441) (lf 738665108900970504) (lf 1974441) (lf 1974441)) (node (lf 3342661) (lf 1098987168514752560) (lf 3342661) (lf 3342661))) (node (node (lf 12550627475) (lf 1116998268757737496) (lf 12550627475) (lf 12550627475)) (node (lf 12027736546106338197510) (lf 1004403881905946644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224480056519836713138) (lf 9002812825677532119052) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3506553) (lf 1099008059235991620) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7158066364012550996100) (lf 13825761358) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342749833) (lf 100067235512366) (lf 11342749833) (lf 11342749833)) (node (lf 1089988771729391762) (lf 105015977410608) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2105535) (lf 828752495148138532) (lf 2105535) (lf 2105535))) (node (node (lf 11476885643) (lf 864770297587499024) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 963865984212058158) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 134155384815684) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 8707755006783841157158) (lf 3227941) (lf 3227941))) (node (node (lf 14161240211) (lf 1116971880747565072) (lf 14161240211) (lf 14161240211)) (node (lf 35738221977629) (lf 936823495659749384) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846250155) (lf 936823494652854280) (lf 16846250155) (lf 16846250155)) (node (lf 3178833) (lf 846774591044419634) (lf 3178833) (lf 3178833))) (node (node (lf 1319055) (lf 426012) (lf 1319055) (lf 1319055)) (node (lf 118761216065672) (lf 1099000914557960212) (lf 118761216065672) (lf 118761216065672)) (node (lf 8121147447) (lf 6789140490831622602772) (lf 8121147447) (lf 8121147447)) (lf 1335363))) (node (node (node (lf 11074117765) (lf 107214061436974) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 16643981364) (lf 131403384971407) (lf 131403384971407)) (node (lf 47834326425623) (lf 105015306387506) (lf 47834326425623) (lf 47834326425623)) (node (lf 8657969249) (lf 6936804524210208047140) (lf 8657969249) (lf 8657969249))) (node (node (lf 5301723147) (lf 79171279880208) (lf 5301723147) (lf 5301723147)) (node (lf 35737953558581) (lf 7084387493895012302902) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852630117) (lf 1004418179583852624) (lf 7852630117) (lf 7852630117)) (node (lf 3244337) (lf 936842186350690346) (lf 3244337) (lf 3244337))) (node (node (lf 3691192343) (lf 12482723864) (lf 3691192343) (lf 3691192343)) (node (lf 1564847) (lf 105012756086796) (lf 1564847) (lf 1564847)) (node (lf 16175194319) (lf 7305757404690416893960) (lf 16175194319) (lf 16175194319)) (node (lf 3391835) (lf 9002857885863061717048) (lf 3391835) (lf 3391835))) (node (node (lf 4362346525) (lf 8321925148) (lf 4362346525) (lf 4362346525)) (node (lf 14027415693) (lf 122606552907812) (lf 14027415693) (lf 14027415693)) (node (lf 13872528070710259515448) (lf 828743699055116308) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1597464))) (node (node (node (lf 11208417415) (lf 1080963977066709046) (lf 11208417415) (lf 11208417415)) (node (lf 92487031319405306755432466) (lf 117660629778496) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549291054346977304) (lf 1004417078461595704) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3178761) (lf 972867685371641892) (lf 3178761) (lf 3178761))) (node (node (lf 44531361898505) (lf 117657408552976) (lf 44531361898505) (lf 44531361898505)) (node (lf 105565532897448) (lf 9150666042126304673878) (lf 105565532897448) (lf 105565532897448)) (node (lf 6912794663) (lf 1099008066416705644) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 1098979471933243440) (lf 3440955) (lf 3440955))) (node (node (lf 48932092846101) (lf 100059182432280) (lf 48932092846101) (lf 48932092846101)) (node (lf 581699) (lf 972854491702034444) (lf 581699) (lf 581699)) (node (lf 16175194349) (lf 738667307924226060) (lf 16175194349) (lf 16175194349)) (node (lf 3309933) (lf 1098981670956597308) (lf 3309933) (lf 3309933))) (node (node (lf 1466531) (lf 12886278208) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125297862) (lf 1098968476817285156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17249018041) (lf 7305739396888977145876) (lf 17249018041) (lf 17249018041)) (lf 136352529055768)))) (node (node (node (node (lf 1138821) (lf 131952670957680) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 1080969474960392256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16174948497) (lf 105014769516586) (lf 16174948497) (lf 16174948497)) (node (lf 1056863) (lf 9003074038853966594068) (lf 1056863) (lf 1056863))) (node (node (lf 1812045835) (lf 136352529055834) (lf 1812045835) (lf 1812045835)) (node (lf 33538930286613) (lf 136355548954736) (lf 33538930286613) (lf 33538930286613)) (node (lf 12986944728738332016672) (lf 114362027737156) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375389) (lf 1098969576328527910) (lf 3375389) (lf 3375389))) (node (node (lf 1812111379) (lf 864770301614358544) (lf 1812111379) (lf 1812111379)) (node (lf 7010609527555859234970) (lf 1004393985495842824) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449976939) (lf 738665110243147784) (lf 7449976939) (lf 7449976939)) (node (lf 3260743) (lf 1062963868517138480) (lf 3260743) (lf 3260743))) (node (node (lf 85835946946058649289785356) (lf 1080977167783411736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15503843527) (lf 122605479165972) (lf 15503843527) (lf 15503843527)) (node (lf 68727597867061) (lf 9002839847275296391180) (lf 68727597867061) (lf 68727597867061)) (lf 3391869))) (node (node (node (lf 2483101701) (lf 1597530) (lf 2483101701) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 11677728814) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 2007251) (lf 14965833776) (lf 2007251) (lf 2007251)) (node (lf 2023647) (lf 909817289648767012) (lf 2023647) (lf 2023647))) (node (node (lf 15944059559947) (lf 79171279847440) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407855638) (lf 864791188308672564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 1004418178912763974) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 846770192460939306) (lf 3162407) (lf 3162407))) (node (node (lf 15944596496403) (lf 131948911755288) (lf 15944596496403) (lf 15944596496403)) (node (lf 12886450362) (lf 972882532000006152) (lf 12886450362) (lf 12886450362)) (node (lf 68727060930661) (lf 6789203534629336137736) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342673) (lf 891810587452407858) (lf 3342673) (lf 3342673))) (node (node (lf 1269903) (lf 14362001436) (lf 1269903) (lf 1269903)) (node (lf 12175328519692063694914) (lf 1004396186398179364) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712130775) (lf 7674584206371291693076) (lf 16712130775) (lf 16712130775)) (lf 10939924496))) (node (node (node (lf 1006706695) (lf 113260637044788) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664227982) (lf 113261912113206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215052822) (lf 1004417078058942514) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248952513) (lf 7674674287159932289060) (lf 17248952513) (lf 17248952513))) (node (node (lf 9731956871) (lf 11275468816) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023607) (lf 9150548936441364922432) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564517) (lf 1099000918584492112) (lf 7852564517) (lf 7852564517)) (node (lf 3195187) (lf 97861098684464) (lf 3195187) (lf 3195187))) (node (node (lf 14429642899) (lf 737304) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288176160) (lf 860288693293219852) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911055) (lf 9002857859474782650376) (lf 16040911055) (lf 16040911055)) (node (lf 3318163) (lf 1062950674377506872) (lf 3318163) (lf 3318163))) (node (node (lf 6509830169) (lf 113256140750876) (lf 6509830169) (lf 6509830169)) (node (lf 1941713) (lf 1004413778584485924) (lf 1941713) (lf 1941713)) (node (lf 13872528070710125068344) (lf 936830091722620948) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 107214597963800))) (node (node (node (lf 13745036271623) (lf 1080966176089964602) (lf 13745036271623) (lf 13745036271623)) (node (lf 837769598262853778) (lf 12885917760) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711885015) (lf 1062972119954849848) (lf 16711885015) (lf 16711885015)) (node (lf 3293449) (lf 7969885242734605287460) (lf 3293449) (lf 3293449))) (node (node (lf 44533509398541) (lf 136349106503696) (lf 44533509398541) (lf 44533509398541)) (node (lf 1116998273120780456) (lf 122606552866852) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892519) (lf 6936606350433440595976) (lf 1892519) (lf 1892519)) (node (lf 3375425) (lf 936852081955274800) (lf 3375425) (lf 3375425))) (node (node (lf 84626873552489231146975240) (lf 117653515960344) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1663171) (lf 1099000914021089292) (lf 1663171) (lf 1663171)) (node (lf 1990771) (lf 7969732107153134878732) (lf 1990771) (lf 1990771)) (node (lf 3457393) (lf 9003074060844199149628) (lf 3457393) (lf 3457393))) (node (node (lf 1315106069256880132) (lf 1376352) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092016033906830) (lf 860285396503117862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615707) (lf 9002839851673342902292) (lf 8389615707) (lf 8389615707)) (lf 13086654492)))) (node (node (node (node (lf 1138823) (lf 1335348) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 117659019198550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512453668972421186) (lf 936842187357421610) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 974943) (lf 6936723459416915230756) (lf 974943) (lf 974943))) (node (node (lf 5033287691) (lf 136352529055840) (lf 5033287691) (lf 5033287691)) (node (lf 64325255864341) (lf 837765192095268910) (lf 64325255864341) (lf 64325255864341)) (node (lf 843877) (lf 122609640030276) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 6936804525309719674918) (lf 3522845) (lf 3522845))) (node (node (lf 5570453523) (lf 927820696397660176) (lf 5570453523) (lf 5570453523)) (node (lf 9224227823600260169882) (lf 828737102455177224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181262891) (lf 9002749773083725561864) (lf 7181262891) (lf 7181262891)) (node (lf 3195211) (lf 1098997064119550000) (lf 3195211) (lf 3195211))) (node (node (lf 10478020867438799912972) (lf 1117010363385823256) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14564335815) (lf 1004417076045676564) (lf 14564335815) (lf 14564335815)) (node (lf 13724918087124272316468) (lf 936825693676273676) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3539325))) (node (node (node (lf 4630618117) (lf 1597536) (lf 4630618117) (lf 4630618117)) (node (lf 1053944579064422562) (lf 12214255668) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1777813) (lf 122610042732592) (lf 1777813) (lf 1777813)) (node (lf 9445859000902036996286) (lf 1098968476816900132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1206980094170578948) (lf 9663905808) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101717107859607) (lf 1080969471201902644) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892515) (lf 1062958370959122502) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 6936777505910978658346) (lf 3309863) (lf 3309863))) (node (node (lf 29138736029701) (lf 105564391079960) (lf 29138736029701) (lf 29138736029701)) (node (lf 1564735) (lf 1099000913752653832) (lf 1564735) (lf 1564735)) (node (lf 1639378441600868452) (lf 6936804508817045258248) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3359063) (lf 1098976173398458418) (lf 3359063) (lf 3359063))) (node (node (lf 1564823) (lf 16643981340) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 860285396368900132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781975) (lf 6789149498030877360148) (lf 16577781975) (lf 16577781975)) (lf 927820693310300176))) (node (node (node (lf 2617368583) (lf 13087014964) (lf 2617368583) (lf 2617368583)) (node (lf 62125695688721) (lf 131953610063926) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061472918) (lf 1099000916571226162) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 9002839860469435924516) (lf 3195139) (lf 3195139))) (node (node (lf 13892706443) (lf 92368641196048) (lf 13892706443) (lf 13892706443)) (node (lf 66524279119897) (lf 113256140849230) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876133) (lf 1099000918718709842) (lf 1876133) (lf 1876133)) (node (lf 3359031) (lf 846777889042399280) (lf 3359031) (lf 3359031))) (node (node (lf 963870385950048390) (lf 1015832) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 141300197728417) (lf 76972189843468) (lf 141300197728417) (lf 141300197728417)) (node (lf 1974385) (lf 7969930263337716285448) (lf 1974385) (lf 1974385)) (node (lf 3473761) (lf 7969930289725995352120) (lf 3473761) (lf 3473761))) (node (node (lf 12953329809) (lf 131948912312348) (lf 12953329809) (lf 12953329809)) (node (lf 129756332376204) (lf 1004418176631062564) (lf 129756332376204) (lf 129756332376204)) (node (lf 16712130777) (lf 6789203541226405904404) (lf 16712130777) (lf 16712130777)) (lf 113262784528408))) (node (node (node (lf 1188959098322862084) (lf 1116998271643877440) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8929061901273685835922) (lf 136353267253326) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033349713947) (lf 103360468910140) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 8707800041680603316260) (lf 3244301) (lf 3244301))) (node (node (lf 79724190736521) (lf 837748699420852240) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624059232307) (lf 12818571332) (lf 67624059232307) (lf 67624059232307)) (node (lf 15503777959) (lf 666607514862911496) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 111055641018416) (lf 3506497) (lf 3506497))) (node (node (lf 84628054252200188107210760) (lf 8321925144) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1459221259480481796) (lf 860278798225293332) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7718199347) (lf 76970377740300) (lf 7718199347) (lf 7718199347)) (node (lf 3178869) (lf 972888576092618820) (lf 3178869) (lf 3178869))) (node (node (lf 1026913085091496068) (lf 864786797241565230) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62127843434513) (lf 860290894061338662) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846250171) (lf 7674692292762348781588) (lf 16846250171) (lf 16846250171)) (lf 1376291))))) (node (node (node (node (node (lf 90117) (lf 11275624500) (lf 90117) (lf 90117)) (node (lf 10847144912193109418018) (lf 11275075636) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1513271053890756624) (lf 1004421475300212774) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 114852675792889672658419772) (lf 972858889278619668) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11342520455) (lf 1117005968225271886) (lf 11342520455) (lf 11342520455)) (node (lf 33538661834789) (lf 14362312790) (lf 33538661834789) (lf 33538661834789)) (node (lf 794719) (lf 1062954528037240892) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 9003074047650059616292) (lf 3195157) (lf 3195157))) (node (node (lf 7674566190327676371080) (lf 819734303461523472) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 94905178124558541550665754) (lf 860268901815189512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876137) (lf 7674512142180183867400) (lf 1876137) (lf 1876137)) (node (lf 3227973) (lf 936857579513495600) (lf 3227973) (lf 3227973))) (node (node (lf 6107127827) (lf 102262903357464) (lf 6107127827) (lf 6107127827)) (node (lf 47834057990151) (lf 860285395295158292) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577880243) (lf 1098955282677366796) (lf 16577880243) (lf 16577880243)) (node (lf 3424633) (lf 972892974139195460) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597579) (lf 12483584058) (lf 1597579) (lf 1597579)) (node (lf 11342766217) (lf 136350717116512) (lf 11342766217) (lf 11342766217)) (node (lf 14430134419) (lf 122607492284464) (lf 14430134419) (lf 14430134419)) (node (lf 2105591) (lf 6936741473815424745508) (lf 2105591) (lf 2105591))) (node (node (lf 11476770955) (lf 9663873040) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 9150404811357684154414) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 942183) (lf 129757338239044) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 936839987327434790) (lf 3522847) (lf 3522847))) (node (node (lf 12013723795) (lf 79173159485456) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504349) (lf 122604673859592) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040943819) (lf 846751500763267080) (lf 16040943819) (lf 16040943819)) (node (lf 3440975) (lf 7969822200036403380274) (lf 3440975) (lf 3440975))) (node (node (lf 86441664369572614215221262) (lf 117659019165724) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1777873) (lf 1062972117538930708) (lf 1777873) (lf 1777873)) (node (lf 136355885498596) (lf 9002947933666353479692) (lf 136355885498596) (lf 136355885498596)) (lf 3506559))) (node (node (node (lf 10000343173) (lf 1335420) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349415) (lf 737332) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106587207) (lf 860288695843356722) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658034801) (lf 7674647265562168016932) (lf 8658034801) (lf 8658034801))) (node (node (lf 1171471) (lf 864770297587531792) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 1080977167783411764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990819) (lf 1004421477716131914) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 7969822195638356869162) (lf 3359023) (lf 3359023))) (node (node (lf 10182836931263069331460) (lf 11677319192) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1581247) (lf 738667311078342668) (lf 1581247) (lf 1581247)) (node (lf 7449731119) (lf 8707691939896383438856) (lf 7449731119) (lf 7449731119)) (node (lf 3277145) (lf 9002983983354093436978) (lf 3277145) (lf 3277145))) (node (node (lf 1318945) (lf 102258474123292) (lf 1318945) (lf 1318945)) (node (lf 1053955576127045770) (lf 1004406082002976804) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926621122649) (lf 6936741465019331723284) (lf 70926621122649) (lf 70926621122649)) (lf 13086457880))) (node (node (node (lf 13355786375) (lf 963870386754863158) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 1004411580903374904) (lf 66526426882073) (lf 66526426882073)) (node (lf 3318163) (lf 8707709969688055742500) (lf 3318163) (lf 3318163))) (node (node (lf 9346855575561) (lf 102264245534736) (lf 9346855575561) (lf 9346855575561)) (node (lf 136902151184567) (lf 117654187360342) (lf 136902151184567) (lf 136902151184567)) (node (lf 7449927719) (lf 1099000919121363032) (lf 7449927719) (lf 7449927719)) (node (lf 3326265) (lf 945857082320945200) (lf 3326265) (lf 3326265))) (node (node (lf 31338296188949) (lf 95663954444312) (lf 31338296188949) (lf 31338296188949)) (node (lf 1153027620231119008) (lf 945832893937762316) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 111225898279995991998988336) (lf 6789068428839538032652) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3309923) (lf 936852081955340348) (lf 3309923) (lf 3309923))) (node (node (lf 1351843) (lf 1376308) (lf 1351843) (lf 1351843)) (node (lf 43435743043599) (lf 1062939679261450276) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114393) (lf 9002812830075578630164) (lf 16712114393) (lf 16712114393)) (lf 13087014936)))) (node (node (node (node (lf 155659) (lf 113260973285454) (lf 155659) (lf 155659)) (node (lf 96218610196615) (lf 927847087629516864) (lf 96218610196615) (lf 96218610196615)) (node (lf 1974481) (lf 1099000915765919782) (lf 1974481) (lf 1974481)) (node (lf 1056891) (lf 7969930269934786052116) (lf 1056891) (lf 1056891))) (node (node (lf 756683911430455428) (lf 1117010366271782998) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 64324987412517) (lf 16107044960) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827031) (lf 111057050353732) (lf 1827031) (lf 1827031)) (node (lf 3424537) (lf 936839987327270950) (lf 3424537) (lf 3424537))) (node (node (lf 936836693155217544) (lf 7896071233846752313360) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 138001394393267) (lf 738665112055087112) (lf 138001394393267) (lf 138001394393267)) (node (lf 2039977) (lf 6567779555349635563528) (lf 2039977) (lf 2039977)) (node (lf 3162439) (lf 972888576092618800) (lf 3162439) (lf 3162439))) (node (node (lf 15944730714125) (lf 105561438289944) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504384708614) (lf 860290892853379092) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2007157) (lf 828739301813977100) (lf 2007157) (lf 2007157)) (node (lf 3539321) (lf 7969930297422576746566) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1089541) (lf 13826023502) (lf 1089541) (lf 1089541)) (node (lf 12416524425) (lf 102266258800686) (lf 12416524425) (lf 12416524425)) (node (lf 1777875) (lf 122608163455024) (lf 1777875) (lf 1777875)) (node (lf 2056439) (lf 846766893926055972) (lf 2056439) (lf 2056439))) (node (node (lf 13624500363) (lf 927820693310210064) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 9150548926545760272430) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925349) (lf 909835982755938374) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 7969930279830390702118) (lf 3260709) (lf 3260709))) (node (node (lf 14161436819) (lf 229400) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311925) (lf 1004417075240370184) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772246187) (lf 972852292208689160) (lf 15772246187) (lf 15772246187)) (node (lf 3211601) (lf 7674692309255023198258) (lf 3211601) (lf 3211601))) (node (node (lf 1564833) (lf 12214255644) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 860278799299035172) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 6936714443421567451156) (lf 7986667575) (lf 7986667575)) (lf 89619861536784))) (node (node (node (lf 11074183301) (lf 1116999921649516590) (lf 11074183301) (lf 11074183301)) (node (lf 855780147877691534) (lf 1015860) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151174) (lf 97862910771250) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8657969217) (lf 828752495953510436) (lf 8657969217) (lf 8657969217))) (node (node (lf 5301723143) (lf 1080943082922541072) (lf 5301723143) (lf 5301723143)) (node (lf 31339772813337) (lf 9150449851752004452406) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315693637) (lf 972891875097378896) (lf 7315693637) (lf 7315693637)) (node (lf 3309873) (lf 7969930282029413957674) (lf 3309873) (lf 3309873))) (node (node (lf 5838675991) (lf 12885426200) (lf 5838675991) (lf 5838675991)) (node (lf 1581121) (lf 122604942131212) (lf 1581121) (lf 1581121)) (node (lf 16175194287) (lf 7674692286165279014920) (lf 16175194287) (lf 16175194287)) (node (lf 3440987) (lf 891813885987291192) (lf 3440987) (lf 3440987))) (node (node (lf 6509830173) (lf 100062001020956) (lf 6509830173) (lf 6509830173)) (node (lf 1941707) (lf 891802892548751396) (lf 1941707) (lf 1941707)) (node (lf 113643749955258445950812216) (lf 846758097833033748) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107214061027352))) (node (node (node (lf 13356032135) (lf 1116992774085738550) (lf 13356032135) (lf 13356032135)) (node (lf 102816619585683) (lf 12885688384) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549304248486510616) (lf 1004418177973239864) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3211529) (lf 1062939679261229092) (lf 3211529) (lf 3211529))) (node (node (lf 18143082815497) (lf 9664413712) (lf 18143082815497) (lf 18143082815497)) (node (lf 1116998273120780456) (lf 1080981566635507798) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1958119) (lf 6051162634893771505672) (lf 1958119) (lf 1958119)) (node (lf 3506491) (lf 103358656905264) (lf 3506491) (lf 3506491))) (node (node (lf 31338296188937) (lf 102258474123288) (lf 31338296188937) (lf 31338296188937)) (node (lf 614467) (lf 1062926485121916940) (lf 614467) (lf 614467)) (node (lf 16175194321) (lf 6789140486433576091660) (lf 16175194321) (lf 16175194321)) (node (lf 3342701) (lf 9002947960054632546364) (lf 3342701) (lf 3342701))) (node (node (lf 1351717) (lf 13825802318) (lf 1351717) (lf 1351717)) (node (lf 8191291231262545068174) (lf 1099000915631702052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16711884985) (lf 7453313349478921994260) (lf 16711884985) (lf 16711884985)) (lf 13087244312)))) (node (node (node (node (lf 1204357) (lf 11678277678) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1116998271979421760) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728595) (lf 93464864260138) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 747687701318516772) (lf 1007735) (lf 1007735))) (node (node (lf 2885787659) (lf 131952334995552) (lf 2885787659) (lf 2885787659)) (node (lf 64325524332597) (lf 16107143280) (lf 64325524332597) (lf 64325524332597)) (node (lf 12987084341976450662432) (lf 114355585286212) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3391773) (lf 6936777503711955402790) (lf 3391773) (lf 3391773))) (node (node (lf 3422724115) (lf 7896134284241535614992) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 105012487651336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8255283307) (lf 7674584199774221926408) (lf 8255283307) (lf 8255283307)) (node (lf 3293511) (lf 1098992666072973360) (lf 3293511) (lf 3293511))) (node (node (lf 10478020867438799962132) (lf 1117005965339246616) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15503909063) (lf 891794096455729172) (lf 15503909063) (lf 15503909063)) (node (lf 68727329300533) (lf 846753700323491852) (lf 68727329300533) (lf 68727329300533)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 786467) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 131953073193006) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728661) (lf 111063492804656) (lf 1728661) (lf 1728661)) (node (lf 2023615) (lf 936838887815643172) (lf 2023615) (lf 2023615))) (node (node (lf 15944059559941) (lf 1080943082922508304) (lf 15944059559941) (lf 15944059559941)) (node (lf 93696104730989123407757334) (lf 1080963973643681844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925351) (lf 972886383981690950) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 93463052156970) (lf 3211559) (lf 3211559))) (node (node (lf 29138736029715) (lf 1376280) (lf 29138736029715) (lf 29138736029715)) (node (lf 12886450362) (lf 1004421473286946824) (lf 12886450362) (lf 12886450362)) (node (lf 1639371844329750628) (lf 801715505026449416) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162451) (lf 936846584397201458) (lf 3162451) (lf 3162451))) (node (node (lf 1564827) (lf 737308) (lf 1564827) (lf 1564827)) (node (lf 12175256455500754599946) (lf 105014366699556) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130743) (lf 7969732111551181389844) (lf 16712130743) (lf 16712130743)) (lf 13087408144))) (node (node (node (lf 1543577607) (lf 10939482164) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 117659958689846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 1004418177570586674) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303889133760) (lf 7748461263454904713252) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 11745239183) (lf 783718703803252752) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136281) (lf 1080969471202164800) (lf 66524279136281) (lf 66524279136281)) (node (lf 6778560549) (lf 972892981051457618) (lf 6778560549) (lf 6778560549)) (node (lf 3277107) (lf 936846584397054000) (lf 3277107) (lf 3277107))) (node (node (lf 12282159239) (lf 786456) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268019740704) (lf 1004403881369075724) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911023) (lf 936823494653018120) (lf 16040911023) (lf 16040911023)) (node (lf 3375457) (lf 1098979471933341752) (lf 3375457) (lf 3375457))) (node (node (lf 4362346513) (lf 1080977167783411740) (lf 4362346513) (lf 4362346513)) (node (lf 1712269) (lf 936838888822538276) (lf 1712269) (lf 1712269)) (node (lf 16712130805) (lf 972858889278455828) (lf 16712130805) (lf 16712130805)) (lf 102265520603160))) (node (node (node (lf 13745036271621) (lf 1116994973108994106) (lf 13745036271621) (lf 13745036271621)) (node (lf 1089973376620322978) (lf 13825163342) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16711885015) (lf 1098979471933562936) (lf 16711885015) (lf 16711885015)) (node (lf 3326217) (lf 9002902910864219226148) (lf 3326217) (lf 3326217))) (node (node (lf 44533509398537) (lf 9664692240) (lf 44533509398537) (lf 44533509398537)) (node (lf 136352328261800) (lf 122606687084582) (lf 136352328261800) (lf 136352328261800)) (node (lf 16040911047) (lf 630578719186059272) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 1062952873400696880) (lf 3408193) (lf 3408193))) (node (node (lf 84628054144109948558278664) (lf 6442876952) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1728707) (lf 860277698713649172) (lf 1728707) (lf 1728707)) (node (lf 7852679251) (lf 9002749775282748817420) (lf 7852679251) (lf 7852679251)) (node (lf 3482023) (lf 936857579513495620) (lf 3482023) (lf 3482023))) (node (node (lf 10773348927598900822020) (lf 16107503728) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1712209) (lf 1004400584578973734) (lf 1712209) (lf 1712209)) (node (lf 8389615675) (lf 846758098370002964) (lf 8389615675) (lf 8389615675)) (lf 113262784528412)))) (node (node (node (node (lf 1204359) (lf 548916) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 117659019247702) (lf 101716168335525) (lf 101716168335525)) (node (lf 12470404365078690807826) (lf 1004418177033715754) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 909407) (lf 7674593222366639472676) (lf 909407) (lf 909407))) (node (node (lf 5033385995) (lf 13087244384) (lf 5033385995) (lf 5033385995)) (node (lf 33538661720085) (lf 864786790262145070) (lf 33538661720085) (lf 33538661720085)) (node (lf 876645) (lf 118760074313796) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 7674674288259443916838) (lf 3359007) (lf 3359007))) (node (node (lf 10134659219) (lf 963849491537641488) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 860288693024784392) (lf 1548349) (lf 1548349)) (node (lf 16040960235) (lf 6789149491433807593480) (lf 16040960235) (lf 16040960235)) (node (lf 3244363) (lf 1099008059235991600) (lf 3244363) (lf 3244363))) (node (node (lf 270359) (lf 131948912312344) (lf 270359) (lf 270359)) (node (lf 1712327) (lf 1004418175557320724) (lf 1712327) (lf 1712327)) (node (lf 13724936101522781798452) (lf 972854491232108556) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3359103))) (node (node (node (lf 2483200005) (lf 16107462768) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981793255562) (lf 12482723892) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16443449493) (lf 129755190755376) (lf 16443449493) (lf 16443449493)) (node (lf 8658067577) (lf 6789203550022498926628) (lf 8658067577) (lf 8658067577))) (node (node (lf 1206980094371930116) (lf 783705503086903312) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 100617327796375) (lf 1116998268757737524) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990891) (lf 1098987168514957382) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 7674647268860702900266) (lf 3162411) (lf 3162411))) (node (node (lf 29139004465157) (lf 117659019165720) (lf 29139004465157) (lf 29139004465157)) (node (lf 532543) (lf 860268902083624972) (lf 532543) (lf 532543)) (node (lf 131957302051044) (lf 828737102790721544) (lf 131957302051044) (lf 131957302051044)) (node (lf 3424599) (lf 9002902918560800620594) (lf 3424599) (lf 3424599))) (node (node (lf 1826967) (lf 1015836) (lf 1826967) (lf 1826967)) (node (lf 15772278987) (lf 1004400584444756004) (lf 15772278987) (lf 15772278987)) (node (lf 16577781943) (lf 6936723450620822208532) (lf 16577781943) (lf 16577781943)) (lf 927831143100301328))) (node (node (node (lf 4765048839) (lf 131952334995508) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446929) (lf 136351656640566) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798001593970114710) (lf 860290895269298232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3219847) (lf 846766894463025188) (lf 3219847) (lf 3219847))) (node (node (lf 11745222791) (lf 1080956279210246160) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023577) (lf 1117005965339394126) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443613413) (lf 1062968272133914712) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 101159633616944) (lf 3424567) (lf 3424567))) (node (node (lf 13745439023113) (lf 95661001654296) (lf 13745439023113) (lf 13745439023113)) (node (lf 869299194305118368) (lf 122604942295052) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 62129722499121) (lf 9002947931467330224136) (lf 62129722499121) (lf 62129722499121)) (node (lf 3490145) (lf 8707800052675719594040) (lf 3490145) (lf 3490145))) (node (node (lf 303139) (lf 136347495694364) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 972867685371600932) (lf 1695823) (lf 1695823)) (node (lf 16712130745) (lf 6936777493816350752788) (lf 16712130745) (lf 16712130745)) (lf 117658683621400))) (node (node (node (lf 1188963496369373188) (lf 113262784626766) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538930286643) (lf 13825441870) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626072629275) (lf 122608163520572) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293453) (lf 9002947946860493013028) (lf 3293453) (lf 3293453))) (node (node (lf 88520417976457) (lf 864770297587728400) (lf 88520417976457) (lf 88520417976457)) (node (lf 32439015923739) (lf 122608834625599) (lf 32439015923739) (lf 32439015923739)) (node (lf 2040039) (lf 6567707497755597504520) (lf 2040039) (lf 2040039)) (node (lf 3522881) (lf 114354578554928) (lf 3522881) (lf 3522881))) (node (node (lf 84628054252200188107194376) (lf 864791188308672536) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1459221259480481796) (lf 1004393986301149204) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577896691) (lf 909804095509233676) (lf 16577896691) (lf 16577896691)) (node (lf 3277173) (lf 945870276460675140) (lf 3277173) (lf 3277173))) (node (node (lf 125355399856260) (lf 1080959579355742254) (lf 125355399856260) (lf 125355399856260)) (node (lf 62128917192721) (lf 105014501081126) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727732084845) (lf 7969840197942238478356) (lf 68727732084845) (lf 68727732084845)) (lf 1376419))))) (node (node (node (node (node (lf 155653) (lf 100066833752118) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 864791195288076342) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712335) (lf 1062954526560845862) (lf 1712335) (lf 1712335)) (node (lf 14020102025499227619388) (lf 1098959680724041748) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 9731907717) (lf 1117005970372755534) (lf 9731907717) (lf 9731907717)) (node (lf 33538661834773) (lf 786522) (lf 33538661834773) (lf 33538661834773)) (node (lf 778331) (lf 108858027065412) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 828753594659766310) (lf 3277077) (lf 3277077))) (node (node (lf 936828446616682632) (lf 9150404794865009737744) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124558541550600218) (lf 666607518017028104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2040049) (lf 8707529810309797806088) (lf 2040049) (lf 2040049)) (node (lf 3260741) (lf 972886377069330480) (lf 3260741) (lf 3260741))) (node (node (lf 6107389979) (lf 963875879145439256) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504854511682) (lf 1004400583371014164) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846315699) (lf 6789203536828359393292) (lf 16846315699) (lf 16846315699)) (node (lf 3449251) (lf 1062968266563715140) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 12886237248) (lf 1335443) (lf 1335443)) (node (lf 101716168319113) (lf 11275305056) (lf 101716168319113) (lf 101716168319113)) (node (lf 16309182611) (lf 105015708942384) (lf 16309182611) (lf 16309182611)) (node (lf 2105583) (lf 7969759141945038684196) (lf 2105583) (lf 2105583))) (node (node (lf 13624254603) (lf 79168327057424) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 8855301942174068244526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 942187) (lf 134153237332036) (lf 942187) (lf 942187)) (node (lf 3178789) (lf 972868784883269670) (lf 3178789) (lf 3178789))) (node (node (lf 14161207443) (lf 9150666003643397701648) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860085) (lf 891787499385962504) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040943787) (lf 74771354484744) (lf 16040943787) (lf 16040943787)) (node (lf 3457359) (lf 8707691962986127622194) (lf 3457359) (lf 3457359))) (node (node (lf 1319067) (lf 11275075612) (lf 1319067) (lf 1319067)) (node (lf 1712265) (lf 1098983322371915796) (lf 1712265) (lf 1712265)) (node (lf 2023543) (lf 738671705970737172) (lf 2023543) (lf 2023543)) (lf 3539327))) (node (node (node (lf 11074084997) (lf 1597564) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122137102) (lf 786484) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48934106587159) (lf 1004403883919212594) (lf 48934106587159) (lf 48934106587159)) (node (lf 8658034785) (lf 7969795170742057713700) (lf 8658034785) (lf 8658034785))) (node (node (lf 3154255887) (lf 927820693310242832) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 117654187327540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929278100447367282850) (lf 1062960569982378058) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 9002857878166480322602) (lf 3178801) (lf 3178801))) (node (node (lf 10000416900) (lf 426008) (lf 10000416900) (lf 10000416900)) (node (lf 1564859) (lf 1004392886252634124) (lf 1564859) (lf 1564859)) (node (lf 16175194347) (lf 9002839845076273135624) (lf 16175194347) (lf 16175194347)) (node (lf 3293529) (lf 7674692312553558081592) (lf 3293529) (lf 3293529))) (node (node (lf 2214830105) (lf 6442876956) (lf 2214830105) (lf 2214830105)) (node (lf 1712331) (lf 105014366863396) (lf 1712331) (lf 1712331)) (node (lf 70926621122617) (lf 9002776801278559600660) (lf 70926621122617) (lf 70926621122617)) (lf 11275624472))) (node (node (node (lf 11208351879) (lf 100066497658934) (lf 11208351879) (lf 11208351879)) (node (lf 32439284441139) (lf 12483264570) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769369) (lf 936853738202202168) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326211) (lf 9002857874867945439268) (lf 3326211) (lf 3326211))) (node (node (lf 26939175854093) (lf 105562780467216) (lf 26939175854093) (lf 26939175854093)) (node (lf 136901614297257) (lf 1080981565830070358) (lf 136901614297257) (lf 136901614297257)) (node (lf 7986798663) (lf 1099008064269221996) (lf 7986798663) (lf 7986798663)) (node (lf 3359035) (lf 972878680487821360) (lf 3359035) (lf 3359035))) (node (node (lf 31337759285257) (lf 1080959575597105176) (lf 31337759285257) (lf 31337759285257)) (node (lf 1597507) (lf 1004418175020449804) (lf 1597507) (lf 1597507)) (node (lf 13577380161132323012656) (lf 6936642381429482881036) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3244397) (lf 972880879511175228) (lf 3244397) (lf 3244397))) (node (node (lf 1368227) (lf 12215189558) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 1062972118612672548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114361) (lf 6936804515414115024916) (lf 16712114361) (lf 16712114361)) (lf 131954482479128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117659019796566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 963875884648546368) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712273) (lf 105014769352746) (lf 1712273) (lf 1712273)) (node (lf 1056887) (lf 9002947938064399990804) (lf 1056887) (lf 1056887))) (node (node (lf 1138699) (lf 10939531354) (lf 1138699) (lf 1138699)) (node (lf 64324987412501) (lf 16643981408) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827023) (lf 122609103093828) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 972868784883105830) (lf 3490073) (lf 3490073))) (node (node (lf 1204243) (lf 864770299735310352) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 1004392885984198664) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117024664420122792) (lf 6789140484234552836104) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3211591) (lf 945870276460675120) (lf 3211591) (lf 3211591))) (node (node (lf 18143888187405) (lf 963883575726948376) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 105013293121556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528306159669) (lf 7674674273965792755724) (lf 66528306159669) (lf 66528306159669)) (node (lf 3187075) (lf 8707836094666878156880) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 14362894422) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 105564793733166) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16443449555) (lf 12818350128) (lf 16443449555) (lf 16443449555)) (node (lf 2056431) (lf 90164517273636) (lf 2056431) (lf 2056431))) (node (node (lf 7453250302387237781643) (lf 963849490866044944) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30239992635415) (lf 1116988373153349678) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990885) (lf 936857580520210502) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 8707836071577133973542) (lf 3309861) (lf 3309861))) (node (node (lf 7748434236364146507923) (lf 117653515763736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311901) (lf 945830694914506760) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224444023324234301610) (lf 1062924286098276360) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244369) (lf 7969840214434912895026) (lf 3244369) (lf 3244369))) (node (node (lf 1826977) (lf 12885426204) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 1004393987374891044) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130803) (lf 738671707312914452) (lf 16712130803) (lf 16712130803)) (lf 107212047581200))) (node (node (node (lf 738671712145571973) (lf 100066497314868) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1071961176664260774) (lf 102266795671606) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103366625961301253300994070) (lf 122607492431922) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8657838145) (lf 7305739405685070168100) (lf 8657838145) (lf 8657838145))) (node (node (lf 5301985295) (lf 1116971880478375952) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136309) (lf 9150666024534118629430) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315693605) (lf 1062963868517261392) (lf 7315693605) (lf 7315693605)) (node (lf 3326257) (lf 828760191729549360) (lf 3326257) (lf 3326257))) (node (node (lf 5838921751) (lf 13825064984) (lf 5838921751) (lf 5838921751)) (node (lf 35738222010417) (lf 860285394758287372) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040943823) (lf 7969840191345168711688) (lf 16040943823) (lf 16040943823)) (node (lf 3490139) (lf 936849882932084792) (lf 3490139) (lf 3490139))) (node (node (lf 2214797329) (lf 1080963973643681820) (lf 2214797329) (lf 2214797329)) (node (lf 1663117) (lf 1004411579561197604) (lf 1663117) (lf 1663117)) (node (lf 13872496543863466033208) (lf 81368424251412) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 10939170840))) (node (node (node (lf 7305658333200028598407) (lf 1116999922186387510) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133603213631667) (lf 131954281152576) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248956297240) (lf 972882535221231672) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3227913) (lf 1098968476817063972) (lf 3227913) (lf 3227913))) (node (node (lf 26939175837705) (lf 9664462864) (lf 26939175837705) (lf 26939175837705)) (node (lf 136352328261814) (lf 1117024657037197408) (lf 136352328261814) (lf 136352328261814)) (node (lf 2023655) (lf 630578717843881992) (lf 2023655) (lf 2023655)) (node (lf 3522875) (lf 891816085010481200) (lf 3522875) (lf 3522875))) (node (node (lf 48930482233353) (lf 105557411659800) (lf 48930482233353) (lf 48930482233353)) (node (lf 680003) (lf 1098983321835044876) (lf 680003) (lf 680003)) (node (lf 17248952529) (lf 6936714439023520940044) (lf 17248952529) (lf 17248952529)) (node (lf 3285391) (lf 8707836083671761879100) (lf 3285391) (lf 3285391))) (node (node (lf 1315079680977813508) (lf 14362673238) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8781650092566125297806) (lf 105014500917286) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445854497302812229816) (lf 7674674278363839266836) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1335324)))) (node (node (node (node (lf 1335429) (lf 13087653934) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 113260972736590) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 63228026216531) (lf 122606955561002) (lf 63228026216531) (lf 63228026216531)) (node (lf 1007727) (lf 6567788577942053109796) (lf 1007727) (lf 1007727))) (node (node (lf 5033271307) (lf 131954482479200) (lf 5033271307) (lf 5033271307)) (node (lf 31339638464533) (lf 16644014200) (lf 31339638464533) (lf 31339638464533)) (node (lf 12987084341976450596896) (lf 122609505796164) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440925) (lf 7674647266661679644710) (lf 3440925) (lf 3440925))) (node (node (lf 5570207763) (lf 927820694518611984) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029082) (lf 122604673695752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315742795) (lf 7969732104954111623176) (lf 7315742795) (lf 7315742795)) (node (lf 3342663) (lf 1062964968028782640) (lf 3342663) (lf 3342663))) (node (node (lf 10478020867438799962124) (lf 117654187327512) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14430036103) (lf 1004411578487455764) (lf 14430036103) (lf 14430036103)) (node (lf 13724936103172250681444) (lf 7674692288364302270476) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3441021))) (node (node (node (lf 1409392645) (lf 1335392) (lf 1409392645) (lf 1409392645)) (node (lf 129205167055019) (lf 136351119769646) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443400341) (lf 122609640030256) (lf 16443400341) (lf 16443400341)) (node (lf 1958111) (lf 972867685371478052) (lf 1958111) (lf 1958111))) (node (node (lf 1206973497100812292) (lf 1116971880478343184) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101717107957927) (lf 1116992771199516724) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990887) (lf 972886377539240006) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 936842186350526506) (lf 3227943) (lf 3227943))) (node (node (lf 29139004465171) (lf 11274715160) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548474) (lf 1062924286098661384) (lf 1548474) (lf 1548474)) (node (lf 1639378441600868458) (lf 7674647250169005228040) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3227987) (lf 972875381953036338) (lf 3227987) (lf 3227987))) (node (node (lf 1826971) (lf 786460) (lf 1826971) (lf 1826971)) (node (lf 12175328513094792527882) (lf 90166329212964) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880279) (lf 9002749779680795328532) (lf 16577880279) (lf 16577880279)) (lf 89619861766160))) (node (node (node (lf 2617319431) (lf 13086965812) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622097) (lf 12214550582) (lf 35737416622097) (lf 35737416622097)) (node (lf 8191327264458147414166) (lf 972882534818578482) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 7969822192339821985828) (lf 3162371) (lf 3162371))) (node (node (lf 13892722831) (lf 864783497096069136) (lf 13892722831) (lf 13892722831)) (node (lf 35737953542169) (lf 1116998268757999680) (lf 35737953542169) (lf 35737953542169)) (node (lf 1941733) (lf 1004421478253002834) (lf 1941733) (lf 1941733)) (node (lf 3309875) (lf 1062947375842476080) (lf 3309875) (lf 3309875))) (node (node (lf 14429642887) (lf 16107044888) (lf 14429642887) (lf 14429642887)) (node (lf 106115557171361) (lf 860290892316508172) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040714415) (lf 972852292208853000) (lf 16040714415) (lf 16040714415)) (node (lf 3408225) (lf 7969885253729721565240) (lf 3408225) (lf 3408225))) (node (node (lf 6509830161) (lf 1080981565829988380) (lf 6509830161) (lf 6509830161)) (node (lf 15906513037) (lf 1004417077119418404) (lf 15906513037) (lf 15906513037)) (node (lf 136905775554777) (lf 1062930883168043028) (lf 136905775554777) (lf 136905775554777)) (lf 105564055535640))) (node (node (node (lf 9739988966106397196292) (lf 927847087293972544) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1089971177395601554) (lf 13825212494) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2040025) (lf 1099000916973879352) (lf 2040025) (lf 2040025)) (node (lf 3178765) (lf 7969903257133114802212) (lf 3178765) (lf 3178765))) (node (node (lf 82209907429036952849072140) (lf 783705503489703952) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 122607492390962) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 7969624018563054534664) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 1098981670956531760) (lf 3440961) (lf 3440961))) (node (node (lf 84628054252200188107210772) (lf 131948911951896) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 178127595151426) (lf 738671709124853780) (lf 178127595151426) (lf 178127595151426)) (node (lf 7852679219) (lf 828739301008605196) (lf 7852679219) (lf 7852679219)) (node (lf 3506545) (lf 972886377069330500) (lf 3506545) (lf 3506545))) (node (node (lf 125355601207458) (lf 16644374648) (lf 125355601207458) (lf 125355601207458)) (node (lf 62128917192783) (lf 860288695038050342) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255135803) (lf 7305757411287486660628) (lf 8255135803) (lf 8255135803)) (lf 13087014940)))) (node (node (node (node (lf 1597575) (lf 1597492) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 1117010366607327318) (lf 11342766245) (lf 11342766245)) (node (lf 12470512451469747699730) (lf 972882534281707562) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 909375) (lf 7969741127546529169444) (lf 909375) (lf 909375))) (node (node (lf 5033517067) (lf 1117024662070427760) (lf 5033517067) (lf 5033517067)) (node (lf 64325524299813) (lf 1080959575597154350) (lf 64325524299813) (lf 64325524299813)) (node (lf 942181) (lf 122610042732612) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 7969822193439333613606) (lf 3408159) (lf 3408159))) (node (node (lf 10403094675) (lf 9150548910053085855760) (lf 10403094675) (lf 10403094675)) (node (lf 35738222026805) (lf 1004403881100640264) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846266603) (lf 6936723444023752441864) (lf 16846266603) (lf 16846266603)) (node (lf 3260747) (lf 6936804531906789441586) (lf 3260747) (lf 3260747))) (node (node (lf 270351) (lf 1117024657037197336) (lf 270351) (lf 270351)) (node (lf 14027382921) (lf 972882532805312532) (lf 14027382921) (lf 14027382921)) (node (lf 13724936103172250566708) (lf 1098955282677530636) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 16107724912) (lf 4630683653) (lf 4630683653)) (node (lf 1053944578863022218) (lf 12885426228) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2007189) (lf 129749620613168) (lf 2007189) (lf 2007189)) (node (lf 8658067569) (lf 6936777502612443775012) (lf 8658067569) (lf 8658067569))) (node (node (lf 9731940491) (lf 79168327090192) (lf 9731940491) (lf 9731940491)) (node (lf 7010591510958326464662) (lf 105561438289972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925315) (lf 1099000917913403462) (lf 1925315) (lf 1925315)) (node (lf 3195179) (lf 9002812842170206535722) (lf 3195179) (lf 3195179))) (node (node (lf 10182836931263069331474) (lf 11275075608) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 516155) (lf 666609717040283660) (lf 516155) (lf 516155)) (node (lf 1957999) (lf 7305739390291907379208) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 9002920932959310135346) (lf 3490135) (lf 3490135))) (node (node (lf 1564815) (lf 95661001654300) (lf 1564815) (lf 1564815)) (node (lf 13893197963) (lf 860288694903832612) (lf 13893197963) (lf 13893197963)) (node (lf 16577650871) (lf 9002758786880050085908) (lf 16577650871) (lf 16577650871)) (lf 89619862126608))) (node (node (node (lf 9597689991) (lf 13087244340) (lf 9597689991) (lf 9597689991)) (node (lf 1369129474381430800) (lf 12214829110) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1777753) (lf 1004406083345154104) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7453331372673524531236) (lf 3227907) (lf 3227907))) (node (node (lf 13892968591) (lf 95667175669776) (lf 13892968591) (lf 13892968591)) (node (lf 11511056563710617616408) (lf 113258019946574) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15906676901) (lf 1062972122102333528) (lf 15906676901) (lf 15906676901)) (node (lf 3506487) (lf 891813885987192880) (lf 3506487) (lf 3506487))) (node (node (lf 31337759301641) (lf 819750793317302296) (lf 31337759301641) (lf 31337759301641)) (node (lf 1153027620231151800) (lf 891789698409218060) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13577380161132323242064) (lf 8707836055084459556872) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3514795) (lf 9002947957855609290808) (lf 3514795) (lf 3514795))) (node (node (lf 319523) (lf 8322285596) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 972882533879054372) (lf 44535523139655) (lf 44535523139655)) (node (lf 17249018101) (lf 801722102096216084) (lf 17249018101) (lf 17249018101)) (lf 117660831105048))) (node (node (node (lf 1188963496839159814) (lf 113260637192270) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 31339638579237) (lf 14362083414) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696389844703002650) (lf 1004418178241675324) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326221) (lf 7969939285930133831716) (lf 3326221) (lf 3326221))) (node (node (lf 114908697043081) (lf 79171280076816) (lf 114908697043081) (lf 114908697043081)) (node (lf 67623924949035) (lf 118760074371160) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892521) (lf 6789068426640514777096) (lf 1892521) (lf 1892521)) (node (lf 3547567) (lf 118753161936944) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1080963973643681816) (lf 1269787) (lf 1269787)) (node (lf 1459221259480481796) (lf 105013292957716) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846332147) (lf 936825693676109836) (lf 16846332147) (lf 16846332147)) (node (lf 3309941) (lf 972891874627551300) (lf 3309941) (lf 3309941))) (node (node (lf 1368103) (lf 100066832859188) (lf 1368103) (lf 1368103)) (node (lf 1513271053890756686) (lf 122606687125542) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 68727732019261) (lf 8707709960891962720276) (lf 68727732019261) (lf 68727732019261)) (lf 1376323))))) (node (node (node (node (node (lf 90119) (lf 102265857007674) (lf 90119) (lf 90119)) (node (lf 10847144912192639614982) (lf 963870387090407478) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027448465) (lf 1098983323579875366) (lf 14027448465) (lf 14027448465)) (node (lf 14020102025499227553852) (lf 9002902902068126203924) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 11342520453) (lf 113262784905294) (lf 11342520453) (lf 11342520453)) (node (lf 64325524299827) (lf 16107044954) (lf 64325524299827) (lf 64325524299827)) (node (lf 778327) (lf 122608834625604) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 846767993437683750) (lf 3293461) (lf 3293461))) (node (node (lf 936836693155233932) (lf 819734305340571664) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103916399648939) (lf 1004384089891045384) (lf 103916399648939) (lf 103916399648939)) (node (lf 16712081577) (lf 9002677715489687502856) (lf 16712081577) (lf 16712081577)) (node (lf 3293509) (lf 1062958370958917680) (lf 3293509) (lf 3293509))) (node (node (lf 85232590957988797898440714) (lf 105559559241752) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12027664488512300269574) (lf 860288693830090772) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16309182643) (lf 801717704049704972) (lf 16309182643) (lf 16309182643)) (node (lf 3473785) (lf 1098997064119550020) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 11677368366) (lf 12416524453) (lf 12416524453)) (node (lf 133605092909203) (lf 101161445556272) (lf 133605092909203) (lf 133605092909203)) (node (lf 2105567) (lf 801730896981262372) (lf 2105567) (lf 2105567))) (node (node (lf 11476787339) (lf 819734300642705424) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 9150449847353957941294) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 106994141370981130044981282) (lf 134148203995204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 7674737338654227218470) (lf 3195173) (lf 3195173))) (node (node (lf 12013756563) (lf 1080943083728535568) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 909801897895477256) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250187) (lf 891787497708060680) (lf 16846250187) (lf 16846250187)) (node (lf 3490127) (lf 9002839868166017318962) (lf 3490127) (lf 3490127))) (node (node (lf 1319063) (lf 11677319196) (lf 1319063) (lf 1319063)) (node (lf 1777801) (lf 1098959680724262932) (lf 1777801) (lf 1777801)) (node (lf 8121147479) (lf 6567779561946705330196) (lf 8121147479) (lf 8121147479)) (lf 1597475))) (node (node (node (lf 10000375941) (lf 927848737299611694) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 16107044916) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426781003847) (lf 860290894866645042) (lf 65426781003847) (lf 65426781003847)) (node (lf 8658034753) (lf 9002812838871671652388) (lf 8658034753) (lf 8658034753))) (node (node (lf 5301739535) (lf 79170877227024) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 131948912312372) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 945870277333106768) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 909820588183814186) (lf 3211569) (lf 3211569))) (node (node (lf 1237015) (lf 12214255640) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 860280996711710732) (lf 1564855) (lf 1564855)) (node (lf 16175194343) (lf 846751501300236296) (lf 16175194343) (lf 16175194343)) (node (lf 3359067) (lf 7969840217733447778360) (lf 3359067) (lf 3359067))) (node (node (lf 2214830097) (lf 131948911951900) (lf 2214830097) (lf 2214830097)) (node (lf 15906513099) (lf 90166329376804) (lf 15906513099) (lf 15906513099)) (node (lf 66528305946681) (lf 801722100888240148) (lf 66528305946681) (lf 66528305946681)) (lf 1335320))) (node (node (node (lf 13355835527) (lf 107214598307894) (lf 13355835527) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 113262583201856) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1549304248956297302) (lf 936849883938816056) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3350935) (lf 936838887815807012) (lf 3350935) (lf 3350935))) (node (node (lf 26939175854089) (lf 113259361976336) (lf 26939175854089) (lf 26939175854089)) (node (lf 136902151184553) (lf 117656066457686) (lf 136902151184553) (lf 136902151184553)) (node (lf 7986798631) (lf 1099008059235991647) (lf 7986798631) (lf 7986798631)) (node (lf 3391803) (lf 1062950674377408560) (lf 3391803) (lf 3391803))) (node (node (lf 48929945329673) (lf 1116988373152940056) (lf 48929945329673) (lf 48929945329673)) (node (lf 565315) (lf 972882532268441612) (lf 565315) (lf 565315)) (node (lf 13577380161132188794928) (lf 9002677717688710758412) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3260781) (lf 1062952873400762428) (lf 3260781) (lf 3260781))) (node (node (lf 1400995) (lf 12483625018) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 1098983323445657636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17249018073) (lf 828743699860488212) (lf 17249018073) (lf 17249018073)) (lf 136350381572120)))) (node (node (node (node (lf 1106053) (lf 11275624544) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 105564391342144) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174948497) (lf 122606955397162) (lf 16174948497) (lf 16174948497)) (node (lf 1056879) (lf 9002983966861419020308) (lf 1056879) (lf 1056879))) (node (node (lf 1006739467) (lf 13087015002) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286629) (lf 1015904) (lf 33538930286629) (lf 33538930286629)) (node (lf 12987084341976450662480) (lf 114354578554943) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3244315) (lf 1062940778772693030) (lf 3244315) (lf 3244315))) (node (node (lf 1543675923) (lf 9150449830861283524624) (lf 1543675923) (lf 1543675923)) (node (lf 138001394393259) (lf 860278797419986952) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925227) (lf 6936714436824497684488) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 972891874627551280) (lf 3227975) (lf 3227975))) (node (node (lf 33537050976269) (lf 113256140750872) (lf 33537050976269) (lf 33537050976269)) (node (lf 14430101703) (lf 81370236354580) (lf 14430101703) (lf 14430101703)) (node (lf 68727329415221) (lf 7969822179145682452492) (lf 68727329415221) (lf 68727329415221)) (node (lf 3219847) (lf 9003074071839315427408) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 1335386) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (node (lf 14564352149) (lf 6375899184) (lf 14564352149) (lf 14564352149)) (node (lf 2023663) (lf 891802890870849572) (lf 2023663) (lf 2023663))) (node (node (lf 1155085) (lf 79170877194256) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 837769590141796404) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876163) (lf 945864779774967878) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 828755793683021866) (lf 3326245) (lf 3326245))) (node (node (lf 1220629) (lf 6442680344) (lf 1220629) (lf 1220629)) (node (lf 68723570810909) (lf 1004418174752014344) (lf 68723570810909) (lf 68723570810909)) (node (lf 1941613) (lf 1098953083654111240) (lf 1941613) (lf 1941613)) (node (lf 3293521) (lf 9002857882564526833714) (lf 3293521) (lf 3293521))) (node (node (lf 1269911) (lf 13825064988) (lf 1269911) (lf 1269911)) (node (lf 50033081278475) (lf 860280998322323492) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712130791) (lf 7305649324896429572116) (lf 16712130791) (lf 16712130791)) (lf 92369916657680))) (node (node (node (lf 1105927) (lf 102265520603188) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260750) (lf 105565330604086) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151126) (lf 1004411580500721714) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018049) (lf 7453313358275015016484) (lf 17249018049) (lf 17249018049))) (node (node (lf 9731956875) (lf 79173158928400) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558553) (lf 963875879816708160) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564549) (lf 1098992666073096272) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 846774590507466800) (lf 3162419) (lf 3162419))) (node (node (lf 12282159251) (lf 14362001432) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 1004400582834143244) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943791) (lf 8707709954294892953608) (lf 16040943791) (lf 16040943791)) (node (lf 3539291) (lf 972878680487919672) (lf 3539291) (lf 3539291))) (node (node (lf 4362346521) (lf 963883575726948380) (lf 4362346521) (lf 4362346521)) (node (lf 15906463885) (lf 909817291058266148) (lf 15906463885) (lf 15906463885)) (node (lf 13872528070710259286072) (lf 891794094777827348) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 100066497314840))) (node (node (node (lf 1122313) (lf 102265520914490) (lf 1122313) (lf 1122313)) (node (lf 133602945163411) (lf 136352327729216) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777879) (lf 1004421476508172344) (lf 1777879) (lf 1777879)) (node (lf 3260681) (lf 7674737337554715590692) (lf 3260681) (lf 3260681))) (node (node (lf 44531361882121) (lf 131951059927056) (lf 44531361882121) (lf 44531361882121)) (node (lf 136351858475176) (lf 131949717749856) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892551) (lf 6789032397843495747592) (lf 1892551) (lf 1892551)) (node (lf 3350935) (lf 909830483788398640) (lf 3350935) (lf 3350935))) (node (node (lf 48932092846089) (lf 113254932578328) (lf 48932092846089) (lf 48932092846089)) (node (lf 1630403) (lf 1098955282677751820) (lf 1630403) (lf 1630403)) (node (lf 1153054011731837136) (lf 7674584201973245181964) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3375473) (lf 9002983988851651575868) (lf 3375473) (lf 3375473))) (node (node (lf 1315106070263537698) (lf 1376346) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 8781650092566125265038) (lf 122606686961702) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056315) (lf 8707691946493453205524) (lf 2056315) (lf 2056315)) (lf 1597468)))) (node (node (node (node (lf 1597573) (lf 426019) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1080977171541786702) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618214931) (lf 891806191083634730) (lf 50033618214931) (lf 50033618214931)) (node (lf 974959) (lf 6789149506826970382372) (lf 974959) (lf 974959))) (node (node (lf 2885804043) (lf 136350381572192) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864357) (lf 819750793317351470) (lf 64325255864357) (lf 64325255864357)) (node (lf 106390194929471083827036192) (lf 115461539381316) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3490077) (lf 9002812839971183280166) (lf 3490077) (lf 3490077))) (node (node (lf 5570256915) (lf 9150512881256066826256) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150619963546) (lf 1004400582565707784) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315742763) (lf 8707601867903835865096) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 1062968266563715120) (lf 3162443) (lf 3162443))) (node (node (lf 10478020865789331144716) (lf 1080981565829988376) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8486466157489704943750) (lf 936830092729516052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13724936103172250681396) (lf 9002857861673805905932) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3506557))) (node (node (node (lf 2483134469) (lf 786499) (lf 2483134469) (lf 2483134469)) (node (lf 837765199679471754) (lf 11677958190) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2007257) (lf 118760074313776) (lf 2007257) (lf 2007257)) (node (lf 1958079) (lf 1062939679261065252) (lf 1958079) (lf 1958079))) (node (node (lf 1206980094371930122) (lf 79173158895632) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 135802102669491) (lf 102262903357492) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892547) (lf 1004421477447696454) (lf 1892547) (lf 1892547)) (node (lf 3260711) (lf 1098971775351783466) (lf 3260711) (lf 3260711))) (node (node (lf 29139004497941) (lf 100066832859160) (lf 29139004497941) (lf 29139004497941)) (node (lf 1573053) (lf 1098953083654496264) (lf 1573053) (lf 1573053)) (node (lf 1639378441399517284) (lf 9002812823478508863496) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277139) (lf 1062947375842623538) (lf 3277139) (lf 3277139))) (node (node (lf 1237135) (lf 16107044892) (lf 1237135) (lf 1237135)) (node (lf 12175328519691862294538) (lf 122606552743972) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880247) (lf 747678905225494548) (lf 16577880247) (lf 16577880247)) (lf 819744752043212816))) (node (node (node (lf 4764803079) (lf 10939531316) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446959) (lf 12214599734) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061571222) (lf 1004421476105519154) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 8707691955289546227748) (lf 3187075) (lf 3187075))) (node (node (lf 11745222795) (lf 927833891879370768) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023605) (lf 9150548944137946316878) (lf 66524816023605) (lf 66524816023605)) (node (lf 2007269) (lf 1062964968028889170) (lf 2007269) (lf 2007269)) (node (lf 3424565) (lf 1098976173398310960) (lf 3424565) (lf 3424565))) (node (node (lf 14429905047) (lf 16643981336) (lf 14429905047) (lf 14429905047)) (node (lf 141300197728441) (lf 105012756250636) (lf 141300197728441) (lf 141300197728441)) (node (lf 8855513644349823500462) (lf 1098953083654275080) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440993) (lf 7969903268128231079992) (lf 3440993) (lf 3440993))) (node (node (lf 6510092321) (lf 6443188252) (lf 6510092321) (lf 6510092321)) (node (lf 1941645) (lf 945860936114782244) (lf 1941645) (lf 1941645)) (node (lf 136905775554745) (lf 1098959680723877908) (lf 136905775554745) (lf 136905775554745)) (lf 113260637044760))) (node (node (node (lf 9739988966106397196292) (lf 105564055797824) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1089973376418857106) (lf 131955220676686) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626072694859) (lf 105015977476156) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195149) (lf 7969930278730879074340) (lf 3195149) (lf 3195149))) (node (node (lf 82209907429036952849072136) (lf 819734300642934800) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33539064487979) (lf 122607895044152) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781927) (lf 6051198663690790535176) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 108856349327408) (lf 3473729) (lf 3473729))) (node (node (lf 84628054252196339615170568) (lf 136347495333912) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 178125514752004) (lf 1004392886789505044) (lf 178125514752004) (lf 178125514752004)) (node (lf 8255332403) (lf 846753699786522636) (lf 8255332403) (lf 8255332403)) (node (lf 3539313) (lf 936859778536783940) (lf 3539313) (lf 3539313))) (node (node (lf 1026913085091496068) (lf 1376380) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 53331750412305) (lf 1004403883113906214) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315707) (lf 7453331363877431509012) (lf 16846315707) (lf 16846315707)) (lf 136352529055772)))) (node (node (node (node (lf 1204363) (lf 12215148598) (lf 1204363) (lf 1204363)) (node (lf 101716168335497) (lf 117659019477078) (lf 101716168335497) (lf 101716168335497)) (node (lf 12470512453668770955282) (lf 1062942977796333610) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 115457138689183988937637950) (lf 765702099828031524) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9597722763) (lf 136352529088632) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299797) (lf 95665833541678) (lf 64325524299797) (lf 64325524299797)) (node (lf 827427) (lf 129755190755396) (lf 827427) (lf 827427)) (node (lf 3440927) (lf 846767993974652966) (lf 3440927) (lf 3440927))) (node (node (lf 12013707411) (lf 963849493416689680) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026781) (lf 105012487815176) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906726091) (lf 6789167505832317108232) (lf 15906726091) (lf 15906726091)) (node (lf 3293515) (lf 828760192534904882) (lf 3293515) (lf 3293515))) (node (node (lf 221207) (lf 131949717749784) (lf 221207) (lf 221207)) (node (lf 1777863) (lf 1004421474092253204) (lf 1777863) (lf 1777863)) (node (lf 16712114419) (lf 7969930265536739541004) (lf 16712114419) (lf 16712114419)) (lf 3408255))) (node (node (node (lf 4630814725) (lf 16644333688) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 13825065012) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134154915823764) (lf 134153237332016) (lf 134154915823764) (lf 134154915823764)) (node (lf 8658067553) (lf 801730898189238308) (lf 8658067553) (lf 8658067553))) (node (node (lf 9731940485) (lf 819734300642738192) (lf 9731940485) (lf 9731940485)) (node (lf 9076653869361651925158) (lf 963883575726948404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925283) (lf 936859779543466058) (lf 1925283) (lf 1925283)) (node (lf 3244331) (lf 6936804527508742930474) (lf 3244331) (lf 3244331))) (node (node (lf 10182836929063844724740) (lf 136350717116440) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 516151) (lf 1004384090159480844) (lf 516151) (lf 516151)) (node (lf 7584211023) (lf 7674674271766769500168) (lf 7584211023) (lf 7584211023)) (node (lf 3178841) (lf 9002947954557074407474) (lf 3178841) (lf 3178841))) (node (node (lf 1826959) (lf 95663954444316) (lf 1826959) (lf 1826959)) (node (lf 15772246155) (lf 1004403882979688484) (lf 15772246155) (lf 15772246155)) (node (lf 9150697582724241866934) (lf 765693303735009300) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1080953530431176720))) (node (node (node (lf 10134560903) (lf 864791194952532022) (lf 10134560903) (lf 10134560903)) (node (lf 1369155862660497424) (lf 105565599039546) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769431) (lf 105015709040696) (lf 66526963769431) (lf 66526963769431)) (node (lf 3285391) (lf 7674692301558441803812) (lf 3285391) (lf 3285391))) (node (node (lf 7600842263877932630150) (lf 9664102416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94300641436780481776877592) (lf 9150666037728258162766) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 16443547813) (lf 1098997069152944216) (lf 16443547813) (lf 16443547813)) (node (lf 3522871) (lf 909828284765110320) (lf 3522871) (lf 3522871))) (node (node (lf 48929945346057) (lf 864786790262095896) (lf 48929945346057) (lf 48929945346057)) (node (lf 9445602264933595545760) (lf 909804096918732812) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13577380161132323242032) (lf 9003074032256896827400) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3539297) (lf 8707836081472738623544) (lf 3539297) (lf 3539297))) (node (node (lf 352291) (lf 1117024657037197340) (lf 352291) (lf 352291)) (node (lf 44535523106831) (lf 1004421475165995044) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303956283609) (lf 7305712375291212873748) (lf 141303956283609) (lf 141303956283609)) (lf 13086965784))) (node (node (node (lf 1188963496839159812) (lf 113262784675918) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 31339638579221) (lf 131955757547606) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696389844702937114) (lf 972882535489667132) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3457297) (lf 8707836070477622345764) (lf 3457297) (lf 3457297))) (node (node (lf 114909770817677) (lf 1080943082922737680) (lf 114909770817677) (lf 114909770817677)) (node (lf 67623924949019) (lf 630578720997998600) (lf 67623924949019) (lf 67623924949019)) (node (lf 1974501) (lf 6936642379230459625480) (lf 1974501) (lf 1974501)) (node (lf 3178821) (lf 129749620391984) (lf 3178821) (lf 3178821))) (node (node (lf 3959660571) (lf 1116992771199516696) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 81370236190740) (lf 1630279) (lf 1630279)) (node (lf 16443662547) (lf 972854491231944716) (lf 16443662547) (lf 16443662547)) (node (lf 3252619) (lf 1062963868517138500) (lf 3252619) (lf 3252619))) (node (node (lf 56628003266567) (lf 105564391079988) (lf 56628003266567) (lf 56628003266567)) (node (lf 1513262256791076880) (lf 936839988334166054) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 70926889558125) (lf 9002857866071852417044) (lf 70926889558125) (lf 70926889558125)) (lf 1597608))))))
set_option maxRecDepth 524288 in
private def p26118 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40a628c9028a037076480d50118b0e40427e3c3671f8d3f562668fd4830b0cf40c245e783c6179a7f2c3691fc93eb61a28fac849b0d2412642538692094a0fac1e303e90fc624683f0846f079c11b423b83ce08ea11cc1e704710f0e1b883c292ff07a44bf43eb891a0faa1f4c48d07d10fbe24683ee857f0d1c15f42c3868e0b0a162c34705890c661a2831886270d141894311868a0c4210bc1e5042d08660f28218847b079c11e427183d209c213ac1e904e910a61b9842888b7122c22d44598916116222bc48b08ad0af61a382bc85830d1c160427983d209e2139c1e904e509de0f48276847f079c11f439786de0e5a229c48b08a51156245845486bb0d0c1ae435f86860d7a1adc34306b5416e1b7905aa0ef1374801503783ce40da83ac4df03f13f062458fc09fd707a47f54fcb868e3f2a15cc1e5057141ce26b85a2a0e3042403282148d1705d427ac757049f1e1434542118422085c27a824ea0df1034082469d8d3a068a836c03d06f941ae0a09069a0420df2833c11506f5419626b850d096a168a39ec75d0e791b6e3c286daa0c716641be90618e0e1df282fc11306f54176343877ca0b701ac27c8396a0b3036c06b8028a0af120c3268492a0ab0fd453c505383c613c4805800f042d41460bf8192a09f072c3af81930d331bf434c44978906125a826c5470a8a1312825c7570f071e143c14a05940a24e41688936940b0b6c1698a04a09313c4286504780c2010c045504582161bfa1bdc367007a04fc810837a9413282449f504386e610fa820c48b159640ec2dc845894270dc429584c4862b0d1418a4a0994260b3c504503f802e0074045503d8036022a81dc061042d13de27b84f50c71099e0f082668ce31d44338421383ca13c41095039818a091218bc345062d40de29580ab047940d631d85910c0909461a4825083f7078c26f81faa0670934818c5530a9e1312817c44308d540b60ef809304652aee0f1821b0582086255acab51a4203bc6ba4ab581e203cc67749779b9234840b38ee492d325ec4b4897715620b6c55a4977859e0b4c55d496992f625dc4b482d112d940ae025814486f300e41bc502983be0274119502583c6409232bc4cb0a2e0d9c0ef80930072195a383c7510e0d409e26f85a29f7b3ef409f46878ea21a1a812c04903f5408e26d85a2a0431c24344c6ef0d112b2e27c8acaa03f1d6480ec7730ee2159280dc0d3020d4066320834ea02f120c32483fb092940561b3837989960de27ecc0931fb1404e2ed85e90c711b3e04e823082171e343674105821606a408241f983c6012c0fc4e6b9cd613442668f889cd739ac2648e6c9f1f404c7bf84cf1f1d404e26484cb1f014046095842885630cfc158500f80660de403b900d8cd61c02805c4d903ed3fb619d8feca01300cc1bc406786de019c06e8396a00f0ad4565500589b2400e02481f68d871e7436150018eaa3ffe3c986929ffb11947d8476f8c92120c29f83e70aca1dbc3904ffb83b23fe6069810883ef078c0fb421583ca0852565c1e515950d8e1a1864f05c60d8a7fbc34306c53fd61b781d90212019c06a839687db123406e83ec9fe7120c0eb8fed092a3fc637c875b8eba1d6a7f7c1d902113fb60eb83528beb011c08e8028830b17d40c283029fd7161c09582749fd3034c0ec81009fcf0a3408981409fcb13a402d838a9fc73e647f0c0791fbf1a9c335c78f0cd53f762a5856e8cc7198c7ee46bb853a07ca331c6ad0cc61c1c7a784d906ce395401f86ba9fbb3d3c26c8e55007e131c7cc4fdb8eca1aa27ecc02d01de02d27ebc70b0dfd0dd61b383749fab076c01b81f29fa71454299437d86ce0df27e8c5170a653f3e1bc85371f9b1c0c3b2c77f0ec91aee263837a8caf08cc35d86570dfe0df27e5c5bd02ae0b0238bc7170f1a1bfa7e4cd4101da3b920f8c03903be134c0f84fc7899e00f41be4fc5822a05027e1c4d1054207ca7e0c5bd02ae115a7dfc1cb0346124c34d879d0ea53ef635586858eda1a127ddc5d30bba18e27dcc14b0b4e05e47dbc5cf1f6b1a343ae87889f6706a40d382510c5e0b0a7d8c33f029216a415985cf0db21e743c045e789b207d22ecc0a3018114e62ec85e70c710ae62788221057201a410b45358a72126c29a4faf8a2a14da7d6c5f906253eae26285570afa18e208ec11d023607021f6c55507d93ea61a4824e9f3f07a47cf4ec7891a0fb2389c7510e251dbe3ce876e8e6f1e3438b470b8cae1c2a386c78d0d751b8e32d87188ccf199c37146d38a2e1454763465f8cbe1cda368c65f0da5196e32d870c8d671acc3c786d09f4f1e3c359424b8692092a38fc6630e3d1af6359878f0d791ac63c686b08d7f1dfc35f4fa583c607ea7d1c7590cff1dcc33f415582a205540144fa182a6053c014436186860d82565c06b042d0d4619d835092ff047c13a497b92fe2b2c16c82cd12f52b2e4bf8acb059626224bfc2d705920b544bf4f9f823e160413a4f9d9f3a3e7c79082871eb93e7e149827b1e7d3e767958f4505023daa7ccc1db03e13e567cc8f951f3a399413e8f2e9f333e64149827b051e391a7cbcf9705260a3c71c4f9d85020a5c71e4f9b9c560a2c7674f959f2a3e667cc8287053a38ea7ccce5905063c9a7cbce29053a3ba27cace491e3a0a2c7a44f9380ca01a40e0437786ce0dda7c8c1d7069d) (q (ReplayFast.packedGroup 6 0x18268048608a27f193c7fb4799864e1e6289ec6df0ebd17d605181e70be944ee0449128a273072c0c09081a102124a094c2d3025144de16981490b520aca89ac53f0d4144ce0ab845aa1630744858500f8be2403a898c1d102f144be2d385caa25b05240a58a52825305248954125825204940e044f589ea05c2895c64503a211948585129881a3fea56fc1cf0656190416a834e95b72b6c576892507ee2b7a56dd12907f60fe456d512992420fd448b51278aaa03741f75125a24a2a4287fc14d21fd44860519120a24b2a341fd88f0a247022408451218a4208ea88fc23b014e028c083508583ae421288ec0c7038e0fdc85e8fa39f4603d2073c0410181017e24184610296017c24b40e582fe0cf40e380e703220394076868f049e05c2073c6950d22093c33280e702e1446e02a8206a20315548805119849606dc16251178a5208f288ac193033e05c2889c137038a064a888c5f10c0d43ee87d8192a21f0f94392c7250eb144361328184a217047c138510982ae1162883c493220b4024302500f8c7e403a881d05904a1440606e8250a1ff16ac15850fd8ea60ed287bd0f7151943d61708ff70c46189487a50fb8d2e1baa3c6c54103fa1e323ccc17f0be61e640ca50f7937223c487b8a90a1f3096451a50f794922a2480b875503963ffc0c090f70325176602385d8a1e70824126824b0c5e43ca87bc13712ad43d6104825121e706dc161503981ba40e2878c0b521df19f438450ed8e120df2875c3cb0add017602e808aa1d3402424950e783620422872c413087d41fe0eb907ea1c7137c0fa50e189b2409286fc04521bb13747d250db9f420bba86cc7490ea9435e34b86f8a1ab031c07a50d389b2089c0fc50d18e721d4c24b430582fe0c12867c45d08b10c161938304a19b125c27a817a8ed719f43b545838b0618e20fdc04b03f5432e0258fa4a193189412850c78df243163ad8496a18700e405c50c18bf20c5a85fc6550d4a07ca1a8c32d0c820d4285ec63f076942ee0bf83058be60c1285cc521047142de3bd86f2a16b1bbc23e50b3881a425a83cd0790ac542c624b84f502f142be12582510a9e08f2856ce332157134c01f90a986ea07cc853c6af0e11429606683e6a14702247fd50a18b560534228509f87f6096c83f509d846a093284dc0d1021142667ff869c8f33181c34cc6990f31425e04481049fbb194480d83d71fb942560308214a01f403c1da509389e20852848c4dd03e9423e0c0908d8be211fa845cfd521133f6c29b460f8eea15922b3c38f07de18bc22c45618ace183c2b0508781a63ea2842c64d06a1420e02281f6a10340040ca507f8c9a0d4483ecff1076941ee83c85648eef1bec3bb5079a082125a831c68d0df141063ad8774a07315547d450338cbe1c1280cc493201f181c804c77b0ea903de80b8fa301ed1a7e383869e9ffb012c8054ff39dce3abc76d86571ae9017e332875280bb017402f81c08cc3198434f4fe789aa14327f1c1a30ec13f3e00c808a9f87133c8314fbf871e11627dcc04520153ece71684cf1c713ec62a5824c9f2302bc0824abb808e0302504cabb042928162418fbe8f4b0d9c7e7421183ca08423d1c34920651e861b3900e8f3f00c47f1479d88c63ee23cdc1e520811e4e1698fb08f230cec7f9478f85a63ff23b7c3f50edd1e361a090388f0b2814504477f867640623b9c36720111b3e28c86ce8ebb06ac7d9475180763f0a24ac03d1fcd07b60ed81ec86a70cec1a9423383be08ca118c1df04610ee61b583b8876b120c24a438586d20e121c5c36907150ace19f82b2840f0774103420383ba080a102c1dd040909161a0824484d30dac1da41ef83b607ba0f9c1db03e507860f082688e9b0cec7c8434f86760d3a37ec03d06ed10761b6841c870f0da41c3438986d20e221c6c369071910661b6841888370db420d447f890a11fa1f2c48907c91a6e37e869a8df71bf437d46ed8dfa1bb236fc6fd0dbd068e3ae81a28d2f1d7434b47278eba1c9a377c75d0e991a363ae868c801b1bbc00646cd8dde1b32357c6ef0d5d19f6377867c8ce71bbc33946618ea219823a2c7510e891cbe3a8872e8cf71d4433d47718ee61dc2392c7730e491b5e3c286d68e771e1439d477b8f261e423a4c7930e911b9e3c986e68d431e7435046658f3a19923a3c79d0e8d1ce63ce87388e431e7439046e58f3a1b9236cc79d0db11db63b6877a8e871db43a146e18eda1b820c3c77f030d1cb63bf872c8e371dfc38d46c98efe1b2233cc77f0cf11d063c787408e571e3c39546c78f1e1b1a253c78d094d19563c686548e671e34399461f8f4a187a3b1c79f0c3d1d863d1861e8d471e8430f46a18f36187a253c761094d1a7e3b184a683471a840d1469b8d46068a347c69f0345199634d81a2830f1a3c0c3400d8cca0032330c6610019197632e800c8cb3196400646558caa0032349c1cb090612543aa87930d2605fc0c987910be618143a9879d0dca0a3418146bb83b6132435d4303867a0c0a182c33d060911f6242847c8897121c225444f890e113a226c48708991146243845087cf12241f343b386d60eca1dbc36b076d0ec61b583b0883f0db420f44938906124a247c483091d12462418490a0af075c82b5053843a414a81dc1e52075284e0f38a12a00f13e4803501783aa405a7f6c64d1fd9) (ReplayFast.packedGroup 6 0x2a6454d8321153d27261a2834701fa09cc25689c9204a2db257cc34906860a4464849c9868a0d1c1388273095a12ec1a4801f047e15c408691b915f2084c5a88b3b204a2d5c5a38b49048600f414c834706920d0c54b89c915352cee8128b3a96a30d141a38273095a45f4812822716a1325e358820499230d3454d4af981322be426784c9178a2d5c55b8c9e95f302641a28347238a132c55e8be716da2adc672409984c6026426984d1232102668b2809895930df47e685328f3301548a946ef86fa40cc20e45c58e0e3f1a0b1c055214d03f61a28347157902668dc8bab04c62be45ab8c97171a00ec8e491bd238a03f40f98573022a0db410981dd06721a9435686ab0e661a1c3b6841d083e3f1409f85990b36118c2d3814b0be206040e2863b0b9e1e743c480550dde068c32a809908fd03f62b980e1007604545ab8213068a0d1c1a181f30d5a1aac35486870ce21db43648fc5027e472c2cc859b02c62c7c16985c505b603f45648c2d19221e642ad8260a39701540b28074a3930a848c851c78a2e14dc1939028a37b46f461651c584c646428dec21306920d0c5bc8c11048623744f08a2d04b6142451951b9868a0d1c88551b79822090c616518f868a0d24290918ea36b007c13c41ef83de3f6e7ed8532a33f05a409f519580623e628c9c40d021143163b4867b23192c0e371826885d70964299421385d60d1c1a48213043a13c411182210432013c8de8b0316122ef45b990c502ca46d48db8b1b80f619bc342813e960746f417583470692084c1108223043a2c0c8c9919f09a607b45c682eb237a0d1c1a482130442464c8cf8b1b09a608741118b0309e2086402786ad163e19c48ca5193a32646e45c38289188546e614a91b8a33f0d1c17583490426087411191bd1606467c0f94b0380764314581519fa37a0bac1a383490426088c3568707233e2c0c01d837d163d467e35687070ee60bac8de919f1635470e08a813e96370d1c1a4821304422c6c62f519f868e0d242788219009e467c5c651c18bda25a28dfd14f00f146f61a382eb069213c410c91bb8036003c0a251b984fa464c5c151b784fe464c5dc51b5822604545dc8bab17ad46ce2e08598a3630a5c0f950a780660df4806807898cb00fc26990a696370d1c1a482130442088c58d821d177a00fc2698c2509e208640278b8718ca1ab40f982892326310a632c67100f601e40b380f318da0e8c63251af8ce601ea8d6c5c112d146ae16982db149d46a600781f68d1f1b6c34751a793c209544f451a5829644bc8d1cfb502e927fe382857513fd468602b807aa33f00ec0b29152a33b03b403c519b8976168a8ccc3331781465e02b919582ca01ea8c9c345068e0d241398271096a006c10c5191868a0d1c6528abd1891463e051823ea31b024c05a518b8e0e1dca8c4c52b015608fa39ec73d0ec1460628c8268a18b00c40178b728dbb431436e516f88ca2b8a86ec65f0e21417614581f29237118c232891a923b247445a846112413f7e7ef8f98980f122406681a2980b0d1c1a48bf989f201ac10c4bf582de01ea5f8c0950d5a19ec05c4bed8c761e4a5d5c345068e04ac2c3827896f30d141a49180961f29bc1678a5a93fb0d141a490b893930b44167813f20ba1662175cbed13922de41988bf917e227f45d582eb044e08a45fa8b0f06860d340b2896c953b2ae412a8a9c97e30d141a3829f050a301c5f88abd8b0209ca55bc4dd204927264fe8bab0096272486e8c04939345bc6038347068a442c5f8834306622fe41438601157a272418f8ab686630d141a18330a30f15d42cd5185812602e28b7c9fd03f62eaa816c2f717f7145c81649fd93fa2fc45fd827d05162fd460385e513fa2fc45fd827d17ea0d1c1a182eca1533b1c1cb4bfb97f645bc175822b161e00c426990a8a3071c1c1be5181814608da8bfc057071545ee01d917aa2ef171c52451718af2046420e516f97ea0bac1a383430a1625a28b5c0ef114927f61a28347068609cc885858116f2301c150803b09a207cc355876d22ee1704176896917e90bae1a382eb22de2fc48b589fca2df45c45d58347068645bc1a382eb13f945f61a2834704e609c4256801303ed0bae1a3834305d20baa8bdc13f0d0a1aac0f951798aea16628bbc345068e09cc2b885810b32301a8bac1f30d5627fe3b6859885d70bac1a18bf5126a0b3c4ff5171a2e245ce1a3834305d145c61758ffd16f22fd426c81f7008a2c3c0b2893485d745ac5f8834706860bac5d5916f84fa45ba175d16b17e20d1c1a19171180e0a341408b7917ea07e428082eaa2e345ac5f88347068641d45bc827f22df0ba45fa516d808a137c0fb516b868a0d1c1398271221612b42c0801316f207dc60382a11755450e2319142a2d30cac3bf5167867a17cc3505165807e429e1ba90a71f31458e0f381e504994586213845a8b0716142c1515f8be6181a8aecded1eba0a84728515b807607b28acc1a91d8d455e20283eca20b17c431f81cb217a0cbc882510f83aa031c8878496a2ab00c4268829722a701ec7ef81f2a2a30154019807b229f40341bb514d8b4e052c32281d11f6f3edc0ba51078c7e441a8a5c0cf01a200a28a4c17f0be60c0a86ac1d507ee43528a3c5ab029a0aca8a2c1d9227f0b9c89f51438296169c227514187ea2532804c4d306f9))) (q (ReplayFast.packedGroup 6 0x269c12b89aca4bb03b4468525b93ee278c19789a0a4b3042c0f052578aea044c0f05255881a2342929c32f13c549460899142a49f27dc4d0832d13d149365498a47065e26da925c0a9047507be26681ee894715e425151a588c64692866c1d12199017e0e8805ea47b16d491e510f87ee443a349c3250d2535fe2758d7e9f4707547d150d188be4342924c0371f31491e01c837c9f5f132c7d74c078682301a84fc1d5213d1e3e322878e841b054c10647dd8b7a1f72364c03f0d9145862da9160a2930c9c8a4435183920d42922c1cb21790de61b383788d9f077c367475183b61d423a6c64d0e99490e0d281b1020d49060498517046148fe267837ca47b130c260815500520e5422c523b877a03641f551098b7a442291cc5a9056148de051809f1f511c961da872507cd48d629183c29aff146c26a84c4841b08341614cf5a46a33d407780f31afd33d667a80f11a5548d67878d5901da367a919c8df147e0fdc5224f3b9e760a241508f3e9e7738341458de09bbf377c14582891c0d377e6ef82a11e7548c61148fb8a45f160c13b5133891a03540e047dda266055c21684588fb71f6c3ee84c4a433117c90c522d9116118444b522b84ca0a92914c54d09893e8e12c80c507f63e8c80b47918c9a1e42913c0c707f214fc1f35225814608f24eac53f2021273e4e783f513a9488e207856ea443060490e521f8396064a90ec1cb0329486e12d88ec8197031c065867501694866322912ea28715d413350d18c8a07448689142a42f0a841468bbaa42b00fc37752138e661072908c44322e1483e08a811318a54836089828906f545ee08a917aa41716042d15209860e08da39cc7390f01481e26d9023097614ea89cc645227148161838334a40700041be5197805e465a900c50f07854786245848d23c1475e245848d23ad467e08a919ea3ff10a421f4bf3a0b62fca8fec48b091a300482d8cb0a3f7122c2468c6320b62fda8fcc6b10cd147de051823a8f3300c43cc4ac5891625ce8fb8ac512e547de22f846512e147d60df81ad021147ce3858fe4a3e305d4831d063069d47be0b791508d3f1a7c1bc51ed80aa1e7a8f5c7090cfa46328f4c11f0289479e1ee91c4a3cb10e45ef51e38a4208f28f0cbad20b62f328efc9e923bb075c32683531fe2415a8edc71706f9476620b83830ca9475e5fe905b190d300e245848d1806416c65b51d589161234605905b197943b605c867d21d9474e290853aa3a3103408151cf823e09da8e6c0451f4947268c290efa1de40528e2c05b09d20e2256bc46515ad42ee0e88ae78c8a124c3a7d04b0b9d1d2e2328ae68aef15d434484cf06ce0a3424a81130b3616640e281810aee0784133847d064e05243a5874f0db61bb434d913700b242ea8b7c48b08c645ba8e0c14b03a2118431f868b092546f62658374a36f133c1bd51b3822a0f8e1f1813e8f4b132c3d251ad8cf61ab47cc5199891a1126055852b0785111e2c0827687c71a14382837687c3112422383e307c23f8a8c8c6850e0a1bf2065c0c9019619528c7c4df2049460e2458be6a2fb0b1417651699fee25ea8a9c4cf05320dea85bd01f0769420e234902b8e821c0280ec6f706a5404632483fb203e405a7efd01521de2e3237bd01d0ded342e0eb864d0be20cac8b490b70c0933ee01680ed19cb3f7c03f4ca584860812562c4631589326e245810d022a044c5b28b4f0b0e10a2648c11f20552f9e1b9901097c313748414bd789ba432a5dec5151593132c56445778aee17cc0f0491da096172a48dc91b12392ee602d8204856b13c415a4baf975e0a2c1468cf6975f33ec1508d0a971b025405a4b73860e09da5b6c0950a2a09a215ac2b5042d2d5e2de91328d9300dc0188cf28947046414181e1094607ca35ac6c90d692d46819837c968f31943b44b1f89a600fc0f946b3848630da101c76918ca080a355caaf0b95080e3b4809916ae31241098b8d04060aac62f828922b631245c68113051200ec1a383430d5a1aac343876d027e45cc3598ca505da13442ba91b28d6710dc64d816704562c7a101c03b0512044c1098b470405128e08586a48407128c35281f3093a126413386b30405128e358810b09452d1e5bc91b69683134c01f8f989677059c03d400b80160782584c4d3007e0df2558c32114792abe37d878a8ed302645e2876906622ef45dc8aaf17820a1c5f38347068617941764aaf868a0cc45e0809917722d045bc8baf05ee084c1a48b3b15311d9e3b687669383191c1a9453780aa272204bc5170a6d01660ee809700b2003249bc345068e0d0c5578ab1063e27023b4cbb904260aac5a0876909962f84584918f175e0d141a1893705ee466249bc345068e2aba3b4cbb90ed22dcc58482c70c520d1c3198343126e2f9c5a38bd7085e47025a3c57504260aac1a383430232099c0858779235a166249bc213055610d45eb8119126d2c261a2834304f646624e4c37d201a01ea49bc43517ae15e4133904506e91da65dc827f0226084c155876906f605a41d38bdc8ed3084c16381fd068e2c241168165126d128e10184a304cd1b5613391830da9026604c89c90ed12a7e32a86808ed30d141a38271221609cc00f858106622a7a2e2c5c50ed214da54fc34509760d2411f8baf17ce2dcc1098bc1053e2a7c59dc24317652a7e1a283490686) (q (ReplayFast.packedGroup 6 0x98c1a7831b062904c6527825b11c101ce27a819700e607642068e4081971e7495d40c983920cb43bf4073832e13d403981db0a7a2ebc2aa89f10ffa27cc4f489eb0c92075c1fa90db063610341ec8933075626841da87530eaa1c847ff83e50342032490e921f006e04c406550dba49e13d45d7807313e615544f589f107ea10346328f62975f4a2c4f9479787ea27c2363c037235a463205bc037235a02da353c0d323251a560f58baf1a0e0a2469b419789ea27cc312819724f64a2c2aa89eb13e20fd405789f71342493c92287551ffe48844f74197832e27c2184c5910c7a1a5434b87830f2e40d430985c8832f13d493e8073015e268431281d906c20c6c1a589f301c212bc25684ab098e12a431b862f066a27dc353855723ee03540cb8407017a02fc08490db212a44cc18482c505dd065e4fb81cb0c92278c3128361063618b4171929712660c6409b817d032e49ac4f786970ab61e5c88846a7839609042aa825d13d61b1c1fa86a724d600ec7cc527d93e60b1c4f8928b0aaa27ac1fa927c8d4717c4351527d934227a44fb924f24fa4912940c37f08b105ee2c89245209617220bbc17b033605da88ac1c7248a49ac3ab875501da093c7ff9114a19f067c0c944f5959a15545638625219e0d747fb81c313c627cc4d089f7126604dc4f88ae9063649143aa8fff0326067c27a85010a25433e4f990cf13422b342aa89e3058e14044fa8643126604dc46881c715d227c4940846501da433227ac933026e23444fb81c715d227c4940924501da13d2867c2c7159a155456386250a7a18bc1b081c3034e23444f589f315d227c449989a113ee031c32489e3026e0cbc8e0926b0e4a27b4076837f219e433294dc2a121554a0618d8ae913e224cc09b89f724d7491480081989ce71e042e44ae991a20fe44f54acda56627ca563d26b13e51a4e31f869295872bb44ce8ab388c22ba2482cac311fe0fdc56348f7920a23dc45282cd114d23de16982d911ed24164828a49059622d24bec97d14922acc169897492fb2b3416c82cd12f92b3656682cb1339235e46d88d711b30fd446c4e41895612a480d9281020d36be7398daf051a390294ac2251f7134660358214923b035c94a465d975e34620c3c591123a125a0bcc1b12536092a09cc5910c76031c24481cd0b961e243c0868d0e4e068c8b386a102ea05e41f28111013617c409b813900e2061c32e52bf83a211942d481490c8a125c3ab92b9849e1b6c3c192b8a57b29242d4864908ca07443a752b9a47205d414685caa56f16a43468789152618ec2c885caa563119454552a38c764a362d481491fc5385632281d108ca125a039c50300e627ca1aace7b0502390a039c4d906aa38542818072a4df49c493982d9255d01ce3128ff7034e49ec26b84c70a7a18bc49992b30aaa14044fa85130c86395c94683a3073611640394e158a0613641aa8501254624ca6b6c2d513d1345e4a98bdb88be253a289c93313ea0b644f1435589b235b495885030a020d541d283a1074e2f6c2ad85131ced2f6e73f851393ea24cc177846508c6442453e435586aa49bc289479d88ca118c53e45138a26345a2c6c28d1c29144e280850313ea190c26b82c7098e14f449982ef251a0e8c1cd92b722121554039c7f913c61ff446889ed13d6073424384630b4e1e745ed8e811cd239c42e780730b1a0e043c0837d0d421bfc28984a6a51b156c73d928d13c5345e68b84d71d06140428189f512660bbc95c92bd1cf14ae61d1839b257239fa95ec0f3251a237a95dc957151a118454052b9a212118c4f652b7895612a42ab84092565030602380c0a56b1af410247138d721c4c7f246b5840a1ad412e52b391a209644f052b18a06140417950c783ae431a957c8a3255b09644a152ab9452096447052a982ae253a953c94b04ae250a952ca6f04ae28d2951c9f52532395c2ad8e510746198c950c46513e14a7e37f870b07154a7607990a69a2300bc68846d58aea044c36a529b861a02a48575289839e4a2294cc2db13d14a5e31b863504ea09cc1848123038114de0198536a52b028c1255293826e4a463458496a51f252c12d88a2a51b16444fb528b93d2095c4f0528988ca431a943ca49128a0b4c51c528581da429a941c8df04b628f2940c0d50aad45f606992630212489418381a722f949fe82b927d9fe21d32863c64d218e1d3293dc1d91fed49e602b90a6a4ef29bc93ac25b11e149ce87c88f0a1ef0c6c87b5271944e096446f526f895612a4894855701aa49b620381088183051400f80c091cb49b412c825711c949b6516825b11b94976538925b84b623ca6b6cd6d24b51d3e3a78496a4ab055c10482c29adb135c6b6524d8cf62e326b9c9f1126611844f64d6d89b235b42818d72817716a42e740b78176000c05b4d73a49a18942ad89f70c0239ec92a836103b20f4c1d28d7324ba346292ac55b13ee180492a8e7a9adb13642818d6ca4d33f5c3b94d6d9ada27ca7efc3f714ed35b672d86250ab6397c7ef836103b20f4c6b683a524ba343a7efc55b1cbe49a41e983c51ada397401c8fdea4d749a44685255a4aa49a612d89e8a4cf412c24b525b8a06496a931c0d30495496e92d9262a4cb0cbc523455d8eb21dc42ae526389b2398a930c8ef146709545194a65a4c20cac18e8a64a4c3297c1928a70a4bf) (ReplayFast.packedGroup 6 0x29a4897859124b9055e04d82090a9e154c039862f02ae0b1423c85879f820e7c5ab447ba04a041223cc1e906e6161c262425d8136142c39185550136428c87a825d12a629d452b8a8d01964b64896930f12a614f452285a9067e20cc41b8139151d114609b868d02e9097639185550136428c87a86250696090429e84830c920974540895714f24aec52d814b03a20cfc2d584970eae1d4c39d86db0d4211441c1838108f223c435a927b058e451a23cc4830a7a031c887866508f62a2212ec6490e46155404d90a321ea18941a582410a7a11e4070927b04ba0b1c36286cb0d6219c4028894d128e253c4a2845f033616444ac40518196074489690b1252200bc03c805100ae01545dc44798c921c8c2aa809b214643d42e584792615172e241853d129a251c451894f067e05342d481d5018e117c24b910f0ea61a84332847b12a111e632487230aaa026c85190f50c4a032c0e884970eae1e0c2e5835d25160c6c0e884970eaa3ffc29e8a5114a623844d590d1221e295423c8193026e28e22e5c1d10c92125c3ab8783013643d42a78553048201cc16390f70b521b7495f85cb0e26207440c858b089e131287bc64903a2125c3ab87832532294a87ac2e121ea08243ae47238136142c391862f013618942a5807325f610842378457034e0d8489d90f68e47155404d90a30b821c8a851c3f325f229d41fc90a311d94be61f983f507f6428c4734723813618bc97c8555260e4c344a98a7514ae4b64391930fa27623b2391c5a90c86489c391878325a61722986d307013618bc97c85552276190c29e930b129a228c0ea80c70e494c2e232864303a2125c3ab87530f061c8494588e1244e2942984c37f25e14c1e04d837f00e64bec982c62f25e14bee31792f90882153c2a9855504824bf497f864926024c0c1fa92fb03a21c4c97087530e42489c89d92f4a6071f1c3e484c4a60320fc42084c4a5ff20a441584c4a5fb20d441c84c4a5f74bec818881f0dba1f1a97dc7c90dba208297cc2e124a94bde16880ba889f16ac0a6862d0c5e1cec36d844e8137152c04d89f2a5e709b418a4fa7853e3a0204dc09b00e64bdc2aa86250c5e27c44f592f307ea3e9c23a859f05d217b2895d2f108420e6c1d0912b08ad3e9e7d389f4a5ef026c499855500e627a44f889eb25e6073c1fa8a071ae6377c3af86fb13c62b7c4fb52efa5c21d5c3c184652533169c2e7512b834e04227d3c9332532279495f89e28137152c04d89f295d3161c21f460d874a183421f47fd86e60dbc41c845308c220b2099c1e703ca498a04dc625013649ec16380e1069615541208073126627c44f5825d25e6278c0e8864907ea1b2c33887fd08ea167c17181331ae644b4948813713411ff649982c713ea0bbc3fe89ed140f11bc87247fd83a24b843ab873b049e11942d3814b08a244ac0ba8383005e01e232cc15508b118367f5865c889f113c87f841304c616222e8c7570f0602ea2e6c5d10c1a173204dd2f70c4a18bc97c84750b3e17b416382e3013504ce31686250c5e108497884570b122b2c0d381b702a2092c1b0830704e1026e2a5893313e207442aa8ae925ee090429e89f313d623443fc87fd13c6279432480c7067e052497d89ed1ae6281c2d5805f1bbe443c8588133005e026c3ab80710cb21cec36d8fa725de114297dc53d0c5e4bc41bf8724a5f3152c2a980730a194bde03992f2a5eb1ecc3d884c4a5e71fec3ff9030a5e311bc2108452a1cb10847e04ae995d24b5a393c8f104aa28d2247c12f21c906762c88645091d066e32285a90b961e243c0875b0e4e1b6424b819d03360f9c977c3e50565123e24790358eae1d543c1877b0b96184c81a52ed814e08ea975c13713724afc4d552e983a20524248515f8be2060430286998d32064a874d0e922bd4a2616d9288a5cf4b9c16d82d712894b9e4a582d914794b9619689b4a0e3425483851a3a346172a971c307047149ae09b926aa5c3119496fc645092d1a2e52481291471037e00f801b01bd12463458490a34f469c46852dd82ae0b1227fc137065e49143ab8755049e3ffc0b9819f243d01ce27f8072a4d70cbc93546098c8a1644922832f0c114b6e48e90aea5b32a341698a56a19b074424b87551ffe04dc94890cd033e03b40c8504fa09e0ed279dc3fb1e75281e4f889eb0c920fd424b8757049e05d40a4814b140d4b5e7ef88ee9e770fd44734a1d9e7639ec6d8828d1c851a562308a1c8cbb1a5432e52b7948e2a4452c89b702924adc0e292d5826e05d2969ca450b222a3a968c8ed04b228c2389c71307c94b3e0a4864322621a36346878901754b362378458a5972a4c4db927f865a49fa93ec3f503a249f283ec14924711d36326907d0e994b2632286dca58f169c22846dd83a21b726efc649092d36be6ef8daea58b28e419489aaa26f0ca486346dda26e119436e52c391ca23bc519ca3314d901ce26a8072a583252c4a1825712a905e60bc81c0a56702fc7d0528b8b520b4c2e7527d8c92157424b4073896201ca5dcc4970eae1d4c36d872107ce2ee453c4ce580623392831c1cf026e0ca48318176a49f049c0e0522194d646b612b8a30871b13a41c650db84d60cd2720c093094208c264bc15705852ee689b8a508f3b190c3c9477f992e1a9227aca6704b6239a039c50300e50f962748bb8832f)))) (q (q (ReplayFast.packedGroup 6 0x23cc54982e10a92297453d817b87ee4afa0b8c63b0561026e0288171254e026c0b8862524f61564163875d032e254c4a3892b12ae25142d48959039619243c9845d08be253c206808907520e3c4a683f502f51d7604d81710f0215668a289328563072c3c9417180a205c42ac8baf0a160ac20b8c2b1013645144f8809b00a20ac48a289a102e203542a686490c4a49ec16382e313c604dc0ec8361063618b4317833513ee20548e0845d13da0e3c20492f108b2447c94b81a1835e0c620b8c2b1013645144f589f707ea0ac4312809b24f645144f1813703a2192417189e5029207641b0831b058e14f43178815238211744f6924524d61d5c3aa80af049e3ffc0b8921f00de06840808725036e4a02228c38f08a50ac602882b10eb90c2623281d10292190c22842b18c4a026c0ec836124f60b1c15889f51372292409b8a8d0c920c6c54a881508ba032c04481d1081a0ea4082838f015e29e41fa926a856320f4312809b24f60ac44da8a45026e07140ec836106360b1c5478309032606045424a53808e05122e8c51b0a750ac6312809b03b249ec1638a5308ca190c2e88a5d14964b3c158806f07e60fd408480d514f5294e23289ab13524b3c95f806f07e60fd408480d5135d174623281d10c861e4c51c85d1092520f6028883d0ebb4a943ae922094a307940f482be91d3412c2e6475d80a2190c92f81c508ca4b9c0cd875d0f270cbc3c9483d8c4a026c0cb878180e615643c04815838a124c3ab8755049e3ffc3fed0cf02e91e4e2c8878ba06a124a3c0c4eb0a191d765388257146d1c8e8a4832702fe43ea362c257134d066e51e8257144d065e170927a813715640288acd0a160144957809b032e052c93985a725a211940e88643033649c493781371f6d026e028809b096a156425d85570c5e13de1c792f0832f28bc12c88e88137014493986430c4a156456688e5255e01cc9688465032e13dc95582e101360d7418d819b24e249bc0e890cd026e23a40a5929089ef0b4c95f9270832f0fd41fd819711cd0f9e2a89228813701443128559159a239496880730c6e18b431a862f05c2325c0f284f70136146c2ac88e5159a0b84957927308ca11bc884926f1ebe156c1cd8f588337269c12c88b8832f15442a692f481374bd42628259102901460398241013601441f380e104be1b14358850b0a962a2c2a589550a962a44322883b107a40c4316846503a2066c53f872314b20b4c227875725c20fcc04481971ff629b2391c14b08ca19142a590f514da4b9c5238131136d066e2a58a9101a620ec41e90310aaa29dc1208a0714b20b4c0a4842103a21194322853d0c5e02242378457034e04241f99291033604bc2c5843e87cf152c0288073013625542a58a8b0a16152c2aa92d711de073441d883d20622a44322846525c21d5c1f38a7f0e462964169844e8e47052c97087570f06093c23290f514da291c973928902ea0a7c90c43e78aaa152c53b92d711de031c29e81cd15224b843a9872107ce0dfc41d883d260a40c236ec2d502611b2e19789ac8263073c098444f8f06113c2c5912e8aa7207440c84c485cb06044a842b182920744165929284bb08241728c9680a3026c2858050826304dc19491f080a301444a98073013609740288a6b0c96486c0988a8d019629ac04480d30aa6153c97e862d0c5e10340848105034e0ac452b81978112034c08481a5020a02f40cb42b184120b14931826d2449065e2d4814905b6073c3c992f703fa1e043c590af0db21bec0cb82b08263014404d825d14d6486c04480d300e6154c2a792fd0c5e11bc09881090d6b069c19dc42108ad04c6028825d14d6103490d40518262014412e833b0d961ad45ed89568d9715548a046b59296075c6ef87570f0619244ab894f0b4e4b9c2e789568677014412e809b0a9e154c03986b5251e034c981845d0c5e0224210833a8d6b01442aa914104ba014404d862f1296255c35a82c705a249544a346b5a18e13d64a2832912550cee22b81a723250146098805085f30dcc1b7845282af167c26241318a16026a028c64904ba15540ab868d0262032c02883f514ce29e452880bb0f121d6c82b40518262032c0ab912d04ba1a340e886490906153c2a9855500e614f46ef92910eae1d4c36d84f514de2a0452d93010676096c86385ab21fe15c402892eb0d42044c17c92590cd113d609880cb03a2377c3ab878302ae192412e868d017607449778a528263055c12e854f0aa61554039862f0262034c09984f508ba1ff489584c489eb155412e81570262034c346854f0aa601cc31784f507ea4bfc237912a8d1b46ac58744f583a2055c32484f514b6052494892eb149113d60e88ddf0eae1e0c12e81570c921a3494492f7258904c693b813105a613d2346c6490176293a27ac1d10c9249dc27a813108ca0fd42e88dde82af026c104825d00e618bc0ab90f3192e1d7412480cb0d1a0224116902502011a3693b92e70d19055e04d820904ba153c2a9855500e618b431782c702ae032c34680d30112498c35a83f307ea042408292ff034a48948be92f28d6b0b1c0e886491bbe1d5c3c181d10d6a052c94886cb026e26b44dc90c7053e44ba365c1d125de292235aca69136244dc520468d83a219242aa927709ea0fd4346825b25de23a2346c1d11bbe1d5c3c192830c92) (q (ReplayFast.packedGroup 6 0x1194231819c8c07182c3c084610c0513ce2798396933b160413a498981aa0faa068c6450c8e2b4a036c0d100d9261e265816283db00c47f081ec92c7132c93c494f85b205c241ecf8705163cd241cc1651c151ff600f82768f031e044ce4793850a3c9a3c5cf491bca0a3478e47819312095c4b3475d9336261c12b89628cb30be432c4197834e065a2a2c5810a891bce2668ce48c072aac12b8ad0833b180c55441998652067486b81988d8f3a641218ebe8d6b132c85346ab83920ca40ce90d70321182e5768ad504ae2ab2301cae504ae2b3a2acc581204d0286050809f038105e631b8635048e09240bc455384ca43fa2a3c1a521cd151623c843e892306c418c41c3834e070a227c137038a18ec2c8805e88430354044926c88231644322878a869f0604502432385a62a5a172c1cb076a1d5c3aa86db1ffe0acc0cf921c81770b4c05d42b1829216a495c42a78f064a62152c40d075105ee0f381e503d24462028c17b0a0a01420bdc0510a1605ea0d0c2d5148d06760e48329069d05de0f281e30459026e514825511c101ce09b8329038a0d3c37a86f9049e1a5c3fe405f829216a48d14051813601cc317805f02ee01444aa87c70f92255c4a9904d12660684495819d12b106862ac81a705c906764a592e724fd01460bb805f013601cc0288a9113ea26e454a8a8d14de20fc420904d0c5e067422e80cb0d6a06820ced27f030b0b5452440e5a00607dc022810480a305dc02f80e1013601440728a8b0a8a18b4535864705b6073c54789b5065a0d3c379877b0de21b9437c86970dea1b5c522833725a604dc15282a704c606141918a60830b0cb42f9817f060a180c0c884cd0d8d03960bb92e701c904c62d18f9481cb06140bb84650c8a039452e8a4b14e226ec0a4813081cb119432281d1056249fc4d589a90b5203920c2c46502ee026c03981850a8e151423286450822292c53889bb033a04c40a58a0715051046232864503a20ac493f87ef0fda26a482680e50b4e281c4d843238626492c18a42b18c8a28f43c989ac830b4b2c536417782ee254c03987c9013625543e3904d00be25640c289570c4a49ec16381d90c5e251417782b105cb0b942ac418582ee256404d895500e61f243e3904d12a6255c312805f24f60b1c3178945030a0ac60b8892a830b117c954855882ef05dc54a81770c4a017c93d82c701362a44546818500e6210441f904d03b20d8418d862f14920bbc15881a188ba068406542e5882202240cb418582ee189402f927b1492026c5488073108220fc8268a8d03b20d8418d82c7152a0614158c9b904db18fc158418588ba4394065417780be026c03981771516061441c8835209a189493d82c703b22a3c31d8a570b5205243178a4505de4b4c4da81c5026e46948d18a7d08ba068621084110112115c0cbc1b702110616312805f032e27c40bbc62500be49ec04d8177030a189493d850905dd06161638465256d05de312805f03b20d8493d82c701360144039819702ee0fcc0c285450a8e447c83881a0838706dc08341a18a8e151413681c30342154a136c7ef0fda41340d0c3350c5a18bc13681a10589070e232864506360ac20c2c9b70c4a49ec1638a4708ca19140e8844e82ef189402f819713c6189402f819702f6074497087551ffe1d5c127846502ee06120cec843108a13120c2c62500be065c4d041778c4a49ec0e881d906c20c6c163813702ea05dc0cf806f032202bc207810482f7026c4f940e585b62b7c2c886aa81770744970904b0175017e028805f234e026c072850911dd039602f8051013628cc28491a680bf026c02880730c4a18bc0bd89f5146a2a4441f884111e2255c54680c50a9241340ea8a7907ee06147fb835d034e0c6c4dc805f1492296c4ab82cb01c9017e53c83410582098c1368a6302fe281c540814b00be301c30586eb0605061616382e101cb255c52d814914922a3404d8a910a9229e41fb848303aa4bac4dc80e514c6061418d9115152906163128361034a069c0c240e5864603920c2ca4912ae2a349758a5b029218b431783151fd6124422e8457019505ee0bd89f101361424545417b82f606744a2817b033a18941ae8ff7034e070c04d807305ca4a1c0c28a4685cb067404d862506ba3fdc0e18a470a92069c039818524661d7482592e0830b151c2a48545063618bc160826305ca48cc51d92e10ea61b940c28a428177119432280ba8ebb11942e5c645017628e2172c26d0aa50676312835d06363fdc0d381c30c8a026c039862f05ca255445187c70f921524826894d07ee156424b819d0ea60b3437289470582098c1368949030a25422acc45d08be0cec4a7419d813625542a4862506ba06744ac42e58c4a0d7418d864508ca0b64172809b0c4a3fdc0e185090ab1067618d8171135e0fdc0ce455985b2119432289b7089f1e4c54942e593420ac609b881482f7026c0288073056205ec4f1846503a20b1c322853d0c5e0b8451c8a47144e207440c8549209a28fc91992e10eae1d4c227872114824c2485242b18c8a120c04d805100e6255445189430f8e1f2449589330a920754062904d05c225341fb85cb084243f41a0853d0c5e1c8485282e506fe19940a3845a82f70b1c04d82b1136e268445c854905c226bc0bd89aa856311940e882c70c8a1e4c163809b13ee) (ReplayFast.packedGroup 6 0x1ca430d83fc8d771cdc2af83cd191501160528ca1008a2d64244848309b22f1c35d8b8f0ea21ab4397878707fd1aee26c8bc7095a1e1c01b848909060ffc398867d0d5e46347ea86bb18260a2c63c8c4b023e2dca59ac38f07512cb6242848709062b8a585c65f0e0a0dd2001c70f0e161c6c37f83b300060df2582c489090a447a052c045014a135426c8b6f0e121abc59b8b35161600fc30c8b2d08661d445824b378e021cac37f87370912120c59b855f07fe03bc5ba8b43079a2f3a5bac4c722c92d8e2198b6296df131c3b98b35161600fc80a4b3796de42c40798c3c814b01142638489090e2cdc027806306ea1bfc3858733070e2e9c657843301492cde59b80a50086140c04540a5814a1364244848316fe2dd47e387010e560ff42ad8bb496ff0294620855b21560a845bf40a5898e2dbc01f8be316121bfc38487370d5e1c2c26a8cd717d202943a88ba0814b12c42578489090a010c0908029011a0ecc66280a501562dac0f88c1e97d31224243804f00c60e1c65c4b3781c2131c59b4be386fa40cc5d3c485090e15cc20c4b6f89aa13645f14b378912120c1ff8c6f06e91e1e0788c2e8c37156c6174619890a121c2b9901520661062308c7430e21027e04f80a51d8d157e24484850a2a0ec2022cca718122e9c2448487090644ac65d8ce10dfa1bfc38487050e021c2c35787430e5611a423383fd07fe059c59b90ff01c231cc30d86190c2208ac2e4808b0f0e0104022877116de2fa40788d190abd32ee8958c7318122e9c01e8489090e120c88b8b09202a0df45f48ce709320e7c1d3822719762cdc83b838516de1c3c07790faa22f122424386ff0e160e7c1d39116a25730245d3912f22563382897c48709061bf40b49082a25b1d0c234512b98122e9c2448487073e0e9c65d8b3700ae0e1c38a8673232d447e04a83b2883712142438115083530266048ca6a23304840145117966e32ec88ac057070d42c62448483216143fe2448487009e018c1c38cbaa1632c2463783fe981330246328be88e5b1cb43544c418912120c8584c09a4622cdc0258033188243fc03c80551812087480550ff8912120c33690fb8e5a0ffa620c0f3188115e62bc8266a1ef00b403c50e7865a427a872c6490769435e1fd83f915811d360eb874c8843076421050d1868e16cc31c4f939f260862866d0cd05420a2c6ee45b98b721162867c30f222d43366d6828d1c7d42de2689174a1632c2463783fca15f089c2f350a589e2085a851c40318df1cb43814c6d8afa15ec31c45af98de31b40e042a78c9a075c1a982a70de916b62d785ad0989158e29f83f90ac541f62d384630b9d418e2d8838f1f7e06dc1f74fed84b62aca508c14b08c64b1a4fdc64f24f5125e324849693f30e3c893449783aa0fec24b498585b63fb203fc5b108b101f603f800100f9236e16a906291a7234c4fd88db04aa284247ac98511e9234e4fc825b04ae234a4fcc9f904b2235283cd163005241640308250a0e307941295057a506291a826c4a9096614ea558ca3b1562292a0a1c51d0a7504f6269917a800b050c002813ca0831354259851d2026143281ac649039642da813c1af036e02b27f0c02f06f93f7601791ca881f103c7ee4ad38a5e2b4a19dc5b50675034632180d084bb16cc12e4fcd85a641f27dbc5b525e13ece019923e9a3313349244c978b7a325a27cc4f91a313e1e0a8916087c312241f04f2386d2476268bc45f2299032e95d80cb1a2d3c76322849291133f341ba47e7807247ac1be47db8fb648b43f347db8fb61f8423188888fb7119422f87da9447288c50d8463127913ae27585569d7f38cc8558efa9d530e3c8844ea7a3e61bfa3cbc79713e524fe01e803f1b611dde3bb8ab28d2b1a5449f845f12751a5623286948abb19242ae83b4955327a449982db13e91e5e3cb89ea8eef1ddc5544e99813a4602705c05b0cc1203608a91b68f8b1f144068461101d36460198fc29b1b3ecc26884d31e0135662b9859a9a031c5c1344c078c9242da0f9c05503e52f6e3839014977336cc0b28e5483e700c47f081f2961f015c02a8ea895db00f47e14ae5899e429a56ac03b1a012b4e2658e6a95a3015c02a8ea680bf0b4c02f4acf8302487a561c4d302c52ace3258352955b3bf46328e348ac341042b04aab8c9241e2554c64b0abd2a7605e92b29507069c0db8102950304ac21f46998be2060423e46078d32181a53dc6d7245529de6a280ed1b21061e32281868ddb191422f926724311b7e72a82891e45187e19e85a9059a099430f86df0dda0c0e91c819f060524466c680ed1a7d23ee488832f11f504e616c84630b4e052c09c420780b6081a534c63b08ca124a533c2d908ca09b20ccc137033128ce14d8e0c940f0cbc7a4474f8c8a169c22f874e921f281c519890f05b222a2519c2d505ae22d2503ca4911f60b6c4524a0598ca3d3a1c6c05b0719265e31f872491ff23fc195832d117923fe4678329120123d647f88f4930b2a7412d8259153523fe47f825711f513de31784f707cd1af611886bd07c920e66ac88391eb125867ae8ded053e3d123c0c40f07b11d7679f82831cf5182e72f8f2b05163daa301cac30c061e044cd460388ca118c572419d8c06182c0ce875d0f03117c4cb460b8c06182c55987808c07180c0ce875d08be261412b8960833b))) (q (q (ReplayFast.packedGroup 6 0x45b25d5c379007243c25cec5b305892e3e2d88456884f14845c743e39d3a090c761439386de0e4c0a88457084e1312119c03d022605a41f1400b85ee002c1194b8fa3c608e4053825087830f047634b67807a46448cf467581e200e404980b50cea19f438687090462126c1be4b318e121bf257ec03d20d526461fb899089e715242794abd81a609424fec1cb076924de0ea92de800b41a4002473d8b7a4b72388ced70512375a359cb8f1cd91a3e1c784090d75138e0b791a0894701545fa43b78482490219cd12d0e210b46145829d0542376a100c20105120a6c79742019bfe0a0c6f141ff841209420f0c1490d1e3f320d9c17f064e065207ec1cb21ca436423e405984864902006c09b00b2003462a80fd175610fa006c00d19b60cc463f89fd183a0bdc02c8b9d03660d141688c7e80b3003466d8bd700b106ce0068cdb00b22adc5b34059866231fc5ee805918aa0a0c8554059975603f41a28347221610fa006c345068e003466f8059157a315202cc1b3001a337c02c918f17b9016602c8c1d099600fc0d980af03d6080c0068cdf066231fc17b81e08367016460e8b6703662f740ff833118fd07fe81682830e1a1a947ea41b396ce00e402c8c1d001a337c0d9833118fe063c0fd8b9c8367084c8c286750e1a1acc920405980b200e45bc8b6680b30cc463f8349068a4624660800d19be132c10981b9037a06ac0d9805916f22d9c0ff8bdd20ea30dc10085af055609ec49b4201842608945988055250907fe04a851505063f5484586ad0cf602e419381e1886a128c6694059866231fc1a48345231233045ce8b7909962d9c04a818f21d900362658367068a0d1c1a48059183a4624660851516f22d9c01c8379012a1bfc38487050e6e1a243b683b716da00345ce81e1051a0a7c62a8c7f04e612ec97141e18e66145410981dd15fa0ce40c18c551756334c2b98115083a356423b8f23094e166409f85a7142217fc271873c8307042c0ee85750226129c32a820122850036357821303ba2bf419c81e117ba012c8dc8c550aea129c27484e709c632cc1d08b3100aa003408c818303fe16642cd863b0bf642d43b041ff89b206e40de81ab03660a040fb82270b5d07861a283471faa0a2c624405980b210cc0ff8cd280b3145c2658afd04260ce45ce81e106f2016462f8c5483c32e7428b84cb15fa084c19c809918aa3f1c02cc28d022615d401e836703ba1bfc38487050216129c34480590eda450c0f084e3092a04fc2cc859b02fe0bf40e292a283ff312c5ee8c5f18aa15d408c8c4103fe0de48128b6683ff145c26583670426077437f870d094e40945b38093248207fc01c865498bf145c2658367042607748dc8bab01322e74669803901260de408a85730dfe195438684a703fe4902625c345068e42ac150828b173a31268858c5498830d141a384ad09b22f74855828b04e6315261ec4d3248d30b626d8fa4983f010c88c4c13867e052434d4c11835e0c5223fc3b521b211fa604c40513f12fa6328835c97c70a3471c4bcf843e44a25e3d04d1fcd15861fd8561202d0c0e1928302978b09642a08bb58c92125c1fd901e8af304642bc4b8f83d6433479c82891c092dd625984ab0a191b661ee86d896e712dc257850c938712e4258850c91cb079c83848e3a21213e464b414f868e053c92787818b660b02393c62d06290b46142818f1385095607680b483df4934356409b985a07bc62f82d1176a18dc314825501362dd49118c2d03de317c168834704ae2964167895481370d241a188e50136141c93042d184260d141a38349068628b45278b73055608e411b8c49097646d204dc34706921c9c168809a84ab18dc314834906862ebc91191a683df2ed4616834506920d0c5c7903716f207bc5d78781234d07be1a28c2d176a327c5c78b7916ea2f1c12a8257069208e425d8347046e007c13c8c490a1e06f40d590af04562f1408081ef11c609944704bc7985a2e3c5bc81bd03560d241a189e9178e23941158100978f0d0c5da8c9f171e0d1c52789e9068a297c1a48239097608dc00f82791892099428781ef044e2f125c7cc2d16e62dd65ba8349068a28ac1a18b8f14592ed6616834506920d0c5ba89fd16e62e865168a2b171f0c745134b7f803e00440a24b75866231da5b9c213048630425b7c03906ed2d0e0ef8b3781261952596c4d921951d9e2cc87670a651dfe0ee8e0a8dcb43c43b946d99a022c222f9c0930be6126c24c92b5046117ce7cc85f30d4a128438682308be71dfc7cc4303859a09942d485f30c76164473986d90dca0c0a53dca7b0dd12b8e0e5910695b3125c7f88fec8b43069c7fb41578b42055a446c1d922451e1e0e59080808b0114244848314e91cbe0ec835a88b70e3c22d4045965a01141f9872e8e63456c01d81131f791cbe21884370e5d066616a81988e5f0e3c2dc472986e21cba022c72909121214243848307e601145718ad9014a16e622a8453036e18bc1f7404589061214446848915b2121c57183730e5201141f980a509ee0fbc0db85b91f7e18bc2da83e90e5f0eec262445b87d20fac31781b708b51ca62378b2c8d7703541f7461b89da16d426240038912121400143fd8072476c58243b98912121404e8519077102962448485090e120c571838f15b1011626a80a50912120c65080450d76) (ReplayFast.packedGroup 6 0x7a40f281e70266458c12587bd0f8618bc312862d018606c40d4817b06322194437833f03a621dc1b0913f06361f8444b8857039a190c30f82651d760c040f041d3867e07a40f281e704b6192c0e98ed31d6a3a2c17d82fd055a0abc7f147c983ca079c7d847c3902603743e187618ec21ef23e1c81301ba1eee1fd83f910f91ece3d883fb10691eb67218e5104fe36c23d3d09f20fe1d861fa87ba8e7307a40f38311062606c431688e481bb03742aa88e48b430afc15e86230b4108060f481e304023992208c46508211c5e13583188ccb134c0f9466189e2088c81d461d862a0c4429491f68c2b11c403f45dfa0fa1ce450845d58baa177c31c45a5851642da1b8c16502d234aa00ec64b2039005e00e8371002d157612c8d2086e311d41b844c18b660b0a0c8c6650d22064225ec63f092512de01989c8895f0b6c0e78fec882f0e0420b8660888b04dc567437383a24a421b8c845098212bc00e84bd096e20743e493010fde253c97e436f807247220ffc0d303fd087e193905082f3072c31f915e803b1f4400e882d08c2130425784bd096e4c0a013ce2918ca3b6a00ec45d06e6338400e84c1004e12bc2d18a53087d03f68158376803b087c00e87d108be1414420401d803a087c44a84610fc900763e8821f06e211840bc855d03aa405c1fd87530b4a158429783d9202215044ea801d01fa337c3f9401da06a150400e80fd19be21ea07ec405108d00762a0853d0c3a1854243845d06de0dc40c080fd088a199406183f1110e211c38b801c8b4b096c12c801d0f95157623087ac85f319241fa853f0ec105e610f846106e205e420683d90a5e1f643f881cb0ab9087e22e882d19c2087c3fb87c308ca1fd210fc36f08ba0be4317837106e611540db83f10f4e0cfc2d28ce10fbe1f8c70587b311322244442889f113a087c24185f107ea1d863b0875b13f91ece0e2836f06e20fc419f846505a6223c43f8895113612140c0853f0be24a3435080cd0de21ecc42447e386de0dcc22a840b10560ea23efc36f06e21f8c3f487df0fb21ffc3f58645039617c441383a907b214bc2ae87e5105714240e1903e904f0fcc20589fd0fca44d43a947f19a021fd238bc32d0c9a072c0c0904f076a04bc3aa90430ef6162c38b47d1898212bc25e84b725f91ece00e80c910891e9e22e836f06e633845ab87d110da1194433471f8b6617b238bc5f10c821812360c16906f511de2f285a2869f16cc15f402387ba491c38b8b6c802f008c25780171f49076e0ed8037012a42fa08cc29d0536383a011c119069e008a1b2cf4f04fa3cd21a7c4c1004e12bc00b837306ca168c1a7436586360dc41b98c651ef23e0c1b2858b087a380c23b82950bca3d3a23bc7f110ba215442c847715c50d961b98027002e0d3e0a2843e8233008c08c8c651ec90bd631f834e8233207401182830536319400b8f3523d2380a011c023097a0bd471281191cc2207411d801d0656211208cce69004e005c3d982f51c4a0dbc73883731cfa0dc473a8e69004612f41b287a7047608f466f8307105620c472283af075a046217ac36f1ce20dcc73e83711cea39a4260802706ca077c04e85190e3e1b0481482f504ee3914413811982320ddc37f87370e661954134838322e1209e7348027002e1ece01e81451b651c7e1b88e750a3202741b78e711cd21c1c38f826907ba39dc1ba84cb07a239fa2f9c0370be5103e01884cd1fb63e621b1c64f06b90c3610e8216843f150429f888519be212a108cfd706f9081e274820682f30dbc1b88407131100763d9882703b2084487a8179210e30740698349043e0d6c186801c843f08440698179179e094200ec02703b200747fb86230c4e0d8c0e0421182f200740698251096e085c637840f16e505e606981d90c4a0d8410881790a9618bc013801d043e43d41b1c15905f20e8c446421f83b2189493d862f004e00745b983630bd60be40ac42118a96034c1a4801d0496087c1088c6f16e5087e0ec862524f6034c10f4c1d83b2008c25e8335047a30741b0421f843e464a7b8c3d50211157629f83f50ab91ece3d987ee85a30b4410047b38f66209a410c149067e426488947ff89121f623d9c7b3038e337c26084af097a12dc41588450912031c3ff90f510424bf41fb92450ebe3dc460987c89ee306044184f23844e402a739c1371a2d382e70588990c922272705c6430c8a2252680c4610f85339e6d28c651b9933862d882f899bf15541b7837101ba0fc266dc29d1c89335e171835c99a70b8c2d982c1034e0d8a660cacb220132ee7ae8e7b051e3daa659ce6d1ea60a547024ca79bfa398c1508f70993f327c14e8200993f327c6da82871b4d327e142829f1c8d31fe26d8c4a98df07641b1440198de1002530ca610606295a404c1cb209d08fe294830f047d1ace86686b2900320444008257101131e628d851d0c7131ce6398bae98ef11940a482d32261299e1978a6698e72b1c62fc0511579315614b828f1edd312e81884c50a423ea22c4c6210b11312628d8521210d28864778fdf1515285e255919a9317285c1fb8a20825704ac7e043c1852a42aa06cc0d907811a4e1fd86929303262c192898098834ac44aa4b8f88462e3a551c2cb154530de53792751521307631290869447108c21f46958d2a288a5eec23b046e14a418a4225844a)) (q (ReplayFast.packedGroup 6 0x294a3d7c11508391ea63ea815108a9141e26b85e52415005640c87fb0a12005209ac2a11bb100563d880dd0a0e04d400a477f9da63c4c1458e328c1f3c041458ed0802b07a401281e3002a183c71c8e27051a05146d2460f8c1e1d866328f008c1f0a2c15081451b8d164e7748e2905163b3209ac0dd026a164c3d8850784b220ea09ac507026a078c202858d9c66319477d45078c1e1d84283858c8ec31ecc41d460f8b2620443d783fb101d164e282858d898612c42d14135826a1ec42c6860f0a1204d42c987b08c1f22041fb88928b27203c1fb880a8b1f0cdc098458d8ec204d22a1c2590a82192430781d50eb642f209dcdd71b8e0a2c6d24135906a1ec43f6882f03aa120c06e80c502620c6c1a0818110521ea42a188431032491431f900f0be2265c882875308fe202428a86a10b26163c2c683af027604d4272877e8ec31eec3b047e389aa14ea3f0c50109f613123efc0ab0a5608ea3edca7b22191f66732828d1c7911fe0c081cb08fd03de1fd81d501ed1f5e1fc88d883df03b401881ef1a311f5622991090b6a09d23a4c5f107160e1c27083dd0ec61d2484647d3822a107a3e8c5f10d421d4c25e47cf817a47423e6c4f103ca14a2212c02f167504b621285810259005e00b8c4a8f97005c63f47c9802e440a3e1c017183d055e00b81568c37005c30d47c1802e41e22d6c0170b591efe00b8a9c89ef005c27b43e7802e0f9a3dec0171afd1ede00b914a8beb005c2fa47b5802e40c23d1c0170f451eae00b8faa8f4f005c7d04155802e0552014c0170051131600b84c48f43156c5de477792e629223a7d243015914a600b8fbb0a52055a39ccbe31c4d12e626184b1097e12e43ed45a5807615d42d2458d83d2078c0f282a10b191c5e26587a08def07a40f28b9c85f7072c17d42bd895a0af2011c4cb00451bc618d8c9e8d8f075c56c46bd88e6418a325c1890e2d19062388b8e8c5b193c66b40d98a9a036230fc045172d17f60228c928aef01145944553808a2ffa2a2c04518cd13fe0228c18892301145e94477808a2d82227c04519990dce0228cbe869f01146634311808a333a184c04519590c060228cca85ff005c12080dd20b10bf6242857685f718fc87442bd896a1512158c2d906110abe16682b0839f072c27f4199839e0662156c2cd089d01ce16a807284db0cbc1364257838a49aa100c53f24f9079e0e28a6883c30b6495f41d3898612c423b417d81aa3b1a098c17d108604c419687ec826305f4421813103ce130c25888190b46074c0f041e790320cac0e985e503c104c60be88430c821fec06e834103d207943e381cf02620d3c283881f10760b3c2a082571566079c3bb8e85184e3b3437885fd055e1a82098c819098607a40f184b10261079e06e81e503ce1b1c76c41e181ba07940f381e083a7074c06e81e903c607940f38f9b0516388c1218e1882fb05f441241e19dea3a841218ec483a703740f481e503ce3ae476782431d2505f63fd817d03b207a40f381d3228a0d843108313103e210c40c883f0606208a0bec17d0ff6074c40f417d83c22fa4421820102fa216a100c1e1098607a40f184b11f2a0d8c2d1417d8c7a03742a087b510ae03140ea83fb06ba193c52487cd05a60ab406e834103d2079c189831102fa214a0f0c7fb10860b9c25884c30b4620640f4802503c600540a28c9f0402164441f41d383d2079417082bf057a188c0d3835e82fb17bc0be84852519037641a881303ca079c93180dc82f707a40f2873d098612c425f84b9069e1f6a094c62503523fda06ec7fb0252074c324881301ba0fcc8b1853d0f62096c0bd881306361ce4411831d103105ee37b90848253204c06e83f322c618bc0bd81e110be04a440991630c5e05ec24841e19026458c317817b03ce079412581a90c4a03741f98ff7227e0b1c17d81e10f6d0bee0e984c3096212fc25c81d52606079c0f28813049606a48b186251fee0b1c89f80dd074607a431681b1063218bc0bd81b7018614f432480dd07e60e6c22c82fb10d621cc524922d1116377c89e855285f70ab43a78862855b38543ab86db0ebe1d4c241833f257e16a47e68c13109e0bfc35041d385f6204a06ec81303a6037409987c3055a0fdc3e487be81bb204c06e81330f6107863d587c1257e1ed206ec81303d207940f39163049618bc31681b102f60c6406e8807100a0bf440140dd9026074c0f080dd22c618bc0bd81e703ca092c0db81a90c4a14f47d8830110d2217c3248ff7227e0b1c3e7886b109a38542328753221e1c84913837f0c3e0dcc966886286e738543ab878308ca48640a5828d06e5187e0f481e503ce3aec74a809d0a321af2180c81303a607848b1862f02f60c0409484918a160bb2094c1e503c608b403787d50252142c43c430183d2458c31681e703ca092c0d88319035218947d88ff7227e0b1c180885b257a1f32180c1e906020bf4439430183d24afc3e982fd84ca014476940dda2c618bc0bd81e703ca092c0d4862501ba21d440588611fee44fc16387d711064afc42841e183a6038440980dd05f6096c3d3881303c20bec12d81e903ce3b4c17b8eb485f71f2441d41e19026074c0f081e903ca079c8b18fb1049618b42488870855b03740f281e71f6222020f0c25b20fe0c6c39c882283a7204c06e887d101e1f24449853f0912) (ReplayFast.packedGroup 6 0x59c416915117e52186420803b087a137c21b843103ee179426b83a10a0e168c6278c5318ae20c490785710886134c3774841887a137c0fb850717091846420861109be07dc430850717752186420843d10c2137c42085e50c6a06fc313848b035a1a54284822106c209440ce8c2b05362e02430c841086e10f4640829b173d215e21b8c9c90832104308880517d5212603082b49083210463d88410c2231945e148418c220a745e4829f16ee07dc5dd84df10ae1bfc3858841175a0ad4007884890af07dc5dd8fb3108e2c32420c611053a0a7c42b88411092003c42588251799215e8f28b76856b088415a4849853a184414f8b7703ee47a45dd48418c221fac5ec8cd9053a31f23f5c413086210cc3f44611a15e137e0bc84df18ea184462e829d053e2efc5968b888c23189c0d68ff7066d156607688dc89bf05e40fb8c4509ae482c0bc848b03ee31145f38c6b087a2e240da81bf037606b421b85af091a1704630803d05922efc26f83a118c6110c80487050e8640bc2338137074a14144e78c6889bf134c58e87f11fc21c143a1902f22a247ea164c50b0bcd07de0fb8289051a098c0bc81bf037606b40da863105920b0463a8bbf09be10dc2d7855917ee08748d4830c8ab305e49188b1d086231ac02a85591082318a2acc17924622c748c78b53109631841cd800f18d230b407786b518e10b260fb90af051204bc13187e5086e10c43f58bd917920b245a2855907422f34908865f0e0a2dba2accb450bca06fc24581ad161a059c5db810101da109645888ad08be22d2164cbc9007a10c45ec83d717ca132c1be86ff0e121ccc3399211179a0e844258b0d009e10920fbc17903ee2e248578b7718ca2e420fbc17903ee215c0bc843d03ee156421990d317b247943088b451792133c01c91bb10960b245e64611a1a60f5c5f284c908662f64529801b1792212c5e68b0b2421156663a90d317d50b265a8921083ef0a2c21e880482f31844218817909b248c40fb8b15186a0db41648c230b0210f45c08291005e04544318c2b169615642f18c3910ca0b1c0dd863105862fbc13981dd00aa2fd41838669166e303a164c1f70c2209fc21e8b8083ef189c0d682c71fee18440bc9231037e06ec318884910c604040fb82c112f6178c4338b9f160e2cfc430816f01da0b24453486783760b1c31882c10c2205e4918827f10ba2c5c0768165114e0b2445441f782f213640fb8865843a07d20fbc6110b0206b40bc81bb058e189c7fb84d90c620b0c4bd82750026142c0fb48638c22463c0bc4861960e06b416386271fee06fc2458b3f020203b4487890d121622a42f184610fe9212621e8611858e18c40dd861103fa0b0c0bc8627035a179c7fb850b12f518460bc84d90bce432c10e8c0b05322dea10ac00f042908465ec844323c105e60bc8865087205e4432884917d608448f0843317b218441638627091618c443085ed0886171c4238b0d02de2662424c17910ca1844108829723aa10e44308ca909a600fc1be87090ce6138c59c8847808647a2308c847109231620bcc4370422135c21882c70376122c3188611058205e414a8bdf17b247840b4886682f305e421e8b7682f3122c24682c70c6206ec30882c320b610c42c5828f10c610f45cf8b9b172a110c50d8a1f143205e44d14863858e18c40dd86110582135c285920a8c23084426b84310916123421e861120b619844348b9f17362ddc5ca8b0704fa110c0b78863170921a6108843d0c22198416384d70862122c14a827f17be2f648f08bbb0fe2219e2218863a416142c49d461196f60a545d64211858e06ec31881fd0586218c432843110ce184414a827d173e2e6c5c2858104ea006c5c8884b09a600fc5ca8211104918461638631037607f4161886310ce21942188bdf17b22ddc0b4827f1776160413a801b09ae212c9058bcd0b821842433c43710cb21945f5829916ed219614a82971751218e21c82c70c6210f431385ed058e18c40dd81fd05860b1c31381ad22d118464128611205d2186671829717bd217e14c8a4890bb463c5a7485b851a417a42acc7510aa2ea242cc4d9043a07e242bcb2d177d21560b28b3890a705948db485190a200f40198b0690a32e440178b22909f2f648e18b76909b0aac13e85789097122c2468396861b13c41864849852e2eea423c28104fa2faa422d0ab17a9207e40f8bde872f13bc1cb48418886209486e91708feb06fc0dd81ad036a1fd2418cc4d05122e42417c043028920b62698289105a2c5c6288057253a308a416cb950512313a002c03d000920ae269929c9053122c065482796662c44597882588863f92411cc65190d207e6328c9c903b2eb45f28bcd17922d145ec8bdf06f2110c753481387ca3002408c48b0d29203e07786e49017435c46f47e989161f945f387e91735201e268828b230d20166328ca88fff15cc2ba87ff17b1200e28a851717a246645d847ffa3062eea3fbc27500263e923fac5af166605945cf47f389fa13123f8c16702d22c723f7cc530886313a376c1d105b21bb23f5cc5705122f7a3f4ccd905422f623f2c7e517522ddc1458b848fcb485c62c828917d51f561d28c948f7715cc2ba8c992306313202ec04100b91ece3d9899308be26323d9c46115ad002e2ba84c90c02145c2cd87790e1a042c00547b1823e))))) (q (q (q (ReplayFast.packedGroup 6 0x15c21c8b7706ce00b45788077037e06b4246843708562fac5ec84cf0ffe48fc08a906715da1bfc38487051686058439986890eda2ec43d7841f1f8a35648cc83a3030217c431d8bd117aa040c04a83e101de1ee432a413f82f207e409f8439172104fe0da815b03f204fc5ad8437085632a464c84d1022a0f2c646836b00ee0e7c643805703b504fe5ad8ca300ee3f54356867b0d0e1334018842b19320db408a83df191a076c5c68071027d0f7e8cc83c5182a3f6464a41b59646056c5808077187a1c243578b1e82b7056c07481b507a62f520dac1790369056e0ad83cd01d22f441e681791919056e0fc80e9073e056c5918bc9190e015c618807701e607b20adc0e900ee056c8558b0c82b703a40ad81f907be0ffc0798179176d0ffe2f5839f08ba122c2468179179a015c1ee8913122a245c1eb85a70c8a173c5f287890e2e1d6c0e8849287bf0fcc8fa41f983f203a440f41f983f20ebe59180e902f22c321c5c181101107e60ad81f910510e261d484ef0a190dee5dd8b771792059c0fb42a3895a1432112cbd908662dda0fcc5c100ee17940fc8031100a13440bc87bb22e907e6074807717d61ffc0ddcd91179106d61e98c9482f301dc855415b81d22efc03b90ab18c103a607490af054605e463a81bf037606b40da8433230610ac5c48c450b5e31843f881f681d3056c31890af0c4e0a8c0bc8c6b01d20e2a0add0af02f231ac074848b036a06fc0dd81ad0b5e01dc4b940e9854642bc0bc8c750ae601dc21c8c61171221442678fc3247e045437f870506f61ccc3b687af0b3618ec074837f0bbd03a603b82a3215e05e463a857318c2133c58e843910a248fc382876d0b362e2408a87090d12050437f87330fa63f0c31d81810f5e169c1bd815b02c21c043958c6308ba2bdc24083a30b9e31a43c4875b0346124c07483df07fd05e60fc847503f20e2485786350376189c0d6863109b20e8c0bc90771fee15bc3c29049058505e615181f9085610e411283af02f201dc0df81ad020645ac03b8b3f16b62dc464d8852875f01dc5cc8cd11992203464a422583f210e40bc82a3215e059442a8b91073e133c5ca8057214e0e8c1128b9883f30e2485784d9075e10640fc87f488330e2403b8934875f42bc15183890c62189c2f68810871717b403b8a4882f30a8c59c8389215e01dc0df8627035a12341c5842b087221445918b2f160e133c08a85731fee0e8c1bd817902122cac16d88d5141e0fdc505438b8c6242bc31382a30bda01dc59c917716650e268578627035a3fdc15190af0376189c318838b0bda0e221c5c475215e06ec318838992d2087416142a3886242bc03b8437087a0a8c58e8b0716462cbc5b38b32854710dc21e8851086242bc03b81bf037606b40da82a318d631842d78b890fe246ca151c437087a214421882a31736326466a83890946465c8fe43898ce62cc2151c437087a2144857807705460e2402a91ef173e1fd408a8b1a871342bc21e843710a20a8c1c5836d00ee2e7c3fa8c03022a0dec02b813f093e127424c84cb0d02337438587330caa0f2c1c487d3075e330a1c5c43d054601dc245848d02de0e2c5bd905b172a110c4b8438b80ee2d9a151c43d00ee2e4442b8165233e1a0c33587410946475c562902e83ef133c42d417980ee2c8c7e18b3880ef137c8578076822f25540f08a5880ef01dc21c8077074e045c5db8b0d03ee015c0bc8beb1792133c85380f301da2f541e98b44844b03cc5c0411798ca045a0fbc077044a0e7c0fb422580ee0e7c5e641f782f22e541508cbc80ef01dc3f58179087d01de03b91bb03ee212c5e641f780ee46ec425882280ef08943f581790c22137c0fb82a300ee314c3f48b2f23761ec48f4803119322d9400890090dfe1c2415a86b10d5e204c12081f12412306a03bc605103e20943f58225054601dc26f81f7071646ec62682b517f90e2e302881f0fd608941518077022f05e465482a1172101de0bc843f104a137c0fb812f23761b5c03b8b17056a209a03bc443007e402437f87330ae610740048387022e106438287430eda1c24339882509a6184418d84df03ee01dc0b685c3056a088457a838b0b8220421c5c38b09ca138424085948b870e2c27284e109022bcc2e1859588ce16542f8863f0d421d2487e45c3891616443a540778886122c4ca892d00ee40bc1fb85c310111b5e0bc84df03ee316415a8c0a8c0b0a8c112870b0dfe2c2438a86af02f232a459184d123290a8e5e4881f044a2c343f58bd9088607dc5dd817917d61ffc26f8fb30dfe1c2c39988250f5e2eb45bb91bb05690896151822502f2137c30287e516ee0e844248b9516f6016c2748b91007e4a7c80446058fd605e40fb8043028a47a40868c591776314c626857309a24852151c7eb03ee0a8c02191e918ae0e843f742a3844a2e7c0bc87e908860e845ca422582f204bc3f5843e82f3137c283858b03ee05e4308831b0dde0a8c36b87951082137c21b81bf035a2eec62b885d044a463c58b8c230202059c07688b7115e22c42f8863f0c091bbe420803b087a137c21b843103ee179426b85070b46314c62b8831241e15c4269882d07421fbc377482d89be10f4283883109a620b40fb8b4f086e315c4208b1702ce33ec611482d908210f426f843703ee122c24683d30a0e218458b8c571062) (q (ReplayFast.packedGroup 6 0x190c2e7463b8c8a18ec577474d899e134c5698e828b770c642fb85ba85fb135c17e85a284d313c4134413d82ca04f2396c62f0c4a17b2095c12b1f9518ae315872c8e97192c3db474986ee14ea3a2c2cd12b91cb629685b6897f1cb410844b1897e12c429d441183a210423a0c1ab037a040239cc237047200442558fa48e5b18ac18582c08e23396471d828d1b51178672b85e11bdd1bbe0798c768daf35bc8558d988d733fac3d446a18a3a17dc26241878b520b340c34695897608f22ddc5f9098916de2dd85b70989109648d84248d13149c0ad45e185123c922ebc5d70bc2056a213c42704991976359865d24f236ba0edc15b0632076c2df46879252248413688cc8c6705bc319468586b60d740d490c88d0712ec13a46398c72365230ec0a30c3a08da340c21d0bcd18e607880ed1a9518d626e91d28c6705946fd4631881a0392314c1fd042605043d382688c4f13740728089156e0412309c3e523161ae2308c221209118160b386fd201a01f22fac5571b61178e02a80788bbf3d241508de48bab047c24a44a7894e3daa102c055006601e433486730d621c2410284990ee5170e8d385af8a124b0a083c1d9020d16b614c8e6488fb076c262444d823e00a2225c7570ea61cec3a3844b089a184c0cf847c8a7314e439c419b8336291a2cac295053238e22c1c2951c650c8e524832312b515ce0d581bd020d0bae28a82ea8adf048c0ac4557852a0a6473d453985421c42294c55b01e23464396840289df055422a44e5817a00a2270c55703b5137e31986290bd904fe0ab813e894f0a846fc449f85423dba24ac1db04e9123e29383c2891b0a6c14e8dd68917122c14a827d1bc1122e6f682891e4109560168254890338547f88984883f35440778f6a85a30b443ec8daa883b284c29083d8883301a40328140881f0fd445843e1807648fc382876d0dfe042c089857507c2201c5f6826687ff00cc40743e189a648321efc28d24a10ede24a9021247d0ebe232864525163ed463b40a98152050202ec05d075e05bc0b38da8875f34340b48cf680bb2ee468a4023804601721c0c0230f990dee01185d486ef008c63c436b804614e20a7c023029d0da6011922e8143008c05042fd804631b2134c0231f25089601190408423008c86841db8046160a0e0c0230be904960118124836b008c809417980463eea0b0c0230f550476011811c82b7008c31c41418046070209fc5ad0bd903a62ad840e80ef008c292852880c704440c58140804703a40ad81b500c601dc0578039074205e40ed852f02c22ddc5e68433027e008c80a8bd1103a1bfc8cc81bf0e1a0edc5d841db82f203a40ed813f02f203a403180770742056c0da8039079605845e68bdf044a2f441bb8443012a0f7437f870b0e6e0e14250826883b748c45f24077842205e4031815b01d201dc26584cf05fa2ddc0ed8ba285fb03a417e822920ee41d467442fd87ae2f9203bc0e907420f340208063036a056c03b863505fa19840df82a906d22f345e88b77044a0dd41ee86ff02161cdc2bc8e9917762ec408f80a30f810da6074822320090bf607483a106d20bf40b08bcc86d305845d642fd879a05840da815b17a20dd4153cfd723cd0846074817924622d12031c0630dfa056a0fcc2db054d018e03180e903f248c437f870b02f203a45f5843117b208441d38bde842303a41d08bcd09161a544128223175907e603187090d1205e40ad803d00ee05845f584310bc617945ec8bdf233e2efa0b0d23101d1018e074923102f2018c0fc815b099e1bfc1b380e90ffe08445f2880305fa088c5d681dd02c10bf607483a700ee056c0bc87ff15da1704245869517bd084603b81790e1606d4074848d07962f441ee91e7175a088c500406380c603a20fcc13f15f6056c2c587050eda1c2437f810b007a01dc65b848f1962460c627857503ee0bf48b78aec83b708a483b417982f2056a0dfc0610446424a0ddc32d0e9906d60ad80e900ee48c41d28844835b0fec50a415b81d2056c1d38c9c82b706b403b848d158203a43ea80e902b6321c031c0631095056e0d683dd191a46641e58c151946122c03b815b19521eec0ef84c90a2e25cc1b485990ef21df425387450702119a0d6c15b19521eec0748077035a17041d083a5190e32540da83f507ba32348cc83cb182a328c26485170ecd06d603b848b091a25bc2308abe835b03a41d083a5190e325431a8627091606b41fa83dd0c0643ac64641ad891612343d9416189d2129a0adc431193203a403b848b087a215c5c88161074217946438c610886056a0b0c82910ad056e0b48970827f0e9c074c3af02c2056c09f80e900ee42ac21c8b91195205940d6416181d201dc0b0813f02b603a403b816f215632a40d6c13f01d201dc85584d122aa1e6402b91d682c342ac64e415b81d201dc8558857086204fc074803100ee10f485580771932056c5c8866f0d0a467a0adc4a309c6475a074c0e902c22ddc21e80e902b62c345ef813f00ee2fac3ff85c7037505860ad80e9161a2f7c09781610862460c1bd8bea82c303a4586813f02b62f7c0b78bc9005e04bc03b8bd9109e045483391ef0d021274108921282b703a40ad843916ed056e0748b0d027e01dc0b2843717d610ac5e4880d17b104fe074813f179203a409f8b0d03f2056c5a2839f179a) (ReplayFast.packedGroup 6 0x215400a85c1054e17941d08875077621bc7db87e08def449c56644e1835a0d0c153880f07422dd42709243038607640839133019e0f0a270c80f074e0bbc88482a310aa21d483991fe84df035408341ad85e60ba42d982a7101e0e8428081ad0386020404286f704de0ba417981ad03861bdc04280810a020e842d98878835b0e84174880522120bcc2f292310b82203c0d6885510ea21ba0d6c3a111a6449c0d6426f84de0efe0e184fb0bd216cc43283bf01561f8427081bf00a2421a43ec2e907420bcc2f480e711a6449c432487990f209be35d912724760f9c0df802904de0b1243cc2a705e60ba440283a1221217942f4923110ca007c417813a89c30d1c93184e1058904ee42d801f0b8204ea437c85b027721bc09d4873a10e2eba432c48f246a084242dc85b007a00e46b045959f02319473d43eb8b2a369414b8dd682530fac09483e890170a8471747bb853e38e23c4c80b12090a9e1d382a68e9f35b449945f3850e0a7472145838b06374223ecefb1c663c4c94d8dd0884f3aac73b8d9f1f163b2c02d82430be50a9e1ec880f084e0a9c3c48878854f0a9c0288427101e0a9c23e8abd175d11f621384d5101e21ca153c87d24620e8415383d910f2109c407878909aa203c2e88427038621e41d0807f0f8a21e423e85b30ba61d3a23ec87d084e2af443c84fb09aa0e844c481c30ae6203c23e874f0bba0ddc0b0474f85d221e427d8427010a020426a83a1246221f4407853b0a4221943dd88450e9e0a5c13e84791dad11f626a84c1058a17a4112847c8f5f1ebc715487d884e21e4407850107b221ce439853a8f3744243cd487b98ca3df223cc11f15010a9e7878e351dfa3c147858e8d054e2c22213cfb908f2203c43c850107b221ec213440f9166103c45546e583021b92213cacd00a2109c84e853a90f70f647dc847910f200544078661158e16cc32782e319a614e42f685810fc121e64078bc707b111e623c83d890ef37441508f1288f321d41d0885501ce203c26a8bc710ee17942e985dd23a6050c2e8847902b608441a182ce90ef00542e0843f0a7612ec8ff85b1221219647f5802b027521d642a882e8b4b203c0d64539868e16cc1bb413b9b1a169429c813a90e712cc624909490e333048934857807e215a20ec4b309561072437cae923fd21b61d086ba847f056c55e823e8b4b1694855837d1c7227fc7134869901e0e845ba886910de0214436486f8742039c5669127104d21b63db810690d73f5c8e248698efa032a433c8e107f6295a25ac44907b10a8e25a82a2900304cc400486597c214ec8e9851f189242541ee4863895a14ea1dbc3b71de1218671c90ab1e0121764e988cb07ee27623ebcf7d215639da0d6c8d71316235c3eb81ac90b735e401a8dcc90af00e46b443b79afa37440c78efb1da63c4c1db8dd087bb21148558ef71df23a2477d83dd1d652156009903c8fab310454845158a2a1f52429c9a914960c9c51d481f8062417200bc133002d1f2e09987ca900b08ac40f43b7807a0eda031c03500c51f3e06787ce8f93458c3e442bd89760af23d1c1330f451ff62c288048c77190c31d464182a21902099c133002908f618384ad09561ff411e4821810e020c044801500511b5614686d48c1b0e8c30646e5838a208228dc0330dc90be624282f88813102459a41f988c607e2112c51b044921466e48edb1c524a6c774484f87da13e236cd2a113e911e67148d751db63b747708eaf1dbe024c36c420f9f96083c23c484b85360a746f840e780223f3a00cc0410116006407348459c5e38c47098e3307ba387a420cdab1cba398c72f803d0f4120c677e8dd31c6a4a6c78c441d89761072416cf011c5a0a846e645a59e023b4471685a51b9920a62ab915c904f0f0c1ec48239d9a3ba4714828b0f55207e2f582f28f4f0b0452887a68e9f00a43db874e903b39446328f4c8283049c0a0481382aa115a0c2d2e712ae061453748119e9e319472a47d992a62a3416d8a6a88331b2c3ec406183fa084c03085470831203e28488068fe3292c3f88a3c901b29945584539825e14e2403c9e3126627dc28289f5100e27c2404c80912a51b2e3f586cb14e10bee19382fa9013252c4ac927f1255201e53389a08fb31f6452247ef8fde29aa402c30b04e5200e71590ab1dd513d627a894a8fff11944a147f5864e297a3f8c32d13511fbe9728a8e8fd70cac19489ba8fd343147e847e5a212032a3ecca3d149649fc4d447d58996222429942cf93d224cc16789e486273ac47788e871dda0f747774189862e062424a83128fa718fc80c45f98bf2283a3e6ca1f1282118451247bf8f7e2a0a3bec1510ef90c6618c83348c1f183c71647c1868a05023ddceaf1dc23a1476f83dd1db91ee608e8125087d12a68519246842b07d480584a90429100620090148af341142bc451988ca42ea1eec519013a0f7458191e68f6715d473d44ed89da16fa3d7cdcb05423bd236cc5190db11eae71490ab1db517d601e8da48aaf17d42ab82971c191ea607986048f3314242f34795836e0ae412840d786920944126836b01ae433a3a2c5b705890c8e191874505b22a8a3a2c74512cd09a6134822c8f1313541a189fb0c9e176c3a4477d884611521c9d23d07263e1a2fcc93908c228322fbc5f90bee1f823bcc4d50e911d9e040909a8b9f))) (q (q (ReplayFast.packedGroup 6 0x25122dbcd5501da366a2d9c6d301d116c62d485188b4b23fc47d88c28b3b00e45644597850e0a7c6ec458f838e22c22b9c1d5039622822b3cf4d215639422a8ce3f050239b22a7cf1f1c960a2c7a9452788b2409c32c44c19a7e059c6f6448f9db23e5c3d5437192ee13041b8412b82563c82214c48f085111261cb83a8877f3e5c1df84491de9148e70b8e4d104a394a1b8cee506e2374a27dc95322822552272c0bf09c9138655a89111dc1137e5f3843e88d713743a442bf8b6e0afa07ec0fd08d513060b7816919f1129e019803d19f9127627c83a8864b167424e859684cb213c82d420f80ae2b920bdc29d1e890236499808d0a26083c502817a841f023436c417b8cc607d472a405f8b16017a095cf5d05163942046c9e313e224cc0e8808d07ce129c1a1864f0b6617b4095864f0b6617b42c583430a0a27cc4f187fb0a0227dc0bd817919a616043da89e113f62f14468417b8ff617bc2fb89e7064a441a095c12b1ae502362f3881113e224cc28289f313c6179c6b985b10c8227dc04689e502f627a41a1864f0bda162c4ce89fb11a2083c0bc853d00a24042107c7fb0bee279c4f7832504ca1f6c0b38d3082f727dc4f881d10a0a2b7c37c875b02f6162c68589ee82f727c44fb872d217a0fcc35e8796811b1414754808d0f2e0e6c40e412b8a0205ec64b88e31f9604ac7e0820f088e153c2fb817889730a0471344a792660b2c4f24127824e0c5a247cc551cc20a4c74044738bbe3922224c2971c5510a672a8f47053a3d821f3c74f13c50efe7cb8ed886270f9c1f442f193b623341fd89de85d312ec43142d1853a28ca167c4a71cbd06e61df81b912460fe456e41b987ea0fec48c414f907a39a207dcd870516367207ccf8905163cda046c473221102063d98e4280ef3e041458f3280471bc4168402187221ca200cc40f07f62642006c02101f60b3c0109005101e0e841d380af01f217742f28ff7001a163c00c400d86920d140dc809b001a1da45d783330c2a42ac0468c2880330b3c27d80f902ae17742f28ff70ba600841d283a10082008c03b86890032020405e83370052048c0a78fad0cc22034213831281f30b3c1d382e90ff603e2174c343068e0ba426f40f980420bc407c8081074e010421442cf80420b3c07dc0fb00310b3e40782cf0891008e0d880f900450b3e1a18349068e2ebc167444980420bc407c8081101e270c15183a7008202f401490730f710bc600c8020859f0bc416744298f721392213c80f18be2eba1f5c62f0c550efe4938aef07ee2b821decdcb1dea0a3476741418f763692091c12302810b3e1a3878518490a9e522868b1289049621f8125085109be6e7880b1e11070e4ce8581024e048c3e08272833b0fac7148dc905423ba209dcdc91dd20a3476640e78536039a010c3a50041041e1b78eae81cf0a24767408d8f9a0cac2fc407f9c563194775402181ce01fc80d84e102760e8401082a7101e48c41d381bf0fbe02344fd89c310d2109a046c80f00fe039c1538107019e09bc1a1808d0785039e40782a700fe04ec27080e7159a0e8437b819d104e12ac25d852b0f450676330882716ea193c432408d8a46149c0da8b7480ff3ee41d3808d15520e840ce81c300fe00846b981ad90f639da0cec13b101e2b1a046c021103a0bcc0ce82a705d204ec4078801077e0e84046419d901e04ec43e82a6827f20a42c0848a82773ee42c68021874e0082046d127175d02166328de6804302341d08021101e021413786f6811b00840d682a7010a09bc00a83a1011a193c27d8ff703520fbc29181570e5902360d68021010a09bc7dc83db0742449c0df8805101e2ab406587d5224a3aa42dc88670b8e10c41668860810b00840d682a7101e16944fd8107019e2dd41e14021891e070c01080d5035a0a9c4078567010a0e8440091270d761894291855124620234280813e811b2aa40464085891e008406a81c30ace02140d682a7033a402c09d83bb09f61f120cec48f004203540e18567010a02040d682a7101e2aa477284b9077a00a4918906508f2208a09dc72d10d90086010848f054e203c09d82cf155213ec40781ad033a0a9a09dc021091e0a9c407813b059f148c29588728277203c153848f004204ec27d81ad033b20040ab84490e5a21ca09dd231035a2044010848f0386203c06583a10f3631ca046c19d102100862478573054e215427084fb011a17742e9868902ae0084413408d854e06b424781c310aa021480580e109c20234396813b0a56421c16781bf098104ee24781c310aa021480584e1074201fc09d8827003e20ba09dc13b104d023676d8ee7011a215c877408d9db635d401c808c8f8b055c3e28aac90ab123c07081ad054e2aa476d8d750072215477390150e1219f476d8d7500720384046c0b5231a0234757852b104d21566ba803917c238a458487090cfa11248c68eae891f06b47dc880f0b4a123c1d09127037e0f6c4028aa909f6215400a82a7077621d40ab85c10e5a1af443748059db638a476e8e8510d62c223f0ce291b920a2476644e187960a9a247c3a1224e234a0d6c2a7035a123c270864f03b2041c06783430386490c89985db07861a262918688891f06b427087e105c6203c24788711599123e0d684e10fc2039c1a182a7091e01440da47e189c211d47dc84e10b4a) (ReplayFast.packedGroup 6 0xd6c20f82e90c6a050c31181a70586432c03980d1064610640b885f681a3127c068417b808a04640bd84dd0a5e432c86f9057044e08741b88975114a0cac2b087ee82f7046426e90cb044e087424f8051258618d412641718f160adc0dc8769140d046602283d102e20f2c08c80cb05d205ec10dca49148a11944a2417b82f60b84315843312fe17cc22d841882f7107c20c817a82330bec21481190c2a0b84174897e831329c492d8a9282e3086c23582ed0ca60884174801509aa1f8c3de91d30312213c126817088d711ac043847d043511ae32982e907ae0f4402283a9045a1f8c6028377030a148424780cb20ae16f4235452199ea243c408447d851e47a47ca42fb85f606b2235c28f12fe3e5220fc35d06b618948ac441994420fe679d88ed07f229d21fbc5731e390bc651b88f304b22a4a168c1af036e1d3a15bc85d05a20fec42e860b05a1005e82682e9002d0ab619789f6808b01145e342778f12159a10dca4920ae0bec42b41cd952a29740f08a8e82e34b0c331880d1c55049e29087e2808b10e4022407384ea049c139404587ae0f4413b845d008a0bec174852f056e01cc26e821b0c6a1e8a039c2f11351011622e807304ee0f2c1e883d705d20b841638171008a0fb40dc876907ee0ab40e6832f21be107a156c75d07ed011613b807305c20f44174817108ba11bc163804482e317743d984dd0fed011602281cd224a05c45478a57055a254a1dec51f0fc509de1eb83d1079601cc22e852f08de4134174827706ba0d6c31281a91d8e1e2415b84d5002d0ade15b83b7a4e2291a15bcdd11afa3bc40c782b685f7291c46f83fb14890bc636b86d9031e1e1215bc9c5138e218c4de427785d241341eb83d1068614bc14784dd1f4a437c31a853b0ba2003c009849f06ba0d6c31181a5034e06a48608fa904ee28242d0832309c20bea068c789076d01ce17882c708ba01cc11390570832200a039c65305e20bb4163845d0d960adc61b86c71012034409b8073102a29aa15bc3471dea0ef46e582a1056e11ac71542f188ba11bc29783cb07a20f5c23e90df05e2415c2e9878907da1ca42d28ed88ba7215c52442f1893e1b2c61b85d325ce1b1c17888ec88fb0a3c82b847d0f120fb4428872991ea29243ec890f08e621540ea854107f62aaa191c32312fa096447b46f19db635d47578d211dd21bc477045a58b4a1ca43f746c7935a26d44db86c7117121a6028824d2585219e4768a8b04b629aa432c16902de340a431c5410ae62aaa422c8451d2115ce0e88572849309249764857928a29142408a3c85ff0bfc3da8fa88b5b39646328f5288e7215c524428f88e60a3c43185ad1b55218e14982911b6911ce239884b9096396414f8da882f705ec65d8293052e397a1f8c39b07e105ee65d817b1ca11a8635083168f173e746488960893f218c24f428f852a0a3c14b8dfe8bdf17bc3c542879db23ba41438ecc90c7218c6eb82911de9218e14982991b95215e2fc82db12b5215655c82db12e9127e76c8ee9053e3722129c12304e1046624f81191f4e36ca033c06720b6094a0c4c51d068a3eb40c4884f868e0adc1bb441f883e365a24fcdfb093e3982422cdb70542384a118c2310d9e024c6bd44ef824213ba41ec7690f111ee63dc8e2e905f37cc1508f6880ef01dc7334825868a09c2301c42504b2180a411c0890019202e1ab8652900b355c1458d32900303cc0788cf28d0f34240778d6885f71a1c47e8901117a0bec47c46878d0e201417888cf117e0c0c46045dd886e10e416745d38bba174a1eec3dd108a1a8e632882c8c77026c157cc65176507b60f68e6715ca39ea0b8c3fb02e2267c09b82ae85e305c448f8e73116d0abe1fd8d1715d50736343863b1002072c0b88493120e202c45b4045808a0bc431d8823104a24bc4e589dd13b226fc4eb81cd067e16a415785410d4520961fd81d5092624c440589cc904718ec40088bf119e228446588c71176074419f85a90a821f42125c2ff04951a1e34388b49003200445847b38f6637e47b5828d1e55202e1578756900b248c48183031211200649188c9055a240a3fdcc6510791f6e6928c651a111f36019803d19ed1f16003851a8f830a140738e268f773194307477f8efe3afa3dccc651ded1d863b08e388f671ecc6f0829f1e7d1ece14282871c191d1650b874505d90cae7438d2322a23baa18ec981063a0cac4c1479b9a2642ac6a947859c0231946d8440f881e263c1fc899a8de3133c37847698372164456d472987f6477455c406580ca0fba331c66318ca1ca2305c3f5118917ce2f9860a8ebb0cbc345475b85360a74702474f815a0552396c0930a351ca672d8f2905163da237bcf6318ca397a378c09307fd1b6672f90ab1ec51a2e7328c651ed11a264b58979064225b2331c283053a19666328f388c7339b414f8dac8c5710fc7f580228be717cc3ae46158c2a18ac1438cda8c573d0c1418e808c2b3dbc796828b1cc10b4642e88c907f22742167c2cf05a239ec14f8db08bf32a6c55382d912bd0b3616682cb05b2296a2fbca49148a28e405d89448bdf17bc14c82811bb517be6ff827f1e5d17b66a380ed1b25177e01e803319fd177631c80f101e633c22e9cd771de203bc69140a9814e02a21b4c11f06d116e67e48d8e87ef26d445c83f7135d0b364a38957059a)) (q (ReplayFast.packedGroup 6 0x17042898185128a0b4c51c90f5144e15041a085a708ca07443228a4b02e2290a044c50913c501b649589a102fa26d41f589b700da22e41fd8393136a26841f589b700da22e41fd8e150ebe1bec25789ad08ca43d45e289a680db26844da87ed0112055c1c889b900da07641ee835b24f602ec31189ab081a42cc3e7820d0f7e02fc16090db005101b60ab8391137226841f589b502e626b42408525157a07f4104806c82af0fac4db89b502e60fd40ab89ae854b142c0fcc00d011905d617188e282e724ac4da81f913720a944db817511720fec4db81731172405c32480510a7a407a152c1f90a0a26e20fcc9b5093a119402881731172125c1fd8759054a19fc0fc90d482e705cc4d043918a162682152c92b135e15544d38549136e11945e241f983f2119449541f98c8a14f488780af126e1d643b8864500a214f40fc8565136d07e620583ab0ad20f620bac173101e26dc02887ed08ea05d41fa89af0a0213dc4d884610bce2ab20bac173101e26dc32481d100a214f40ba89b108c241ea0bac823101e26dc23a840d00a214f404682c708120a944d7837f003a1dbc4d680cd1ff6269a0b9c17502e605f628589b882eb203c4db805107ea02244d78421135a142c4dc81f9136211bc204417380a2189424089ad07ba49ea0abc9b502fa26cc1dd83f30fda0fac4db864907f622e435d868f12560dfc1c889b103a211840a584930eae112c127873b082628444dc815708ea10fc097817502e60b1c037850b011905f64da83f302fa22e41fd849d936e0fae28489a087bb0b844958393935607844d443618826161a167d097001a0412162c00d021109ce02390b284db011c021906e84c309c4139801f0d29089611287e283e7203c3ea826d096507b626884d31ea504867e0845707262fe2067c22b001901de146925680cb2fe4032821880db24ac4da89ab259226e2012c50b081a04141eb840d020a01b402381970a8e088452991e9004a048403b81ed0c3a033c0ec83610c421894130850309fa13141e6852c819f011c8f4822103da1874529802505da0b1428183cd07d501de036840d020a294c012804723d2065c2a3822121a6038418d833703b20b847f78ffb06ae44cc061850309fa15cc19a85bb019e11bc15280a503e6203c070821b00ee1f54259826d14ae26d43728a8484db119482a41f38ae607cc3fd856e84c3188c2c441ed81a62af439392da80ef07b403b849d18ca429c02a8e1a83db1e6c0f680551c3642ac751406d8a16176c03641cd8336200a036d0b3044e07340988221017e103427e826100da3fbc3db83a914463fd2036c2c705da1034098806d04da008c2b04261881a089c11082c7073e16c41a582e10ae603841ee83cd04c21d842ee87b9108a0a7c02d84fa84c30b3c2b985c50b7e0dd438486cd04c2156c29c8b0f214d171634585950b8a4a6c42045b188ba0b1c13643dd949229144a285b1147109b640780e109e6177402886f710122af41ee819b0b9e14942ad826d152517767798eeb1d0e261c691406d817e02f426f847900da00a22c7c80f0a4a04dc12943dd994e066c77941cd8bb642cc19b835705c245141108227015e02fc19a840d09fa3fbc1e681cd07523fd418d8a230f6e20d440c8843107e0c8c3e341cd881a3fec1cf845d0ae610342a3831b01c211bc06783dd0b1e014432e87fd0399176e1eb90b28b9f29ac8d68a8a8b8b165467f8dab158636ea2dfc75b0c7116564178e5a8ac31cf43bb4395a09a474c2b0406d872a01b20f9c56f21563a940f98d548adf39a470e81631a29055604e856e80db055403645258b2a26b227dc5251b9912ce40784fa84a7203c9604249840e349a11fc30704a5033e067823b049212cc25d85bf047d16f663288048b4b13348448d188b43412c2e745958d8a26da2c7ca49148a290c89c89a88ae71d34735456182621a8229ccd5f053e3412292d0a719f1148626485c489e71b2c3f8449d9ab6344c1458d348917122c3d644958c960cd2247c1c50b1d06fe0df849c8823238447885a90822228a235c57315cd1046476851911e1027688486b880e701cc115809c80e70274285807285f70a0c6e340738822481c04e83d108d6104417485030442474c3d180150f7a089c1d48045101601cc170848f071e12541d4838f05f610643bf449585e20edc20c85950b22113622688f088d7104404e846f008a202c235848fa09a0ba41a182e10b7e1de217dc47905f511ae208920700e5116e0658aac889b43e454840738822027419b8072883f29845464417871e0c4a208c5090139039e6e580e71c550bee412849483bb238447888a3259223b204ec00d082217942ed85e90a0a13543f182e90e92474c28f853906860d241a282130136170c0ee8367187e2c4c6068c3300aa3ecc019809d0dfe1c2432a86af021a09e4610811305f62df45eb8bb28823203c5e341538c5e1cf4162815309e50f867a9828b1e3d0e4e3178fa887131794832436d9ab6368c0768f1285a30b4422a432b851e473c7ca432385b2104217dc4d1103d0926292824883d307a422642b7901e20ea0edc36d082d07361a281da83730a341f04183851a060a0bdc4ad072505c624287d0823307943144045808a01cc00684d507a20e22068ca4b039a2562039c3cb07a20f5c08c84dd043a089c0bd868506ba) (ReplayFast.packedGroup 6 0xe8c31940239be631946d584dd0046473467f4023806e37cc6e58c651b5613740118df901e62344284821d1b76081412191d31b8500de6f98c651b56189c011cdf3004610346e58de507aa359401b8cff01da0e8c31988a2806f31949188daa804737cc03980e1104633fc0118df500ae00dc85384d3044e36aa01bc073104633fc0118df500ae03846f990911b56134c3cf402380e6208c6f9840d0046136c01b847b1b5500de6f980730a72370c0708b090e1219f401b83d71ac9008e0058cff0a72370c070813100b6009426790910ee636ac37f87091586042c33e8dbb006e01ac56590071aca0aa46ed8023017a02fc2ba83ff04cd016610e90048017026400583310136084c1a28347069230a46069189186642e45bc8239046e30ec5a4850f0976007c2658279184201641558c250222063c0364111868a0d0c8698bb302fa169419687f480b30d141a38343149a293c18f832107b9002e198805902ae002c6148b7d0a2230941489231162605944a2400b84260d141a4834304862e840ab800b0662320c0de81ab0a3648c4088415780b20cc410981fd06920d0c10180af00da063c1f584a50b5d016604d805901320aba02cc33100b2026624e852080b346e41098345068e30a4610851105ee1594612400b86620a1424e805903f646e42908c29187e3084288827b00150166198849d0136084c1a283490c76090c515805901322d5417b8b4c80b30d141a48213048628ac1a18a2d099600e4632805917820c840ab42858662026c142820300da01640c7c18f16f90166109834506920d0c1218059145a28ac386831f0d4a2d045e042858a220cc4109834706920c741218521015e02641428b8b18b6311c155827f152d0a161098243068a0d241a68b8718860a14249434d84260d1c1a48343069a2be455082ab17050c76198834506862df46148c2524622c4c0b2831c8acb0aac5264521894a146e1a483430b8514461139172894b208c3a043df82ca454a182cd8101de3c420f1c61b1025027604e84de8347089c1c4418d81da12948fc81e2831703b40798da0830715b42b582fc8227117c78e4077807a0d9c2ba8113031a0de48db8afd0bfe17ec37f8705038a062c085876d07be01dc8bc8149060a16a437486eb0dce1b6c0d187630566023c2888182894b015c2748ca486db0db407780f31b05118e0c684a50a410ffe0868028848b118c0fb418f831e30a20c6c4c90b3641841bc410f8ab62b22071c5410489014e04984cb07fe0d9c28b818d031600b43d28ac90ee6146c31e86ff01c61c3492085410aca1dd40d1810f00a62d0a2b0c16500f905ee25d817a8aab46e42ea45498066128a204c8230811070624e81c0891f072c2474539901e049a1c1d20b0e89076e1c181da8987133c36a417b898605ea0b8c63f02e10bfe09982fe8a5b0c6c3e0413f83d604fa292cd6b18ca362a12bc649030217c41c5855b0c0d073e0e780ed04ad146628187f282233dc4080406382222a7c031405b8a4a341c6eb8e0500b6384426585191ace03b429c45198a3236d426c85491c0a016c70884cb06fa1c2433990030a4a341c28c8db50a5a383c2a4821d044e36f42518df08a93381401985251a0d14b61cf805b1c2238141d18e0d0996381c2928d0700661dcc02b87090ce614b202dce0500b631946da405b80b6424229cc7c5214d14ae26587e886d7015c3cf41b586d606d404645258a3248c46da451998ca381227dc27d01ad016e5d2805b1c1a0e8c1d2851880b7016c6de8223043a08846838db51be2375c27d8e0f073e381c70280571055016e70285251c0e016c29586690d4a14e46838229168236d229cc0330a5b01e40798dd68a5713a402d870b0d62479c1f28e0904821f7c6e28ca51bad14965d283a1073e14666838e0f09f637c4012807289f705bc27d85191b6a38346eb80f319ca134c70245199c1a01bc10e8dd71b7a014407988a3020a2af489089430486371227dc50b07363814703803309c619a4339870b0e1213ec10e8dbd1fca110406544fb9c0a2c246da44c581de1e7a18ec31d0d1112be2f887d2850f132c25b427b850e09ec14980d6893b026c05790e1168d124e17b8a98891b18dc312862f0ad21de2162c0d30589083e6328d0d1c9a083c72c44819a8a0a2c6984473904641ba1afc1d906bd00de01b918c839307140e4894a88974814147443f9052159a213ca49148a022452044218c9e0b8c38f413d852a04f2119c27f04650fc6268803123610c5626d81430ba2175c90342bf81e61e7a0f1c05721ed035e06b86591c8d035e06b90e11b11035e79c8315215e3c9c0f18039246213642f38b2d043a34dc7d28de31d2e004476b805101da3f74302866d1e8619e405a918d012a3af479e852b04760afc06b8abd11ed0c568578f271e5e0fc41ad836306ba06940d386230c420c5416082cd10a50fc676b8f2f215e3c9c1a68a3d05222cb46f14215843a0852002c16700090c9e89384188173024c35f86790eca2fec05c8327012d0fae21391a682831ebc246814087bb02547d7876b21850b5e2cb87931be10b5623985f905ae0b544b343bb87e23b1a1c9ce1508ca23a21c8c6470b9108363ad8594820f3b9c6ba81071db505f601b8bf1249105ce01b803119d9055e8c2876b012d02264a280890b4e1462044c089148e)))) (q (q (ReplayFast.packedGroup 6 0x1646dc418d821e358c55b8330821f0d1467e80ef007202bc1f98dc9010a36a40878de9031a37041a383431bdd063633a8241048636e410e84f8821f37240428da9021e37bc0c683471b8106361a28cfd1b9202146d48675031a090410a8db8868f18d428481c4821f0d1467e805701de00e42659015021e1c5c25486ff0e061284385876522fe470429a4345807202bc1f983391bde3724078852b1b820d0e20083db09690ce66f390df066331946d44079845233f410e8db91b92142403c83311bdd01e602a8ab71ac600b407680790cd21c3435883390c6a370219ccca504863902198c22919fa08746dc80551b92379c25390150e1219cc03c80ed231e358a196d0e11b522d045ed86ac84af03cc67241c593e2278c499806d026e071419489ef13ee0ab412b4329900e27ca190c1c505b24b5218fc4f70d790a56918808c82c314e4843411d852a456a07fc025045902f607f80bf017a047401440d5901e03540698160800723c4470800311d9060e0b38182860b00c456a418b83160c120dac29503690a1655682851ae234547348e7f1ce20c760768962850b31946aa8f850b6e0a147ba4315808e442410c923709de00a20aecc651c6d037612080dd0f690006000815c80a700040294077800201da188c00118250c2600091668603000434e42fd80021a6a17dc2fb0bea38b217dc03f00763732073c0e70a5a0bec6d242f783d21e9a052cdd11df6022e94d8e32809f11d4046404191c2000e2d488a305a6228c232846a80030294180800105fa000c8c78bca800700040018cb5060201040008003196a32141808b090dfe1ccc20d843b172501062168cae8007000c045830907361242001c08b05ee000c1cd857680070104027816700050c2617e918f06010bde1d0808b8002022c59283a50611022e00083090082013c01e82fd090e120c0b384690e7e1d0c39b870506fa132c65c83150652305c1dc8caa809f000464285fd073a2c84188804102ce121c241912d0e390106196800117260e6c30f4003890e120c8418b088003010400083110e32196c18e400185fa01041e4831f00021c2c37f804f0e1e1c6c24484850006126c1d8404fa37a3312000c2fd00820f242448485090e0bdc1c38385000e000424c837d0dfe1cdc1d983a5164d010618f82fd0912121c2fe844f09960cc4020882306ea1bfc3858321070e154c027822301150c7e17e8489090a121c1ea83cf0bfa0dcc18f849b09320ec43718384863f1224242848700060c7c1c3800707650cc62fe8577099649a417b431185fa0f541e4831119410ca61e482fc863b0ce42fe42fd85fa0c0418e843d0c3d0c76180831d08620d3a18ec31d0662106c39a865f0e361c141bc844f160a0ca2198c5fd063a0e6c64283310bf90ce617b833886630cc419cc3a516410cc6016805705ee1c54339919d185d0c7618e8b3d065b10f4180431d88ee0e8c5b48477074a0e6c57f8b5d090e120c0b3833905ed0c462af8c8a86030cb4180831d06220f4c1e28b6b16b22d7c2af871d0e6e197c37f8fc7167a2e9c5b1432d8bfa0c4418e844f09920c0423b8331092200fc196837c86630c0423b8311063a113c596861f1f8e0cb637f87370abe0f341b9430185fa0c4418e844f065a0d3c198842b06010cc626485fd00720df4382874306860cc424843438bfa00e4264837d0e121abc196834f0ea210cc30f4331890e120c23384690b8e151491890d30aee059c30f432d8bfa00e430c43218912121c1c6431d86220c7419082fd099e11dc1fe832987960dca190c31d0912121c2fe8b59074a0e6c5908c8500ae0e1c387871b078e2c14645431f8912121c38c87370cb61bfc9018386863b0c4418a83d5079e13fc1b985fd07721cdc37f8fc71612187c5eb8490862b0f548908489090a0f3c1f68a7286230c4417ec4890906101453a42f78912121c88a42bf86fe4282155c29f020a1384013852504f60aac1cf8811057e31947a88f4d099a156c2948ce508ca249215fce4b1cae132c3e286b485570aac6328f511e963d3426682af80ae0afa14fc39b004e149413d80ed053e0aae7258e4d12c6395a14fcc651ea23d2c142c4cd06d509ee69d827998ca34320c7c50b031d06460ec88230d4d060e1448730826b1c4409a805b0512035a09ac28b026905760ae81650321002e0058182824b002c09240a9801602a2112c00b044900960058024847f002c11f4269801609a2135c00b06d1048e005812284cf002c17e425f80160dea123c00b06ed028600580a08473002c8994179801605e20b0c00b02c10476005811c82b7002c0ad42379046411a109c00b048e0e020d9c1cb248a40040d9420380ae12da0dec2951bb906d614b805a8357219441c418f801606d20bece6318ca3d9a0abc33b0a31044609b83290dba236c863819f00de0fcc7c886aa8217004c13587a68133002c18a4049853e1804231403797f23f0482d40239be600dc6d5803f16821ab43838023202a37f201bc037246233fa01bcdcb004637f426587730e1219f401b8d6501da095400386b4806f31946d580491e46008c6fe84cb0ee61c24339803318ca36ac04c8df900b236ec02a807b006e379204cc0231bfa132c3b987030eca1c243668dcb0ab603cc04c409b843a412204cc0231bfa097c7e98fd10482370c3ef8df6806f) (q (ReplayFast.packedGroup 6 0x2964321806d00a207140ff8a5700a207140ff80a5022228e2052c46514ad027e11381fb00b1022e527825b14b101e60e2800581a63bec00280791dc2160c8564079800a034c6e8809f1d7d001691880791e1e034c6e88d2902ce3bec04580bd000a3c4c871808a810b11048ff400581a602949188efb00f23c3c6948fb30e1219cc0028e8b0a9242bc770400580f23c3c6948fb30e0a1d0c3b687090cce13640698dd102ce07dc76984cf043a400c8058105001e0ad41868ee1010a0aa42e38299114a25d416f832508da439c00240d382023c4c0848d290b1a01e47878efb1f661c2433990d31dc215240694109a4621632080c1fb0b19022e7198efb09a634a458487090d5e465203cc0791ba210bc0454079874e34a403c81651dc242bc080409f9c6604bc04f8876820338cc097810110ee3afa080c42d011501e6045842d074e34a40178f1302021c24339839f00f1040691f8efa8117022c21b8f12817b087405e408b8b1610e40458dd081a72164745407980f234a205ed1511d15027e71982890a0e3b4a045cf13074e3bec04f90af0115027e77d8f0d022a34a41ef8ee080f346847814069907206ac260405d85260a4402d402d902200b49188d40805b2044016805d156e3d7a02ec06f011a3d3c01984cb06fa1c0c3b28ee5102200b410e8e9d02c603cc7ac839b07923d547ab82eb0c2500b6408805d1eb23d3c6c780ef005a3d7c0808e9d040a3b941a383e280bb00b41e88f5e805b14bc6c7802d00de3b942dc805d1eaa3d3c0348ec307363d642ad834280d3132c396405d80ae01bc2dc86b51e9d006e02c801b061a1984034803b1c523434725805d073e0e8c726881d00ae03cc8df405d80360c340348e4b0cc2343471480591caa01741cd87a91039017602e8e4b1a1a016401d8e4d229e4682034c07909ae006c85284f10432198418680690a16046c13d8c65017a027c1cf83a301a6151c7a5881d025a0abc3e5810882373b6c855920b0fc1027e00d90a5061a13c410c8509017a0e7c1d1809e821313347a840bd80364294632830d0cc209ec285807909ae01647a7818324163c7a03cc4f10036086485285090cc20c340fe850b00f202f408483a3103a214408c80f304f504661078d3b1c963d2c0f682ae80330064207410987a60ea206ec81100b201740b38c651a7502f600d830d214a142c1cf88111446032a03cc2ab017a0e7c23c8078817b0f44082809fa24e037203cc13514722924523821b0f3a2512034c0bd0f32042422e84f100d202f4284821705760aa40e2809f00f20ae40fe8e291d9a141476d8119085a2c242bc8ee282333b3471480591dd206e45244109817a0ae404240bd8212142c0848223036e069c8c9810904460ae405e810100f206dc08c82ab07a2138446f411987a61eac02883cd077609da084c2b9017a07e2080c21d052902f61d383a30d020e7c03c82b9036e065c3d5805107de037204fc859013e0ae403c81c50f55027e08c8223043a142408d8069057207940808047005202f40cb881d00a2027c20c40bd820202f42858119043a01a415c84f1073620440f28051062a032a080c0bd0a16088c10e8079057206dc0d381010212086c2dc4109914623c44768465102102f62858119044608742848069057206dc0d381e508ba0e7c1d180bd01820aac2708051114623bc29783ef11ce080447640bd821202f40804119843a01e415c87aa81bb106440e407980d2069c0db807902460aec0ac82b901ba08740d7822304d209d4284811902aa142c1cd8197057a048c13a858504e2070c0a88a53047e3ea402886f082a3011418b81c1055504661cf81a7036e048c7db827480f3046406e822300f2087428482b90a16481c155413f827e29dc0768d85051635aa09fc4811a19046606e821d05723e5411180790a1206bc27881e50a06142c15591d30659005e0db801680f3037410e82b900f204d408d829c80f30374111821d0a120ae40db81a7035e13c403c8013003e046c0a8811900b21f840288fa90426032c36f83a3073e065c193848a80f30374285821d0a1201a415c81a714a601643f0831d0412056423783310dbe3fdc3ea8623240e41cc2f084310ab601e409f8e5086630ae406e821d0fc2014428585090ca6099a18ec1af034e13c406e850b09ae087415c81e5063a0d6c50b91f7065b16ec19a431d80b2163c3f0429d94a604d206ec5e70572037411bc1c51c5103760f584f100d2085c15d82b901ba08dc09a40dd89e207ac034821705760ae406e81c50fc108de27882371ffa01a410b82bb05720a7206ec06921260ae40db84f10876135c042850d0426167c06e8fa8853b0714046843b0b250a6e01f87cc807700f401d8d10842b289c52288df178a291a0c6c9551146250c5e28952821f0a6c14e805a812b0a5c27d40858a1207e203cc39b08a501666e4808500b208740e2405980f2358c087833919fa379c02c8ded078e37ac04a82550cee19ac07680390bc636e2087cde71bde01e46b180591bda0e941cd8cfd063a37a203ccde700f237bc1989231094e0cb203cc05907aa37b202ccde7010a01646f78ab700b237bc19c8cfd1ac603bc6e481c5043a36e403c8163099e016a042c0851b51016602c855b1b91016602c8cfd18ca48c46d44059831a37bc6e4810f1ac603cc63289871b52) (ReplayFast.packedGroup 6 0xea429d91d30ba241341748bd7045a01ac0818ff70c46005c1f6841701b2019417b800f08b5005e1d4806b09aa112401b801708ad040e03581a70352048485440f58a12142c90340bf895612ec28f831280e701cc04cc0bf101e026405f8823101e009411240bf81ea0cd407a848d101e208c26a8143031e2f1c0b084b1081a189c29c8547020a02fc19b81d9111a1d2c13440f5901e208c26a840d01ea151c1ca40f5891a203c0b087e301ea1034313880f05d20cac397880d039903d628e84bb02f2408a05eca931516040c4aa806d14ce291a02fca8b00da07140e580bd11de255408882c701ea29b408a82e10c8a11944118a4714b2009409b805e822302f44778955038a046c08a872f0636044454940bd92aa071405e850b0fa902f605e9265152502f607081c500a202f40a381490296296453f812b02261e0412e864108e24b0c210864f06c612fc223412b817a067c0708a9107ee1d547ff9113148d02f607080bd15220fdc3ab824f0642291a08dca6d01ea06844aa4113858e0b9c07a8a6c82230c8c52340f5a59603d453f845f02072a4428589f281eb4b2c3ea80f503ae193415b83530f221be41f986970a020c7c2598a4700da1fac222811081eb4b2c05e87d481e739e48558f7e81af1064095811b06a9030e1de83e90a9a1f8a059c13501ae0a5c096405d80ba17ba058c9ef00da27c40e589f70c7e17c409f89ed018602c423f908f07f61d1c4f98753022614144fa40b180da27dc06189f101620fec19440b18756030c4f8863f039607141da87590cfe02c407a911d018a27ac8ab89e0816327c40e5863f076a1d4c3a386990eb21dc439083ab018604fc4f687f9038a02bc05980b10206102c20289f313d6489c2b183ad0a6203ca081c9f1039618fc1da87550ef60f6429792532221030e09f89ed13e2072c0e288d11266030c23089e5097a1d7c37d835113d21034081413f93e2072c09f88d1101e27cc4f881c508de10244f587970a7e301a09fc13f018a031c4f08c0913d504fe4f8813f202e0ca209fc18113e2072c3a9875f0e8e1a64209858713ca0c4449940c3829a16ac220833f0be227c40e5880f13e635cc17c84bd02e20bd44f587570a7a030c203873b057e0fba081c9f1101e27cc499813f13c20d042a0814113ea193c2f8818103b218fc171835f063605544f68d7302962b8c3c382f50b1602bc0618421074e040a0aac47102e905060e8846503ce05c43a985a70b521d1c4f689e506c21a62073c0e70a0e0502084c1390211017602e82d682a30174425410b8b6a05ea01fc03f0609007e00f810a8137136404d413f83b20b1209cc01b04a5018e0488062826700f426141218242115204ac09507c104b614082991b4d035e02d80d704fe04d2091c1c5081a001208cc823166903ce20a81da8097164c04a84b91c71003e0e2850b038a142400780f32586012c02181190412034c1164119801e071428480f3186e0424025804305da022c11681fd0f1e219a079c2730389032606992c2801f0714028804b0086011c079822d0a12003c10480c9024611741d1839f059e11340c6843b042a0b6440e84e10231048e0798051001e032409181c50086012c2849207045a082402390b3089a0bc41db8591025a16b2091c051001e03240e28043009603cc11682090a12011c155843902460e6c167812d889a10cc1db8fc105b2032c0c641238096010c023910901960a12064c64f0c5a334c108830b04d5003e0e2850b001e010c02581c501e608b42788219003607f42848047025a135417491d3207225fc20c81dd038a08b40fe85090192481c091412d808e010c02580f3001e071411684f10432006c0e2822d03fa142403680c9014a0b3414f84e082470b3409f40f3838a142406981c505c20b9c13682c70096010c0238101082203cc078880118ca33aa080c44d076e0404968804104b2250c0f08a28823702540954117838a348208ac80f228a2a42088c80f150d04065458a91022e291a045c08b11c1034e163801b038a088428591010832034c080818920ae30dc2c8839302134a3c4aa4101838a142c069801b0442440420c8051049a13f42818795058e04cc17080d10202255c54888f1149204240e7806c82131174065833b260208d4531869300d904062858101114625144a381d50606061c4a4845d019608d40ab410188ca38541c987570b221e0c2e540d380360714285822122021064028824d0f2a04cc5478a8b106620dc52288ed14ea219c546853f05c2295c20f8953067e08d409c851914fa11bc19d40c9928a28e4524878f1489029647888a311be23bc47682b111c1006e0e2913b003500a616685f6803702f40e2805103fe0bb441180bd014a01440e281ff0d1a2af41058133081a041491b80bf0052032421c801a8193082c05f8029005a032c21189f920a6140c0f1881d142e07cc522833708f9029641180a5017a255c2d4880f12aa256431e81c500a22af40fe81ff01a602bc0648ffb128a0fcc166806d065e0b944a940c9817a256406980af014a255c2d48051038a2af40fe81ff12d2252c4ac806d09ea072406486f50df21b6c34b82b3033e0652069c051038a07fc7f4810512d2252c03683f30376254a05ec50b0389029602881c503fe02942858a5a814b064402881c503fe251c8d58a4f101e))) (q (q (ReplayFast.packedGroup 6 0x19620680651046009403c406580ca028406b840d015a05bc0d6840d015a0264032800101c210dc1cf8f8f18ca429c02b8e6e80cb103426c80e501320284206800101ae038410e80ad02de019485386b51f1e10dc7c640a389b218c2050c40d000a035c411840d01c2071409c8105032e0d2c0ec927b13f602b403e87670142188c870866f00521b8428182a901460b0416e920b0aad035e2068823020a035c06c84c72049036606b81231046103469f80e1043a3a6c02a90a70001035e091840d1ca2035c26684d11eb603d47ae40d79046103469f8e5100623e643568707081a2c2400040ad881a000441180ad01ab103426c9025059d034e53c846512990336154813281973f941f284410c0502ee2848078814f0cbc1c540a3801e0bda033c6ef2591019602a8ad1073e3aaa012c00b004901766a18d3b00ca33ba020c075000e0952014c5471ff209a200dc01b20ad000600281c50a1202f4000802900820884968821d1cce029c7bf84cd1e9a088c6a9805d0d521d940518ec9012e1a94386806d039649143aa8fff00da4abc6a9806702ca087c5fd80c11b3100060208005038a087473380a71efe13341108f4d0446354c02e86a90eca028c76480970d5a19ec35287370e1a00c464780e1059e463403683cd1eee3a6436791c7205203340bf81b312a605ac00040a7805200140e28041043a399c1108f4d01ea3e0414b81c50a1202641db40a3800a07142848127005200143ef83d9014601040e2821d1cce3ddc1118d531efe07bc1108f4d014e02ec065816f08723df2065c0e10de502ee0708005038a010410e8e6704423d341118d5300ba1ab433885611c01029e0148005038a01041108f4d0a1202f41118abb00ce4b444a18fa3114501768ca83f1099a3e0407a8f7e8053010400281c5041208847a6850b0051010600281c500a2142405d8041049a09440d481b701b6029c0698241017e00547338ea3000a3d3411683a11ee60f9435b86b10da21a9408e8e01001e01743e18f33109a3dea020c005038a02ec05f850901aa08b406b84371efa142c1d080410fba032a06bc005038a142405d80bf01aa08b47a68f8101ae11742e382a50899035e1d38f7c81ab00140e28509017602fc96182e705c2040205fc82301fe002c11640bb8a1208a426c80bf21c202ec20e853b1efd02fe6a984d91d4600140288ec9049a090c81280051b320b3c2ac40bb8452354c26c821d21c2366405d90cb1c0102ee097800501da02bc037810501763d3403388a2817700140768ea300aa089c73384cd0f3d01de1468076816b0b9c17080d08153031412c80f6814b04ec14c82811b8d006e407801b0335017608f81e90152092a01bc1c505ce00da009c0a509b2026c8578fa521960d741ad872f0d0a004400986230c4206940d382c300ba2f74341823a80bb0c5c138805d04360852020c0bd25a2113402083fb04b2250c05d8a28814b0d8c17380b0809706743d8804a813f0e4455789c08017027c00585e500e610dc26b80a5101e02f430880cf155a02d40708507017e156c6ae8f851cfe3d047b68ead0506199205fc5e5101e10dc04f80a5155a02d420681ac816b034c01b92c2814b203c0d1409f8bca027c0528a170bca0bcc110800b0262135c28c857d0b0230441c140a58bca027c17982270a120bb40058073086e203403f805f02fa156c37b839b0fc9027e00585e5086e41cc50b857f0af6203c832822b044e027c7db845108ae0e6c0cb80b516fe029205acfb7073601cc0858827008e029601b80a4813f1794065400b8bca135c005838909fa074c2d18a17066e15ec1ab809f081a0354446409f89ae17942d1857d066e0d5c2bd815b00a2002c1c48437045642bc04f8005075210641c7845a813f135c2f285a30afa0cdc1ab857b02b6014421b90af0736027a056cc651a25002e2f284d72416142417782f3001a0d5c284843704ce002c2a583a9037e054a052c0e704362ab204fcfb708b501a600380b4807700ec6d640679aa60594700406586de347a021c27b0086350c08b8065005a027c10e8d1b1a42142402f855b1a7e142c1cd8d3b1a7a032c265906d08823a9a032c1170a12010c6a183a31a7e3484026c55b00bd010e07a8116806f0714069805f00da0b8496880a507f6040200bc07303f200dc00b401985b200b200bc09907a203d4285880f008a0c6c26a91d305d212341de84fd075214bc1eb801700320134032804307da019c51182fe80cb0dc44188851033a21842e38956803302641e880f50a16203c022831b09aa474c0a182e9091a0ef41d4852f043a1e8c021800506e20064763838f0362137c18c404380be0bc403692d1091e010c034900f12a1010e1fc83fb071e109425788ea806f003401b8ff70352010a01bc3d1006e026400a83d70c46194417480f50fc6135491883a1044602b420e80bf0f4606dc06f8459058609d406b8064815b194417483cb07a2188c0438099002a005c1eb80f50fc60e84022841d06b2149c092404387a20f2c01b83d706ba3fdc0d2880f0fc60e84174851d083a091c05688210efa125427640378a16003200bc073087a10cc1e883cb07ae026400a82a5002e010c01b83a1101e1f8c918841d05a201948f480d680cb106406587d6806f0e84094401783f20a9404c801508660f441e584d50a12) (ReplayFast.packedGroup 6 0x3fa049c80f0211022e40780ee810f203c0734085901e039203ec80f055501ee40784ea80ef203c06f406b901e0a8a033c80f01b1017640780ca80b7203c0574053901e2a9201bc80f12c900964078024805f00bc1df880f00da0cbc05e84f301322a3c1fd80b5055900be00f847d001e054200fc80f006e032200ad231005e098c857849f21c2019c00a885b003e14bc02d833d00a60a646e68cf91ac2015c6df40538072016476d8d751d5e014c083405b9fe60a646e68d610cae36fa02bc3790e061d94384867d0dfe1c3426487e717f6461404b80eb0e4500be00f90af0149007e3b085e7246234bc780805b044e08747748e9102ca015400b82870011005600b800980122cb400f4009801242bc71b800b1e363bfc94d8dd48013021400a8f171baa021c6968ee702ca00bc77f80770e1219cc8d0807b00fa3c1c00483df1e360e648c7818a802b021c6968dd51dce00bc00a8e8f094619cc384805c802b203c02b8f071baa3b9c77f83c11c6e026c2e08dd5010e34b40b2839b1dfe08cc76a806b08ba00bc07e8441072e137c15e84d70862005478a8265027a087471b4057810e015c69640879baa003411582291dce38dc1e08efe810b38dc77f8dd507823b9a03bceff1baa3f1c21b8f1a80bb1bf477f40579dfe00cc02e8f1b099e0df4384867300ae12dc0b384e31baa3b9c869801e80bb015c019800b086e3b9c78b816f09c612dc334867309321c2c384917f0dfa110c6ea84351e29013688d824880930cdc2798012808b00e41d280011db6071428480170099010e1508058807334ec01c80171a8500e601c8b2d04f100e6021827b00b234ec58c8049002601746778039045e01146988067860e098439c823d03ea43d4199404980b234ec0248cef00bb438413d40398072010e0218d448073019c68f8d3b19de024c28b81df0072132c29783790b3a195c02e8bab0dfe1c0c0e3817f0e1a1d9405c81932482025c3488259018a150431e87230d860c242ba80e309ce0282033ccef1a3e024c28b8d3b1f8e16745d586ff0e1a1574920406388de00b202fcbb51bbe185c2d0401d8c2e007200dca45003601e2021c00b008501162648076806b112c0594021806a018a00dc3fb0179005e04e801b0a72203c04e808b002e008420280c280430274297880f01b2021c02280f70042017c080860900d90116407809d01b2021c90385390116005c022831b08ba017c028808500e614bc879824d059a000c06881fd017616440338a8c817701cc2d684dd156e473453b408b810e021440780730196035c07f90f32072022c06c81e10211006e043880f0036109c2378016813b203c1eb8127013a02ec066c3a3000902ee043880f240e02741f980bb0206030e1cf80c2817701cc7748f011d6e360c5b787090ce61abc0f88e3909ba2f5c8e6805b1a5e0db42b0409d802e021c4079207066e0112043c50b010b01cc0fc880f08ea2f1a033c49703aa1d5c1278085010e019c52a84af14b9021e54484af152902164ac84af12a1020600281c5010203d41118229010a001400584370176000428580870ace42ac3eb80f31b62132c3608051021604343e44085810248c4006850b0016122c26b920a810302141d392950742020404e8a1c8103000404280731f1e4a5449f837d0dfe1c2c8558e7b1b6239bc04080cd08823f9470d4081800202141d380731f1e4a5449f837d0e0a1db437f870b1cf636c473b8e6f019a386c7f284df1cf6020472182450b31033694a8001109219840668e42810b0e9c0008111215600040899231127e044473d8db11cee05a48a985c7021a3f0c07e85710109044e918843e822348c4414410b81ee02f40808465255a018201fc341018a0bf201dc29b007e00ea082ca451f46289a00fc15d1dfd000e00f8002806f007c01b40c9803e0322081c01f1079040600f92d081ff007c43340f7803e1132045c01f011503be00f818881cf007c0c640e5803e21a2070c01f0bb1030600f80c081bf007c1db4045803e0112010c01f05e1005600a802081b7007c2e140d9803e106206bc01f2585035600a87c28197007c61b40bf802a13da057c01f1165028e00f88d08133007c4794079803e237a032c01f11d9018600f88a28097007c4784029803e2372012c01f1249005600a801f803e208c01289f70052076440780bd00ca27c41fa8823081a065c2a3823913d500a640780bd0c7a11cc0578029141e24f44d28199140500a60e2801f00f20b1c8ef401f813203540258823081a028c0ec927b020a05dc05f802900c2188c272801f0669028e19b809980961cbc04c850b0309026604c80d5101e02f403280a318ca395c2ad802681470194407804c8097028c411808d086e0714065847300961eaa065c3e713f6144a009cd4700263194687401380260e8c5968d4d0592179c1138d390046032c6a885c710bd032e2f385090592004c1cd8d4901ea353c6a68d23043a34742068d470bbe132c1be86ff0e161ac406540138026348c056c1c50a12017a009c0ad1a96035c691855b1a9e03d400940d7838a348a056cd4b015a353c2ad8d22815b02b45eb8d0e802701cc69c80231aa20a640568d0f1a4602644078013101e415a056cc651a8d02861b3869e80d300c40778069098901e622e880f00ca10343cb81191ae501367a8804d1db5)) (q (ReplayFast.packedGroup 6 0x2604c802d007a009400a83fb03aa005c0048005004e14c476d84050ee6034c38480c70ce62cb404c853f006618f41b891a10e49006604c80110a1600541fd8542802b006c4a98a8d0b220b64012803d001e030400a80ed14ee07ec29240159dd207ec0134011802242bc04c801b0022007c21c8ce7002a0fec066401592a604dc03640118002006c0089231002a007423a82cd21c20e8c27040118002026400d8015003a00641fd8011059a0112008c00108720d8c89f83350352008c0288011006a0c3c12f4023887210dc0ce40198132005c4a98a570596009c010855b0089005604c801b04b20052009c4650031000605880010136004c00b80010126142c0c2800f004a2cb4060807c8027000401780930036142c1cf83a3030a0174015808b012e164403383928003006c01c90af0016088411580230ec2363400987db00aa00dc7d990a70dfe00c435880c10002001428582ed05520e6c10387b8806f42bc0058073087217ac1cf80368073006c00a80170a16061401e8027043a2cb40078038802b10e421b80148073002476d8e85099614da01bc03b0ae6008c009826f06fa13a437f86b105da0aa402640318076339c3ed8053002620c4384805502ce46ba000c0010d0d00be12080da803b43d400e402ba24e0072011c0011c5900860008e568027000470940119f520072007c03700b1001e00080391c9a080c725400180020714003801b18ca008a000c0070036004c07a801100560384632801b0056003c02f80210002015c01c4021801e3d4413e8f368003006c0118437004200bc13e8ec10a2e03a41e98000805f00c42668f990d5a19c40078f1f02de138c12b8f3107360002015c437005e09f4632805f0d92003c01080231a663cdc6c38d1900561ab2017c05f03d6003403e402b8cf619c478f8d8702de03b40204023801e3b4413e8eda8043003c1b24011800e006c6328011001e06f478f40138036003c0f58c65007d001e00d800f03d6001c0058662800f01cc00d800b0026001c01040138036003c02f85bc800f01cc0f5800b0ae600c47cc86ad0e0e1dcc003801301c2002c00d800f03d6183c1e983cd0b660002003c0730016006c003802198ca003c07c40078036002c007805f0b7a006c03980130872002c01081eb0ae6006c632805f0d923e64356867b0ce20c6c00781eb029e008c07681ef04aa01a405b80070122023c000807522260f140af816d1ffe32241804023801e03ea010c00f03d61eea009c01b001e07ac0058c650d65004613e828900b1003e008800b0162003c0f5801100e6006c1108013005e047c010401383d615cc00d805f0076043c0278f990026008c35687071fc10046007805f03d6004402d808c8043319403981eb001615cc02f801300fe3a7c8f68a530bd9004622e84370041003e024804300c6442c183897f1f3e047c0a280110056011c0078017001240e412081eb0ae63e64352870d097631941e18eb30da608c2024c0b100d6010c031910b060e25fc25684bb087207ac024835705ce155403d8051017e116a035c04300c625fc02d800d00d5018e058805b05c20cda02dc50b008607ac00d91e9001e009c14b850324161d82021c0430016016c021c1eb0086006c00f86a28087319400d81eb036a010c659405f819e319402f801b00de00f413e8063002e3cdc1d280010ab60262031cc651da1017e42380cf003601bc01e81b500b71604006907280a70bec1be882c809f07ac1064037805a059c01e401d806e007451840378a162782014c13705b2013a00eca37005228d402d8063003a00dc02982db08ca477200ec06300b607541fd801d12be119416a805e803b018c02d801b05aa16441fd81d50039018e4f0809907f6006c2c8894308ca0b6437681e1145e28a4170806280b702b403887570f06016a038c3fb1c2a250a02dc7ff003616442e682d9010d008600d842908720082027c02d08720162006c50b001a142c0274015802a067202bc27d1a65007600e809e807f153c04a855080430a3c00dc0990036291403c90170ea61c844a280571492022402d8a39259207f401082410e2644049138a3e8043026400d8945148a015c524805b14720b4c10d92e9029201e40408071202e1d7c0ea88171036289c0828021007d016e04c8a4500f2015c4f18427202e1d4c361805b147a43d41708c97144e01dc3c640818132291403c805713c6016c51e801b01520a9c87a8a2680b70d2c04c807904b6006c2e980578a16278a022c3a3103900f601c802580de01146329231004a35ac714808500de01140418059007a0e9c00b8e5709960df438187650dfe1c2c01683a50742088c040850b1c9a385c02b855b0f4247142998e4f07b64802012d2311c52021403780450106016401e80171cae132c1be87010e561bfc35883a50742088c040850b1c9a385c2ad80f1040e009402d83af08050216918823681070034037804518ca0e949188e5100de011404284cb06ea1c0c3b286ff0e16020c1d3802d246238a42ad85151fa2393c71080ab0742088c06a8522810b01bc0229231002e319472b4057923a0272024c049038a08840424049965a01cc06080cf001604bc024833709e63ac477a8e2b02e635dc0048eeb10060a2c02b409d901e042a00dc80f0035026e40780c88133203c05e4097901e) (ReplayFast.packedGroup 3 0xa028c000800500c20194003804b08ca000c170801b005201b2003c00b01610016058800512b20264000800707f6001405a800700220024002801b00262a52005c00105ce0032004c00100220b9c1524007951e001600080990036004400382e705c2003c1fd90af003e00144ab85910011001604c8aad000a18f4232800b025e2a24053806c80172ab4673816700161832007c0010036001c17390af151a164400f800980161d82003c0010132004400d80170a1600541fd8019003a0b3401e800901da001c59682cd001e255c2c8806d220a2542003c099004a0084292881d0a620e6c06080dd000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26118 : (runProg 6 (evenMask 217) (s26118,get4 s26118 0) p26118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h76 h86 h88 h90 h100 h102 h106 h110 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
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
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26118 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4194 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z937,(R (R Z5227 u20 20) u90 90),Z937,Z937⟩,⟨(R (R Z2053 u36 36) u38 38),Z6272,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3195,(R Z7130 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u100 Z174 100),Z4638,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1292,(R (R Z5406 u22 22) u86 86),Z1292,Z1292⟩,⟨Z2401,Z6516,Z2401,Z2401⟩,⟨Z3412,Z7286,Z3412,Z3412⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4825 u90 90) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1467,Z5956,Z1467,Z1467⟩,⟨(R u116 (R u100 Z2687 100) 116),(R Z6738 u98 98),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3633,(R (R Z7530 u88 88) u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z622 15),(R Z4991 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1782,(R Z6116 u88 88),Z1782,Z1782⟩,⟨(R u113 Z2947 113),(R Z6957 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3858,(R Z7753 u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4264 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1005 116),(R (R Z5307 u20 20) u112 112),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u106 Z2112 106),(R Z6350 u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3248 127),Z7190,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4733 u76 76) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1308,Z5432,Z1308,Z1308⟩,⟨(R u49 Z2514 49),(R Z6563 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,Z7352,Z3465,Z3465⟩⟩,⟨⟨(R u65 Z441 65),(R Z4899 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1504,(R Z5991 u98 98),Z1504,Z1504⟩,⟨(R u113 Z2733 113),(R Z6794 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3680,Z7571,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z5057 u20 20) u22 22) u78 78) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6163,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u106 Z3005 106),Z7020,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4308 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1129,Z1129⟩,⟨Z2189,(R Z6399 u88 88),Z2189,Z2189⟩,⟨(R u63 Z3268 63),Z7218,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4756 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1390,(R (R Z5562 u90 90) u112 112),Z1390,Z1390⟩,⟨(R u113 Z2537 113),Z6610,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,(R Z7424 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4936 u20 20) u76 76) u126 126),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6034,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2815 63),Z6824,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3726,Z7625,Z3726,Z3726⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5102 u78 78) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1913,Z6190,Z1913,Z1913⟩,⟨Z3071,Z7070,Z3071,Z3071⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4438,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R (R Z5359 u22 22) u86 86) u112 112),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2249,(R Z6456 u98 98),Z2249,Z2249⟩,⟨Z3325,Z7243,Z3325,Z3325⟩⟩,⟨⟨Z353,(R (R Z4786 u22 22) u86 86),Z353,Z353⟩,⟨Z1425,(R Z5836 u126 126),Z1425,Z1425⟩,⟨(R u49 Z2606 49),Z6687,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3585,(R Z7505 u88 88),Z3585,Z3585⟩⟩,⟨⟨Z576,(R Z4960 u76 76),Z576,Z576⟩,⟨(R Z1656 u88 88),Z6075,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2882 u52 52),(R Z6887 u88 88),(R Z2882 u52 52),(R Z2882 u52 52)⟩,⟨Z3765,Z7681,Z3765,Z3765⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5193 u20 20) u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z6226,Z1989,Z1989⟩,⟨Z3110,Z7100,Z3110,Z3110⟩,(R (R Z4106 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4210 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z948,(R Z5245 u20 20),Z948,Z948⟩,⟨(R u100 Z2063 100),Z6291,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z3203 u46 46),Z7151,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4678 u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1296,(R (R (R Z5410 u22 22) u86 86) u109 109),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6537 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R (R Z7310 u88 88) u98 98),Z3420,Z3420⟩⟩,⟨⟨(R Z404 u88 88),(R Z4845 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1479,Z5962,Z1479,Z1479⟩,⟨(R u116 (R u100 Z2692 100) 116),(R Z6750 u88 88),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3641,(R Z7538 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z656 79),(R Z5010 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1788 u36 36),Z6124,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2961,Z6970,Z2961,Z2961⟩,⟨Z3863,(R Z7768 u98 98),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4282 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1012 116),(R (R Z5314 u22 22) u86 86),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z2135 u109 109),(R Z6358 u88 88),(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨(R u127 Z3252 127),(R Z7203 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4740 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R Z5495 u112 112),Z1341,Z1341⟩,⟨(R u113 Z2525 113),(R Z6568 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3491,Z7368,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z450 65),(R Z4903 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1512,Z6003,Z1512,Z1512⟩,⟨(R u113 Z2744 113),(R Z6799 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3689,(R Z7578 u98 98),Z3689,Z3689⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z5074 u22 22) u78 78) u86 86) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 (R Z1866 u98 98) 100),Z6168,(R u100 (R Z1866 u98 98) 100),(R u100 (R Z1866 u98 98) 100)⟩,⟨(R u63 Z3025 63),Z7041,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z3911 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4356 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1171,(R (R (R Z5338 u22 22) u86 86) u90 90),Z1171,Z1171⟩,⟨Z2204,(R Z6410 u98 98),Z2204,Z2204⟩,⟨(R u63 Z3272 63),Z7227,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4764 u78 78) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1395,Z5587,Z1395,Z1395⟩,⟨(R u49 Z2546 49),Z6632,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3547,(R Z7446 u98 98),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6046 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2840 127),Z6830,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3735,Z7642,Z3735,Z3735⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5114 u78 78) u90 90) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1954 102),(R Z6196 u98 98),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z3093 u52 52),(R Z7083 u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4458,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1260,(R (R Z5367 u22 22) u86 86),Z1260,Z1260⟩,⟨(R (R Z2264 u36 36) u42 42),Z6468,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3351,(R Z7252 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z360,(R (R Z4793 u22 22) u86 86),Z360,Z360⟩,⟨(R (R Z1441 u76 76) u90 90),Z5860,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2610 49),Z6712,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3593,(R Z7511 u88 88),Z3593,Z3593⟩⟩,⟨⟨Z581,(R (R Z4966 u76 76) u90 90),Z581,Z581⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6083,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2886 116),(R Z6903 u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3816,(R Z7696 u98 98),Z3816,Z3816⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5197 u20 20) u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2024,Z6231,Z2024,Z2024⟩,⟨(R u116 Z3115 116),Z7109,(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4242 u20 20),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z964,(R Z5265 u20 20),Z964,Z964⟩,⟨(R u100 Z2075 100),(R Z6310 u98 98),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u63 Z3235 63),Z7172,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4704 u109 109),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1300,(R (R Z5415 u22 22) u86 86),Z1300,Z1300⟩,⟨(R Z2476 u46 46),(R Z6542 u98 98),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3451,(R Z7319 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z411 1),(R Z4858 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1494,Z5968,Z1494,Z1494⟩,⟨(R u49 Z2701 49),(R Z6754 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3647,(R Z7550 u88 88),Z3647,Z3647⟩⟩,⟨⟨Z692,(R Z5033 u76 76),Z692,Z692⟩,⟨(R u100 Z1797 100),(R Z6132 u98 98),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2978,Z6981,Z2978,Z2978⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4296 u22 22) u86 86) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5323 u22 22) u86 86) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u110 (R u106 Z2168 106) 110),(R (R Z6364 u88 88) u98 98),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u127 Z3258 127),(R Z7207 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z249,(R (R Z4747 u76 76) u112 112),Z249,Z249⟩,⟨Z1364,(R Z5510 u90 90),Z1364,Z1364⟩,⟨(R u113 Z2529 113),Z6580,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,(R Z7400 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z460,(R (R Z4918 u76 76) u78 78),Z460,Z460⟩,⟨(R (R (R Z1547 u78 78) u86 86) u90 90),Z6010,(R (R (R Z1547 u78 78) u86 86) u90 90),(R (R (R Z1547 u78 78) u86 86) u90 90)⟩,⟨Z2764,Z6806,Z2764,Z2764⟩,⟨Z3696,(R Z7588 u98 98),Z3696,Z3696⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5082 u22 22) u78 78) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1892 u38 38),Z6176,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3050 127),Z7046,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z3986 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4390 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1180 u88 88),(R (R Z5344 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2214,Z6424,Z2214,Z2214⟩,⟨(R u127 Z3299 127),Z7231,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4768 u20 20) u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1401,Z5741,Z1401,Z1401⟩,⟨(R u49 Z2550 49),Z6652,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3555,(R (R Z7491 u88 88) u98 98),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z4947 u22 22) u76 76) u86 86) u109 109),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1630,Z6054,Z1630,Z1630⟩,⟨(R u127 Z2849 127),Z6838,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3756,(R Z7650 u98 98),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5168 u78 78) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6204,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R Z3097 u52 52),(R Z7088 u88 88),(R Z3097 u52 52),(R Z3097 u52 52)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨Z146,Z4502,Z146,Z146⟩,⟨(R Z1282 u90 90),(R (R (R Z5372 u22 22) u86 86) u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2271 106),Z6488,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3357,Z7260,Z3357,Z3357⟩⟩,⟨⟨Z369,(R (R Z4797 u22 22) u86 86),Z369,Z369⟩,⟨(R Z1445 u76 76),Z5886,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6720,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3614,(R Z7515 u88 88),Z3614,Z3614⟩⟩,⟨⟨Z586,(R (R Z4973 u76 76) u90 90),Z586,Z586⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6100,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2912,Z6912,Z2912,Z2912⟩,⟨Z3829,Z7732,Z3829,Z3829⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R (R (R Z5204 u20 20) u22 22) u86 86) u112 112),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2029,Z6242,Z2029,Z2029⟩,⟨(R u63 Z3127 63),Z7117,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4136 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4258 u22 22) u86 86) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R (R Z5298 u20 20) u109 109),Z969,Z969⟩,⟨(R Z2104 u42 42),Z6323,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3242 63),Z7177,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4716 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1304,(R Z5419 u90 90),Z1304,Z1304⟩,⟨(R u49 Z2509 49),(R Z6548 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,Z7332,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z426 1),(R Z4882 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1499,Z5981,Z1499,Z1499⟩,⟨(R u49 Z2719 49),Z6763,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3663,(R Z7560 u88 88),Z3663,Z3663⟩⟩,⟨⟨(R Z697 u46 46),(R Z5045 u76 76),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u100 Z1849 100),Z6144,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2989 u42 42),(R Z6994 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4300 u22 22) u86 86) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z5327 u22 22) u86 86) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z6384 u88 88),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u127 Z3263 127),(R Z7214 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4752 u22 22) u78 78) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1375,(R Z5539 u90 90),Z1375,Z1375⟩,⟨(R u113 Z2533 113),Z6595,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3505,Z7412,Z3505,Z3505⟩⟩,⟨⟨Z473,(R (R Z4926 u20 20) u76 76),Z473,Z473⟩,⟨Z1553,Z6028,Z1553,Z1553⟩,⟨(R (R Z2779 u22 22) u38 38),Z6818,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3716,(R Z7596 u98 98),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5086 u22 22) u78 78) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,Z6182,Z1897,Z1897⟩,⟨(R u127 Z3061 127),Z7056,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4017⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4408 u90 90) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1192,(R (R Z5349 u22 22) u86 86),Z1192,Z1192⟩,⟨Z2240,Z6448,Z2240,Z2240⟩,⟨Z3319,Z7237,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4780 u20 20) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1410,(R (R Z5828 u109 109) u112 112),Z1410,Z1410⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6672,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3572,(R Z7501 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z4951 u22 22) u76 76) u86 86) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1648,(R Z6063 u98 98),Z1648,Z1648⟩,⟨Z2859,Z6864,Z2859,Z2859⟩,⟨Z3761,Z7668,Z3761,Z3761⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5187 u78 78) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 (R Z1973 u98 98) 102),Z6212,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨(R u116 Z3105 116),Z7095,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4546,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1287,(R (R Z5395 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2313,(R Z6495 u98 98),Z2313,Z2313⟩,⟨Z3375,Z7276,Z3375,Z3375⟩⟩,⟨⟨Z380,(R Z4814 u90 90),Z380,Z380⟩,⟨Z1454,(R Z5915 u98 98),Z1454,Z1454⟩,⟨(R u113 Z2636 113),(R Z6734 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,(R (R Z7523 u88 88) u98 98),Z3618,Z3618⟩⟩,⟨⟨Z590,(R (R (R Z4978 u76 76) u90 90) u126 126),Z590,Z590⟩,⟨(R (R Z1735 u36 36) u38 38),Z6106,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2932 49),(R (R Z6949 u88 88) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3842,(R Z7743 u98 98),Z3842,Z3842⟩⟩,⟨⟨(R Z914 u90 90),(R Z5211 u20 20),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2040,Z6250,Z2040,Z2040⟩,⟨(R u127 Z3165 127),Z7121,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R (R Z4189 u20 20) u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4198 u20 20) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z939 u20 20),(R (R (R Z5231 u20 20) u90 90) u112 112),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6276,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3199,(R Z7132 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u100 Z177 100),Z4642,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1293,(R (R (R Z5407 u22 22) u86 86) u126 126),Z1293,Z1293⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6526,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3413,Z7292,Z3413,Z3413⟩⟩,⟨⟨Z401,(R Z4834 u112 112),Z401,Z401⟩,⟨Z1470,Z5958,Z1470,Z1470⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6741,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3635,(R Z7532 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z5001 u76 76) u126 126),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1783,Z6118,Z1783,Z1783⟩,⟨(R u113 Z2953 113),(R Z6958 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3860,(R Z7754 u98 98),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4266 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1006 116),(R (R Z5308 u20 20) u112 112),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u106 Z2113 106),(R Z6352 u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3249 127),Z7191,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1310,Z5441,Z1310,Z1310⟩,⟨(R u49 Z2515 49),(R Z6564 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3467,(R Z7355 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4900 u112 112) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1506,(R Z5992 u98 98),Z1506,Z1506⟩,⟨(R u113 Z2738 113),(R Z6795 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3683,Z7573,Z3683,Z3683⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5067 u20 20) u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6164,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R (R Z3013 u90 90) u126 126),Z7021,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4310 u22 22) u86 86) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1130,(R (R (R (R Z5335 u22 22) u86 86) u90 90) u109 109),Z1130,Z1130⟩,⟨Z2191,Z6402,Z2191,Z2191⟩,⟨(R u63 Z3269 63),Z7220,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z300,(R Z4757 u78 78),Z300,Z300⟩,⟨Z1392,(R Z5563 u90 90),Z1392,Z1392⟩,⟨(R u113 Z2538 113),Z6612,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3536,Z7429,Z3536,Z3536⟩⟩,⟨⟨(R Z485 u42 42),(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6035,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2826 63),Z6827,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3729,Z7626,Z3729,Z3729⟩⟩,⟨⟨Z758,(R (R Z5103 u78 78) u90 90),Z758,Z758⟩,⟨(R Z1923 u109 109),Z6192,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z3083,Z7071,Z3083,Z3083⟩,(R (R Z4052 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4446,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,(R (R Z5361 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2252,Z6460,Z2252,Z2252⟩,⟨Z3326,Z7246,Z3326,Z3326⟩⟩,⟨⟨Z354,(R (R Z4787 u22 22) u86 86),Z354,Z354⟩,⟨Z1427,(R (R Z5853 u109 109) u112 112),Z1427,Z1427⟩,⟨(R u49 Z2607 49),Z6688,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3587,(R Z7506 u88 88),Z3587,Z3587⟩⟩,⟨⟨Z577,(R (R Z4962 u76 76) u112 112),Z577,Z577⟩,⟨(R Z1657 u88 88),Z6079,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2883,Z6889,Z2883,Z2883⟩,⟨Z3773,(R Z7690 u98 98),Z3773,Z3773⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R (R Z5194 u20 20) u22 22) u86 86) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1990,Z6227,Z1990,Z1990⟩,⟨(R u116 Z3111 116),Z7106,(R u116 Z3111 116),(R u116 Z3111 116)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4222 u20 20),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z949,(R Z5260 u20 20),Z949,Z949⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6292,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u63 Z3232 63),Z7153,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z188 u76 76),Z4686,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1297,(R (R (R Z5412 u22 22) u86 86) u112 112),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6539 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3434,(R Z7313 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z405 u88 88),Z4853,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1480,Z5963,Z1480,Z1480⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6751,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3642,(R Z7541 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z676,(R (R Z5011 u76 76) u126 126),Z676,Z676⟩,⟨(R Z1789 u36 36),Z6126,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2965,(R Z6972 u98 98),Z2965,Z2965⟩,⟨Z3864,Z7777,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4284 u22 22) u86 86),Z35,Z35⟩,⟨(R u116 Z1016 116),(R (R Z5315 u22 22) u86 86),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z6360 u88 88),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u127 Z3253 127),(R Z7204 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4743 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,Z5497,Z1343,Z1343⟩,⟨(R u113 Z2526 113),Z6571,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3493,Z7378,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z4905 u22 22) u76 76) u78 78) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1513,Z6004,Z1513,Z1513⟩,⟨(R u113 Z2745 113),(R Z6801 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3690,Z7581,Z3690,Z3690⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5075 u22 22) u78 78) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,Z6170,Z1871,Z1871⟩,⟨(R u63 Z3037 63),Z7042,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4364,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1176 u88 88),(R (R (R (R Z5339 u22 22) u86 86) u90 90) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2210,(R Z6411 u98 98),Z2210,Z2210⟩,⟨(R u63 Z3273 63),(R Z7228 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4765 u78 78),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1397,Z5606,Z1397,Z1397⟩,⟨(R u49 Z2547 49),Z6635,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3550,Z7469,Z3550,Z3550⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1606,(R Z6048 u88 88),Z1606,Z1606⟩,⟨(R u127 Z2841 127),Z6832,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3737,(R Z7643 u98 98),Z3737,Z3737⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5123 u78 78) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6199,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z3094,(R Z7084 u88 88),Z3094,Z3094⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4462,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1273,(R (R (R Z5369 u22 22) u86 86) u112 112),Z1273,Z1273⟩,⟨(R (R Z2266 u36 36) u42 42),Z6472,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3352,(R Z7255 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z364,(R (R (R Z4794 u22 22) u86 86) u109 109),Z364,Z364⟩,⟨(R Z1442 u90 90),(R Z5861 u126 126),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6714,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3595,(R (R Z7512 u88 88) u98 98),Z3595,Z3595⟩⟩,⟨⟨Z582,(R (R Z4967 u76 76) u90 90),Z582,Z582⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6095,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 Z2891 116),Z6905,(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3817,Z7717,Z3817,Z3817⟩⟩,⟨⟨Z864,(R (R (R Z5200 u20 20) u22 22) u86 86),Z864,Z864⟩,⟨Z2025,Z6232,Z2025,Z2025⟩,⟨(R u116 Z3117 116),Z7110,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R Z4120 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4254 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z965,(R Z5266 u20 20),Z965,Z965⟩,⟨Z2083,(R Z6311 u98 98),Z2083,Z2083⟩,⟨(R u63 Z3237 63),(R Z7174 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4710 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1301,(R (R (R Z5416 u22 22) u86 86) u126 126),Z1301,Z1301⟩,⟨(R Z2477 u46 46),(R Z6543 u98 98),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3452,Z7321,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z414 1),Z4877,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,(R Z5974 u88 88),Z1495,Z1495⟩,⟨(R u49 Z2705 49),Z6757,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3649,(R Z7551 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R Z694 u46 46),(R Z5034 u76 76),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u100 Z1799 100),Z6135,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2983,(R Z6982 u98 98),Z2983,Z2983⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4297 u22 22) u86 86) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),(R (R Z5324 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z6370 u88 88),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u127 Z3259 127),(R Z7208 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z258,(R Z4748 u76 76),Z258,Z258⟩,⟨Z1366,(R Z5518 u90 90),Z1366,Z1366⟩,⟨(R u113 Z2530 113),Z6582,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,(R (R Z7401 u88 88) u98 98),Z3500,Z3500⟩⟩,⟨⟨Z462,(R (R (R (R Z4921 u20 20) u22 22) u76 76) u86 86),Z462,Z462⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),Z6012,(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6808 u98 98),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3697,(R Z7590 u98 98),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5083 u22 22) u78 78) u86 86) u109 109),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1893 u38 38),(R Z6178 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3051 127),Z7048,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z3988 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4402 u90 90) u109 109),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1181,(R (R Z5346 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2236,Z6428,Z2236,Z2236⟩,⟨(R (R Z3316 u112 112) u126 126),Z7232,(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4769 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1404,(R Z5747 u112 112),Z1404,Z1404⟩,⟨(R u49 Z2551 49),Z6654,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3559,(R Z7494 u88 88),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1631,Z6056,Z1631,Z1631⟩,⟨(R u127 Z2850 127),(R Z6841 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3758,(R Z7651 u98 98),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z766 15),(R Z5169 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6207,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u116 Z3099 116),(R Z7090 u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨Z152,Z4506,Z152,Z152⟩,⟨(R Z1283 u90 90),(R (R (R Z5392 u22 22) u86 86) u109 109),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u100 Z2276 100),Z6491,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3359,Z7264,Z3359,Z3359⟩⟩,⟨⟨Z372,(R (R (R Z4798 u22 22) u86 86) u126 126),Z372,Z372⟩,⟨(R (R Z1446 u76 76) u90 90),Z5890,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2632 113),(R Z6721 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3615,(R Z7520 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z587,(R (R (R Z4975 u76 76) u90 90) u112 112),Z587,Z587⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6102,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2920 49),Z6916,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3830,(R Z7734 u98 98),Z3830,Z3830⟩⟩,⟨⟨(R Z889 u22 22),(R (R (R Z5205 u20 20) u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2030,Z6244,Z2030,Z2030⟩,⟨(R u63 Z3128 63),(R Z7118 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4160 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4259 u22 22) u86 86) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R (R Z5299 u20 20) u112 112),Z998,Z998⟩,⟨(R Z2105 u42 42),Z6328,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3244 63),Z7181,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4720 u112 112) u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1305,(R Z5420 u90 90),Z1305,Z1305⟩,⟨(R u49 Z2510 49),(R Z6550 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3460,Z7336,Z3460,Z3460⟩⟩,⟨⟨(R u65 Z434 65),(R Z4890 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,Z5982,Z1500,Z1500⟩,⟨(R u113 Z2727 113),Z6767,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3665,(R Z7566 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5051 u76 76) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6148,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2990 u42 42),(R Z6996 u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4302 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5328 u22 22) u86 86) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2178 106),(R Z6394 u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3265 63),Z7215,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4753 u78 78),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1381,(R Z5540 u90 90),Z1381,Z1381⟩,⟨(R u113 Z2534 113),Z6599,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,Z7416,Z3517,Z3517⟩⟩,⟨⟨Z476,(R (R Z4931 u20 20) u76 76),Z476,Z476⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6030,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6819 u98 98),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3719,Z7604,Z3719,Z3719⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R (R Z5087 u22 22) u78 78) u86 86) u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1900 102),Z6184,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3062 127),Z7057,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4410 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1202,(R (R Z5350 u22 22) u86 86),Z1202,Z1202⟩,⟨Z2241,Z6450,Z2241,Z2241⟩,⟨Z3320,(R Z7238 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z343 79),(R Z4781 u20 20),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1413,(R Z5833 u112 112),Z1413,Z1413⟩,⟨(R u113 Z2572 113),Z6682,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3575,(R (R Z7502 u88 88) u98 98),Z3575,Z3575⟩⟩,⟨⟨Z567,(R (R Z4952 u76 76) u90 90),Z567,Z567⟩,⟨(R Z1653 u88 88),(R Z6064 u98 98),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2875,Z6868,Z2875,Z2875⟩,⟨Z3762,Z7671,Z3762,Z3762⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5188 u78 78) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,Z6213,Z1977,Z1977⟩,⟨(R u116 Z3106 116),Z7096,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4632 u109 109),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1289,(R (R (R Z5396 u22 22) u86 86) u126 126),Z1289,Z1289⟩,⟨Z2315,(R Z6496 u98 98),Z2315,Z2315⟩,⟨Z3378,Z7277,Z3378,Z3378⟩⟩,⟨⟨Z390,(R Z4815 u90 90),Z390,Z390⟩,⟨Z1464,Z5918,Z1464,Z1464⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6735,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3619,(R (R Z7524 u88 88) u98 98),Z3619,Z3619⟩⟩,⟨⟨Z591,(R Z4980 u76 76),Z591,Z591⟩,⟨(R (R Z1736 u36 36) u42 42),Z6108,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2940 113),(R Z6951 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3847,(R Z7748 u98 98),Z3847,Z3847⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5219 u20 20),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2050,(R Z6254 u98 98),Z2050,Z2050⟩,⟨Z3182,Z7123,Z3182,Z3182⟩,(R (R (R Z4190 u20 20) u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4202 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R Z5236 u20 20),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6286,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R Z3200 u46 46),(R Z7136 u98 98),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u100 Z180 100),Z4644,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1294,(R (R (R (R Z5408 u22 22) u86 86) u109 109) u112 112),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6535 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,(R Z7308 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R Z402 u88 88),Z4836,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1471,Z5959,Z1471,Z1471⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6746,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3637,(R Z7534 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z634 15),(R Z5006 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1786 u36 36),Z6120,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2956 113),Z6959,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3861,(R Z7761 u98 98),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4270 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1010,(R (R (R Z5309 u20 20) u112 112) u126 126),Z1010,Z1010⟩,⟨(R u106 Z2119 106),(R Z6354 u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3250 127),Z7197,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4737 u76 76) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1311,Z5461,Z1311,Z1311⟩,⟨(R u49 Z2518 49),(R Z6566 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3488,(R Z7357 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z447 65),Z4901,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1507,Z5995,Z1507,Z1507⟩,⟨(R u113 Z2739 113),(R (R Z6796 u88 88) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3684,Z7576,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5069 u20 20) u78 78) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6166,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z3018,(R Z7039 u88 88),Z3018,Z3018⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4312 u22 22) u86 86) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),Z1154,Z1154⟩,⟨Z2193,Z6404,Z2193,Z2193⟩,⟨(R u63 Z3270 63),Z7222,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4760 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R (R Z5573 u90 90) u112 112),Z1393,Z1393⟩,⟨(R u113 Z2540 113),Z6623,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3545,Z7443,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6036,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2834 127),Z6828,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3730,Z7636,Z3730,Z3730⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5111 u78 78) u90 90) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z6194 u98 98),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z3084,Z7081,Z3084,Z3084⟩,(R (R Z4054 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4454 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R (R (R Z5362 u22 22) u86 86) u126 126),Z1236,Z1236⟩,⟨Z2261,Z6466,Z2261,Z2261⟩,⟨Z3327,Z7247,Z3327,Z3327⟩⟩,⟨⟨Z356,(R (R Z4788 u22 22) u86 86),Z356,Z356⟩,⟨Z1429,(R Z5857 u112 112),Z1429,Z1429⟩,⟨(R u49 Z2608 49),Z6710,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3589,(R Z7507 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z579,(R Z4963 u76 76),Z579,Z579⟩,⟨Z1659,Z6080,Z1659,Z1659⟩,⟨(R Z2884 u52 52),Z6890,(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3813,(R Z7692 u98 98),Z3813,Z3813⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5195 u20 20) u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,Z6228,Z2001,Z2001⟩,⟨(R u116 Z3112 116),Z7107,(R u116 Z3112 116),(R u116 Z3112 116)⟩,(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4230 u20 20),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z951,(R Z5262 u20 20),Z951,Z951⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z6294 u88 88),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u63 Z3233 63),Z7157,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z194,(R (R Z4694 u109 109) u112 112),Z194,Z194⟩,⟨Z1298,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6540 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3437,(R Z7315 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z406,(R Z4855 u112 112),Z406,Z406⟩,⟨Z1481,Z5964,Z1481,Z1481⟩,⟨(R u116 Z2695 116),Z6752,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3644,(R Z7546 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z682,(R Z5030 u76 76),Z682,Z682⟩,⟨Z1791,(R Z6130 u98 98),Z1791,Z1791⟩,⟨Z2969,Z6975,Z2969,Z2969⟩,⟨Z3866,Z7825,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4292 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1017 u88 88),(R (R Z5316 u22 22) u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u106 Z2165 106),(R (R Z6362 u88 88) u98 98),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3254 127),(R (R Z7205 u88 88) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z244,(R Z4745 u76 76),Z244,Z244⟩,⟨Z1355,(R Z5504 u112 112),Z1355,Z1355⟩,⟨(R u113 Z2527 113),Z6575,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,Z7390,Z3495,Z3495⟩⟩,⟨⟨Z455,(R (R Z4915 u76 76) u78 78),Z455,Z455⟩,⟨Z1516,Z6007,Z1516,Z1516⟩,⟨Z2750,(R Z6804 u88 88),Z2750,Z2750⟩,⟨Z3691,Z7583,Z3691,Z3691⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5077 u22 22) u78 78) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,Z6172,Z1885,Z1885⟩,⟨(R u127 Z3045 127),(R Z7043 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4370 u90 90),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1177 u88 88),(R (R Z5340 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2211,(R Z6412 u98 98),Z2211,Z2211⟩,⟨(R u63 Z3274 63),Z7229,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4766 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1398,Z5650,Z1398,Z1398⟩,⟨(R u49 Z2548 49),Z6647,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3551,(R Z7489 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1617,Z6050,Z1617,Z1617⟩,⟨(R u127 Z2846 127),Z6834,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3739,(R Z7645 u98 98),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z763 15),(R Z5124 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6200,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R Z3095 u52 52),(R (R Z7085 u88 88) u98 98),(R Z3095 u52 52),(R Z3095 u52 52)⟩,(R (R Z4066 u76 76) u90 90)⟩⟩,⟨⟨⟨Z139,Z4464,Z139,Z139⟩,⟨Z1274,(R (R Z5370 u22 22) u86 86),Z1274,Z1274⟩,⟨(R (R Z2268 u36 36) u42 42),Z6474,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3353,(R Z7256 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z365,(R (R (R Z4795 u22 22) u86 86) u112 112),Z365,Z365⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5869 u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6717 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3596,(R Z7513 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z583,(R (R Z4968 u76 76) u90 90),Z583,Z583⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6098,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 Z2902 116),Z6906,(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3823,Z7725,Z3823,Z3823⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R (R Z5202 u20 20) u22 22) u86 86),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2027,(R Z6238 u88 88),Z2027,Z2027⟩,⟨Z3120,Z7111,Z3120,Z3120⟩,(R (R (R Z4126 u22 22) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4256 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R (R Z5288 u20 20) u112 112),Z966,Z966⟩,⟨Z2095,(R Z6312 u98 98),Z2095,Z2095⟩,⟨(R u63 Z3238 63),Z7175,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4712 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1302,(R (R (R Z5417 u22 22) u86 86) u126 126),Z1302,Z1302⟩,⟨(R Z2478 u46 46),(R Z6544 u98 98),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3454,Z7325,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z415 1),(R Z4879 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1496,(R Z5976 u88 88),Z1496,Z1496⟩,⟨(R u49 Z2706 49),Z6759,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3651,(R Z7555 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z5043 u76 76) u112 112),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u100 Z1800 100),Z6136,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2986 u42 42),Z6985,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4298 u22 22) u86 86) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1064,(R (R Z5325 u22 22) u86 86),Z1064,Z1064⟩,⟨(R u106 Z2172 106),(R Z6380 u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3260 127),(R Z7210 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4749 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1369,(R Z5519 u90 90),Z1369,Z1369⟩,⟨(R u113 Z2531 113),Z6583,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3501,(R Z7404 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z465,(R (R (R Z4923 u20 20) u76 76) u90 90),Z465,Z465⟩,⟨(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),Z6023,(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6811,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3701,(R Z7592 u98 98),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R (R Z5084 u22 22) u78 78) u86 86) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1894 u38 38),(R Z6179 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3056 127),Z7052,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4404 u90 90) u109 109),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1190,(R (R (R Z5347 u22 22) u86 86) u109 109),Z1190,Z1190⟩,⟨Z2237,Z6430,Z2237,Z2237⟩,⟨Z3317,Z7233,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z335 79),(R Z4773 u20 20),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1406,(R Z5748 u112 112),Z1406,Z1406⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6656,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3560,(R Z7499 u88 88),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1644,Z6058,Z1644,Z1644⟩,⟨(R u127 Z2852 127),(R Z6843 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3759,Z7655,Z3759,Z3759⟩⟩,⟨⟨(R u15 Z767 15),(R Z5180 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1966 102),Z6208,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z3100,(R Z7093 u88 88),Z3100,Z3100⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4522,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1285 u90 90),(R (R (R Z5393 u22 22) u86 86) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 (R u100 Z2282 100) 106),Z6492,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3372,Z7267,Z3372,Z3372⟩⟩,⟨⟨Z377,(R Z4799 u90 90),Z377,Z377⟩,⟨Z1447,Z5902,Z1447,Z1447⟩,⟨(R u113 Z2633 113),Z6726,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,(R Z7521 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z588,(R (R Z4976 u76 76) u90 90),Z588,Z588⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6103,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2921 49),(R Z6947 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3831,(R Z7736 u98 98),Z3831,Z3831⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R (R Z5206 u20 20) u22 22) u86 86),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z2038,Z6246,Z2038,Z2038⟩,⟨(R u63 Z3140 63),Z7119,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4176 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4260 u22 22) u86 86) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1000 116),(R Z5301 u20 20),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R Z2107 u42 42),Z6330,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3245 63),Z7183,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4724,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1306,(R Z5428 u90 90),Z1306,Z1306⟩,⟨(R u49 Z2511 49),(R Z6552 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3462,Z7338,Z3462,Z3462⟩⟩,⟨⟨(R u65 Z437 65),Z4892,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1501,Z5984,Z1501,Z1501⟩,⟨(R u113 Z2731 113),Z6768,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3666,Z7567,Z3666,Z3666⟩⟩,⟨⟨(R u15 Z728 15),(R Z5054 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1851 100),Z6150,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2991 u42 42),(R Z7000 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4304 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z5329 u22 22) u86 86) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z6395 u88 88),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u63 Z3266 63),Z7216,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4754 u78 78) u90 90),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1388,(R (R Z5541 u90 90) u126 126),Z1388,Z1388⟩,⟨(R u113 Z2535 113),Z6600,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3519,Z7422,Z3519,Z3519⟩⟩,⟨⟨(R Z482 u42 42),(R (R (R Z4933 u20 20) u76 76) u112 112),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6031,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2806,Z6820,Z2806,Z2806⟩,⟨Z3722,Z7611,Z3722,Z3722⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5088 u78 78) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1901 102),Z6186,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3063 127),Z7067,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4420 u90 90) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z5351 u22 22) u86 86) u126 126),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2242,Z6452,Z2242,Z2242⟩,⟨Z3321,Z7240,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4784 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1415 u20 20),(R (R Z5834 u112 112) u126 126),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2574 113),Z6684,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3578,(R Z7503 u88 88),Z3578,Z3578⟩⟩,⟨⟨Z573,(R Z4953 u76 76),Z573,Z573⟩,⟨(R Z1654 u88 88),Z6067,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2880 u52 52),Z6876,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3763,Z7672,Z3763,Z3763⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5189 u78 78) u112 112) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,Z6214,Z1978,Z1978⟩,⟨(R u116 Z3108 116),(R Z7097 u98 98),(R u116 Z3108 116),(R u116 Z3108 116)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4634 u112 112),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1290,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1290,Z1290⟩,⟨(R Z2318 u46 46),Z6512,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3380,Z7278,Z3380,Z3380⟩⟩,⟨⟨Z392,(R (R Z4822 u90 90) u112 112),Z392,Z392⟩,⟨Z1465,Z5935,Z1465,Z1465⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6736,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3620,(R (R Z7526 u88 88) u98 98),Z3620,Z3620⟩⟩,⟨⟨Z618,(R Z4988 u76 76),Z618,Z618⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6114 u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2943 113),(R Z6952 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3848,(R Z7749 u98 98),Z3848,Z3848⟩⟩,⟨⟨Z917,(R (R Z5222 u20 20) u90 90),Z917,Z917⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6256 u98 98),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3186,Z7126,Z3186,Z3186⟩,(R (R (R Z4191 u20 20) u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4206 u20 20),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z941 u20 20),(R Z5241 u20 20),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z2060 102),Z6290,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z3201 u46 46),Z7144,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4648 u126 126),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1295,(R (R (R Z5409 u22 22) u86 86) u109 109),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6536 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R Z7309 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R Z403 u88 88),(R Z4837 u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1478,Z5960,Z1478,Z1478⟩,⟨(R u116 Z2691 116),Z6747,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3639,(R Z7537 u88 88),Z3639,Z3639⟩⟩,⟨⟨Z643,(R (R Z5008 u76 76) u112 112),Z643,Z643⟩,⟨(R Z1787 u36 36),Z6122,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2958 113),(R Z6961 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3862,(R Z7762 u98 98),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4272 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1011 116),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2125,(R Z6355 u88 88),Z2125,Z2125⟩,⟨(R u127 Z3251 127),(R Z7202 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4738 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1314,Z5462,Z1314,Z1314⟩,⟨(R u49 Z2524 49),(R Z6567 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z7363,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z449 65),(R Z4902 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,Z5999,Z1510,Z1510⟩,⟨(R u113 Z2743 113),(R Z6797 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3686,Z7577,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5073 u22 22) u78 78) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6167,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u63 Z3024 63),Z7040,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z3910 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4340,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1168,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1168,Z1168⟩,⟨Z2203,Z6406,Z2203,Z2203⟩,⟨(R u63 Z3271 63),Z7226,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4763 u78 78) u109 109),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,(R (R Z5581 u90 90) u112 112),Z1394,Z1394⟩,⟨Z2541,Z6631,Z2541,Z2541⟩,⟨Z3546,(R Z7445 u98 98),Z3546,Z3546⟩⟩,⟨⟨Z512,(R (R (R Z4939 u22 22) u76 76) u86 86),Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6042,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2837 127),(R Z6829 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3733,Z7638,Z3733,Z3733⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5112 u78 78) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1953 102),(R Z6195 u98 98),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z3087,(R Z7082 u88 88),Z3087,Z3087⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4456 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1259,(R (R Z5365 u22 22) u86 86),Z1259,Z1259⟩,⟨(R (R Z2263 u36 36) u42 42),Z6467,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3328,(R Z7250 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z359,(R (R Z4791 u22 22) u86 86),Z359,Z359⟩,⟨Z1438,(R (R Z5859 u112 112) u126 126),Z1438,Z1438⟩,⟨(R u49 Z2609 49),Z6711,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3591,(R Z7510 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z580,(R Z4964 u76 76),Z580,Z580⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6082,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2885 u52 52),Z6900,(R Z2885 u52 52),(R Z2885 u52 52)⟩,⟨Z3814,(R Z7695 u98 98),Z3814,Z3814⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5196 u20 20) u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,Z6230,Z2002,Z2002⟩,⟨(R u116 Z3114 116),(R Z7108 u98 98),(R u116 Z3114 116),(R u116 Z3114 116)⟩,(R Z4114 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4238 u20 20) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R (R Z5264 u20 20) u112 112),Z961,Z961⟩,⟨(R u102 Z2072 102),(R Z6296 u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z3234 63),Z7166,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4696 u109 109) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1299,(R (R (R (R Z5414 u22 22) u86 86) u112 112) u126 126),Z1299,Z1299⟩,⟨(R Z2475 u46 46),(R Z6541 u98 98),(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨Z3445,(R Z7318 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z408 1),Z4857,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1482,Z5966,Z1482,Z1482⟩,⟨Z2700,Z6753,Z2700,Z2700⟩,⟨Z3645,(R Z7547 u88 88),Z3645,Z3645⟩⟩,⟨⟨Z688,(R (R Z5032 u76 76) u112 112),Z688,Z688⟩,⟨(R u100 Z1796 100),(R Z6131 u98 98),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2972,Z6977,Z2972,Z2972⟩,⟨Z3868,Z7832,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4294 u22 22) u86 86) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5321 u22 22) u86 86),Z1023,Z1023⟩,⟨(R u106 Z2166 106),(R (R Z6363 u88 88) u98 98),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3257 127),(R Z7206 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z247,(R (R Z4746 u76 76) u109 109),Z247,Z247⟩,⟨Z1356,(R Z5509 u90 90),Z1356,Z1356⟩,⟨(R u113 Z2528 113),Z6579,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,(R Z7399 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z459,(R (R (R Z4917 u76 76) u78 78) u112 112),Z459,Z459⟩,⟨Z1519,Z6008,Z1519,Z1519⟩,⟨Z2753,(R Z6805 u88 88),Z2753,Z2753⟩,⟨Z3694,Z7587,Z3694,Z3694⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5080 u22 22) u78 78) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1886,Z6174,Z1886,Z1886⟩,⟨(R u127 Z3049 127),Z7044,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z88,(R Z4374 u90 90),Z88,Z88⟩,⟨(R Z1179 u88 88),(R (R Z5341 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2212,Z6416,Z2212,Z2212⟩,⟨(R u127 Z3297 127),Z7230,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4767 u78 78) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1400,(R Z5739 u112 112),Z1400,Z1400⟩,⟨(R u49 Z2549 49),Z6651,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3553,(R Z7490 u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1629,Z6052,Z1629,Z1629⟩,⟨(R u127 Z2847 127),Z6837,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3741,(R Z7647 u98 98),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z764 15),(R Z5166 u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1960 102),Z6203,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z3096 u52 52),(R Z7086 u88 88),(R Z3096 u52 52),(R Z3096 u52 52)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4498 u112 112),Z141,Z141⟩,⟨Z1277,(R (R Z5371 u22 22) u86 86),Z1277,Z1277⟩,⟨(R u106 (R u100 Z2270 100) 106),Z6476,(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨Z3355,Z7258,Z3355,Z3355⟩⟩,⟨⟨Z366,(R (R Z4796 u22 22) u86 86),Z366,Z366⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5870 u112 112) u126 126),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6719,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3613,(R Z7514 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z585,(R (R Z4971 u76 76) u90 90),Z585,Z585⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6099,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2909 u88 88),Z6910,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3826,Z7726,Z3826,Z3826⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R (R (R (R Z5203 u20 20) u22 22) u86 86) u109 109),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2028,(R Z6240 u88 88),Z2028,Z2028⟩,⟨Z3124,Z7116,Z3124,Z3124⟩,(R (R (R Z4128 u22 22) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4257 u22 22) u86 86) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,(R Z5289 u20 20),Z967,Z967⟩,⟨Z2096,Z6315,Z2096,Z2096⟩,⟨(R u63 Z3241 63),Z7176,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4714 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1303,(R Z5418 u90 90),Z1303,Z1303⟩,⟨Z2479,(R Z6546 u98 98),Z2479,Z2479⟩,⟨Z3456,Z7331,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z424 1),Z4881,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1497,Z5980,Z1497,Z1497⟩,⟨(R u49 Z2707 49),Z6762,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,(R Z7559 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R Z696 u46 46),(R Z5044 u76 76),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1817,Z6143,Z1817,Z1817⟩,⟨(R Z2988 u42 42),Z6991,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4299 u22 22) u86 86) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z5326 u22 22) u86 86) u126 126),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z6382 u88 88),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u127 Z3261 127),(R Z7213 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4750 u76 76) u126 126),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1371,(R (R Z5531 u90 90) u126 126),Z1371,Z1371⟩,⟨(R u113 Z2532 113),Z6584,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3503,(R Z7410 u88 88),Z3503,Z3503⟩⟩,⟨⟨Z471,(R (R Z4924 u20 20) u76 76),Z471,Z471⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126),Z6027,(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6817,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3703,(R Z7595 u98 98),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5085 u22 22) u78 78) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1896 u38 38),(R Z6180 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3057 127),(R Z7054 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4406 u90 90) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1191,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1191,Z1191⟩,⟨Z2238,Z6432,Z2238,Z2238⟩,⟨Z3318,Z7236,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z340 79),(R Z4776 u20 20),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1407,Z5826,Z1407,Z1407⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6667,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3566,(R Z7500 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1645,(R Z6062 u98 98),Z1645,Z1645⟩,⟨Z2855,(R Z6847 u98 98),Z2855,Z2855⟩,⟨Z3760,Z7662,Z3760,Z3760⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5183 u78 78) u109 109) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z6210,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z3101,(R Z7094 u88 88),Z3101,Z3101⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4538 u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1286 u90 90),(R (R Z5394 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2312,(R Z6494 u98 98),Z2312,Z2312⟩,⟨Z3373,Z7273,Z3373,Z3373⟩⟩,⟨⟨Z378,(R Z4813 u90 90),Z378,Z378⟩,⟨Z1452,Z5906,Z1452,Z1452⟩,⟨(R u113 Z2635 113),Z6731,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3617,(R (R Z7522 u88 88) u98 98),Z3617,Z3617⟩⟩,⟨⟨Z589,(R (R Z4977 u76 76) u90 90),Z589,Z589⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6104,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2930 49),(R Z6948 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3832,(R Z7741 u98 98),Z3832,Z3832⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R (R Z5207 u20 20) u22 22) u86 86) u126 126),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2039,Z6248,Z2039,Z2039⟩,⟨(R u127 Z3163 127),Z7120,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4262 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,(R (R Z5302 u20 20) u126 126),Z1004,Z1004⟩,⟨(R Z2108 u42 42),Z6343,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3247 63),(R Z7188 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4732 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R (R Z5430 u90 90) u126 126),Z1307,Z1307⟩,⟨(R u49 Z2513 49),(R Z6562 u98 98),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3463,(R Z7343 u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z440 65),(R Z4893 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1503,(R Z5990 u98 98),Z1503,Z1503⟩,⟨(R u113 Z2732 113),Z6781,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3668,(R Z7568 u98 98),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5055 u76 76) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6152,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u106 Z2994 106),Z7017,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4306 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1075,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1075,Z1075⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z6398 u88 88),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R u63 Z3267 63),(R Z7217 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4755 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1389,(R Z5560 u90 90),Z1389,Z1389⟩,⟨(R u113 Z2536 113),Z6603,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3521,Z7423,Z3521,Z3521⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4935 u20 20) u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6032,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2814 63),Z6822,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3725,Z7617,Z3725,Z3725⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5098 u78 78) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1907 102),Z6188,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z3068,(R Z7068 u88 88),Z3068,Z3068⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4426,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5352 u22 22) u86 86),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2248,(R Z6454 u98 98),Z2248,Z2248⟩,⟨Z3324,Z7241,Z3324,Z3324⟩⟩,⟨⟨Z349,(R (R (R Z4785 u22 22) u86 86) u90 90),Z349,Z349⟩,⟨Z1417,Z5835,Z1417,Z1417⟩,⟨(R u113 Z2576 113),Z6686,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3579,(R Z7504 u88 88),Z3579,Z3579⟩⟩,⟨⟨Z574,(R Z4955 u76 76),Z574,Z574⟩,⟨Z1655,Z6071,Z1655,Z1655⟩,⟨(R Z2881 u52 52),Z6883,(R Z2881 u52 52),(R Z2881 u52 52)⟩,⟨Z3764,Z7680,Z3764,Z3764⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5190 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1984,Z6216,Z1984,Z1984⟩,⟨Z3109,Z7098,Z3109,Z3109⟩,(R (R Z4104 u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4636 u112 112),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1291,(R (R Z5405 u22 22) u86 86),Z1291,Z1291⟩,⟨(R Z2319 u46 46),Z6514,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3395,Z7285,Z3395,Z3395⟩⟩,⟨⟨Z394,(R Z4823 u90 90),Z394,Z394⟩,⟨Z1466,Z5955,Z1466,Z1466⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6737,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3632,(R (R Z7529 u88 88) u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z621 15),(R Z4989 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,(R Z6115 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2946 113),(R Z6954 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3854,(R Z7752 u98 98),Z3854,Z3854⟩⟩,⟨⟨Z936,(R (R Z5224 u20 20) u90 90),Z936,Z936⟩,⟨(R (R Z2052 u36 36) u38 38),Z6267,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3188,Z7127,Z3188,Z3188⟩,(R (R (R Z4192 u20 20) u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26118 ok26118)
