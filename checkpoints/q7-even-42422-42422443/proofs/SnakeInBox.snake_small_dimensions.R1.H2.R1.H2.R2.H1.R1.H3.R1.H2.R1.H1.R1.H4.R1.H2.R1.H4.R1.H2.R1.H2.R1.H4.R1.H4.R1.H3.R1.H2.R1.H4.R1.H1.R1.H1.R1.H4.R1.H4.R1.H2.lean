import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s18763 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113262784593998) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 1135039055815114816) (lf 1433647) (lf 1433647)) (node (lf 16309248211) (lf 7231871355800711905300) (lf 16309248211) (lf 16309248211)) (lf 1958079)) (node (node (lf 2885804043) (lf 8053424152) (lf 2885804043) (lf 2885804043)) (node (lf 134702591025317) (lf 1098959680724262932) (lf 134702591025317) (lf 134702591025317)) (node (lf 876647) (lf 8560054952304818077732) (lf 876647) (lf 876647)) (lf 3359035)) (node (node (lf 810733704834072708) (lf 8855355975473992138780) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150620029098) (lf 1044942878508122180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16108036324) (lf 9002902914162754109482) (lf 16108036324) (lf 16108036324)) (lf 3424633)) (node (node (lf 2214797329) (lf 8053588012) (lf 2214797329) (lf 2214797329)) (node (lf 1035941177349128326) (lf 6789167505832317108232) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104664461493) (lf 9003056051943247773766) (lf 139104664461493) (lf 139104664461493)) (lf 112161125400616))) (node (node (node (lf 1204363) (lf 79170608758800) (lf 1204363) (lf 1204363)) (node (lf 92484965266054652776169490) (lf 9298239990318203011150) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16443482309) (lf 6936804515414115024916) (lf 16443482309) (lf 16443482309)) (lf 3285391)) (node (node (lf 85771571773572) (lf 113254932676632) (lf 85771571773572) (lf 85771571773572)) (node (lf 135802102669491) (lf 90167202013220) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925283) (lf 8560172045895129923620) (lf 1925283) (lf 1925283)) (lf 3293509)) (node (node (lf 6107389979) (lf 98964099989544) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311901) (lf 1044950575089516626) (lf 68723839311901) (lf 68723839311901)) (node (lf 68726792233005) (lf 9002857885863061717048) (lf 68726792233005) (lf 68726792233005)) (lf 3539327)) (node (node (lf 88255274378863047984037892) (lf 810743594733699118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385855918146) (lf 6936804508817045258248) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 13872528070710259515448) (lf 10939727916))) (node (node (node (lf 1220741) (lf 927820693310537744) (lf 1220741) (lf 1220741)) (node (lf 33538661834789) (lf 860277697908342792) (lf 33538661834789) (lf 33538661834789)) (node (lf 1810525) (lf 7453367392674450538516) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 13892706439) (lf 1080983764853276696) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136297) (lf 882810541734133802) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638241477) (lf 6936741474914936373286) (lf 15638241477) (lf 15638241477)) (lf 3359063)) (node (node (lf 10537361557) (lf 113257751363624) (lf 10537361557) (lf 10537361557)) (node (lf 532543) (lf 6051198663690790535176) (lf 532543) (lf 532543)) (node (lf 16040943823) (lf 7305793462074738245692) (lf 16040943823) (lf 16040943823)) (lf 10939105304)) (node (node (lf 127005875364007) (lf 9298086853637220974644) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315497029) (lf 9002857859474782650376) (lf 7315497029) (lf 7315497029)) (lf 68727732084845) (lf 981884785264377910))) (node (node (node (lf 13355901063) (lf 1134992876326060056) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337364) (lf 1098953083654496264) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16980353229) (lf 1044916484659019796) (lf 16980353229) (lf 16980353229)) (lf 3326251)) (node (node (lf 12013723795) (lf 1134992876326191132) (lf 12013723795) (lf 12013723795)) (node (lf 1515700) (lf 945860937456959544) (lf 1515700) (lf 1515700)) (node (lf 16577781927) (lf 828755797172748330) (lf 16577781927) (lf 16577781927)) (lf 3178861)) (node (node (lf 188431) (lf 1135006070465789996) (lf 188431) (lf 188431)) (node (lf 680003) (lf 6936714436824497684488) (lf 680003) (lf 680003)) (node (lf 7718199347) (lf 8560181070686570725444) (lf 7718199347) (lf 7718199347)) (lf 819744752848519196)) (node (node (lf 58827831894059) (lf 918836583665762362) (lf 58827831894059) (lf 58827831894059)) (node (lf 647245) (lf 8117513223126915891208) (lf 647245) (lf 647245)) (lf 1153060609606779068) (lf 119857706909760)))) (node (node (node (node (lf 155659) (lf 13087211606) (lf 155659) (lf 155659)) (node (lf 11745452175) (lf 1080976068271849548) (lf 11745452175) (lf 11745452175)) (node (lf 1728709) (lf 6936741465019331723284) (lf 1728709) (lf 1728709)) (lf 8658067569)) (node (node (lf 1269899) (lf 918833285130780696) (lf 1269899) (lf 1269899)) (node (lf 134702859460757) (lf 860288694903832612) (lf 134702859460757) (lf 134702859460757)) (node (lf 106994141370981130044981282) (lf 7231952429390097743908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178813)) (node (node (lf 5838675991) (lf 8855419025868775440412) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 1098986074036666436) (lf 1548349) (lf 1548349)) (node (lf 7181262891) (lf 8560136024794692288562) (lf 7181262891) (lf 7181262891)) (lf 3187075)) (node (node (lf 1319069) (lf 1080976068271767596) (lf 1319069) (lf 1319069)) (node (lf 4765294601) (lf 7453250292487068925960) (lf 4765294601) (lf 4765294601)) (node (lf 8121147507) (lf 1044946171472969802) (lf 8121147507) (lf 8121147507)) (lf 98966985670700))) (node (node (node (lf 7158066364012550996100) (lf 702640712478588944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816619602099) (lf 1135026961187029078) (lf 102816619602099) (lf 102816619602099)) (node (lf 1794139) (lf 7748461254658811691028) (lf 1794139) (lf 1794139)) (lf 3490065)) (node (node (lf 112160656146564) (lf 138546787123224) (lf 112160656146564) (lf 112160656146564)) (node (lf 100617327796375) (lf 860288695038050342) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876069) (lf 7748524313849688014884) (lf 1876069) (lf 1876069)) (lf 3244363)) (node (node (lf 14698127515) (lf 100063611633704) (lf 14698127515) (lf 14698127515)) (node (lf 68723570745373) (lf 1098993770618060882) (lf 68723570745373) (lf 68723570745373)) (node (lf 110016824881924623630434348) (lf 882806689282687032) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 89619861864464)) (node (node (lf 125356406513826) (lf 819754092523339828) (lf 125356406513826) (lf 125356406513826)) (node (lf 129207314800843) (lf 7748461248061741924360) (lf 129207314800843) (lf 129207314800843)) (lf 8389615675) (lf 138546787147820))) (node (node (node (lf 13221798021) (lf 927820693847523344) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412517) (lf 860288693024784392) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718491165) (lf 9002893894868871446548) (lf 68725718491165) (lf 68725718491165)) (lf 3490079)) (node (node (lf 1187983) (lf 85764860084252) (lf 1187983) (lf 1187983)) (node (lf 66524816023605) (lf 1044940128319766570) (lf 66524816023605) (lf 66524816023605)) (node (lf 15369543845) (lf 7231952430489609371686) (lf 15369543845) (lf 15369543845)) (lf 3195229)) (node (node (lf 12684894365) (lf 131949449314344) (lf 12684894365) (lf 12684894365)) (node (lf 1564859) (lf 6936642379230459625480) (lf 1564859) (lf 1564859)) (node (lf 7584211053) (lf 882808888305942588) (lf 7584211053) (lf 7584211053)) (lf 13086752792)) (node (node (lf 31338833174565) (lf 9298239976024551850036) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832738507) (lf 8560172030501967134728) (lf 14832738507) (lf 14832738507)) (lf 68727329235005) (lf 918836589504331834))) (node (node (node (lf 22541666230281) (lf 4295295000) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716973740181) (lf 860285395295158292) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832738461) (lf 6789149506826970382372) (lf 14832738461) (lf 14832738461)) (lf 3408175)) (node (node (lf 14161436819) (lf 9297969746852769595420) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949035) (lf 882810542942093372) (lf 67623924949035) (lf 67623924949035)) (node (lf 62129454243881) (lf 846770195682263082) (lf 62129454243881) (lf 62129454243881)) (lf 3342701)) (node (node (lf 1319063) (lf 981884780365135916) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 7748371176069194350600) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 909834884116725828) (lf 16577880243) (lf 16577880243)) (lf 918841536836894748)) (node (node (lf 837765199679471754) (lf 927843783591706682) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 647185) (lf 990866692060708872) (lf 647185) (lf 647185)) (lf 1007735) (lf 13087211584)))) (node (node (node (node (lf 1138821) (lf 1135026965952036954) (lf 1138821) (lf 1138821)) (node (lf 8781505959233624260750) (lf 1080976068808933452) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443400389) (lf 7748398204264028389396) (lf 16443400389) (lf 16443400389)) (lf 8657969217)) (node (node (lf 11476885643) (lf 918834384642424856) (lf 11476885643) (lf 11476885643)) (node (lf 9002857884217955877012) (lf 891817740586237988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1876163) (lf 7231970443788607258660) (lf 1876163) (lf 1876163)) (lf 3440961)) (node (node (lf 31338296188949) (lf 4295327784) (lf 31338296188949) (lf 31338296188949)) (node (lf 33539064438813) (lf 990900776048754758) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846250155) (lf 9002893911361545863218) (lf 16846250155) (lf 16846250155)) (lf 3416479)) (node (node (lf 352291) (lf 113257751363628) (lf 352291) (lf 352291)) (node (lf 860229) (lf 765686710691774472) (lf 860229) (lf 860229)) (lf 7986798647) (lf 4496818220))) (node (node (node (lf 4630585349) (lf 918813493921382416) (lf 4630585349) (lf 4630585349)) (node (lf 8929043885775664726162) (lf 105012488036360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139083) (lf 9002839851673342902292) (lf 138003542139083) (lf 138003542139083)) (lf 3326229)) (node (node (lf 3154239495) (lf 1080976068271767576) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651925142) (lf 891817740720455718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258149) (lf 9002902910864219226148) (lf 7047258149) (lf 7047258149)) (lf 3211601)) (node (node (lf 14698373275) (lf 131948912050216) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 1098999268176199772) (lf 139100906021021) (lf 139100906021021)) (node (lf 7584211023) (lf 8560235107285029503032) (lf 7584211023) (lf 7584211023)) (lf 927848735286345744)) (node (node (lf 30239724216359) (lf 9297996781644673400884) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 9002839845076273135624) (lf 1679437) (lf 1679437)) (lf 16980599003) (lf 918841538044854318))) (node (node (node (lf 4765048839) (lf 1134986279256768528) (lf 4765048839) (lf 4765048839)) (node (lf 64325524332597) (lf 882780300131205128) (lf 64325524332597) (lf 64325524332597)) (node (lf 16980353243) (lf 9002902902068126203924) (lf 16980353243) (lf 16980353243)) (lf 3260709)) (node (node (lf 1204243) (lf 1134992876326158364) (lf 1204243) (lf 1204243)) (node (lf 35737953443865) (lf 882810542271004722) (lf 35737953443865) (lf 35737953443865)) (node (lf 7449927719) (lf 846767996659007526) (lf 7449927719) (lf 7449927719)) (lf 3318163)) (node (node (lf 14832607389) (lf 837765192095219756) (lf 14832607389) (lf 14832607389)) (node (lf 11806492703664705601592) (lf 8117233999950018412552) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175194345) (lf 8560199080687033729084) (lf 16175194345) (lf 16175194345)) (lf 10939449368)) (node (node (lf 57728185999399) (lf 918834384642506806) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302214671) (lf 7748524298456525225992) (lf 5302214671) (lf 5302214671)) (lf 114852675792889672121417788) (lf 1080966176089964602))) (node (node (node (lf 79790579942186610048679940) (lf 138546786926616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 134702859460787) (lf 882786897200971796) (lf 134702859460787) (lf 134702859460787)) (node (lf 778319) (lf 8560036937906308562980) (lf 778319) (lf 778319)) (lf 3227955)) (node (node (lf 29139004497941) (lf 837755296893321244) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399648923) (lf 1044940129527726140) (lf 103916399648923) (lf 103916399648923)) (node (lf 7584161833) (lf 8117450191423830261802) (lf 7584161833) (lf 7584161833)) (lf 3178869)) (node (node (lf 1269903) (lf 918836583665713196) (lf 1269903) (lf 1269903)) (node (lf 15369609413) (lf 9002749773083725561864) (lf 15369609413) (lf 15369609413)) (node (lf 68727597867061) (lf 9003056050843736145988) (lf 68727597867061) (lf 68727597867061)) (lf 1080953531236483100)) (node (node (lf 8633913991695749628042) (lf 1135019264605519936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271052682756112) (lf 1098953083654602760) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 2105595) (lf 927853684363739212)))) (node (node (node (node (lf 1138823) (lf 138551552344184) (lf 1138823) (lf 1138823)) (node (lf 16107552912) (lf 1080977167783477326) (lf 16107552912) (lf 16107552912)) (node (lf 1810581) (lf 7231925398996240449556) (lf 1810581) (lf 1810581)) (lf 3162371)) (node (node (lf 13758603403) (lf 102258876825624) (lf 13758603403) (lf 13758603403)) (node (lf 65424767508531) (lf 945846088077295652) (lf 65424767508531) (lf 65424767508531)) (node (lf 1892547) (lf 9002857874867945439268) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 1269787) (lf 8053424168) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 111057922941002) (lf 35738221977629) (lf 35738221977629)) (node (lf 68726792478765) (lf 7231970454783723536440) (lf 68726792478765) (lf 68726792478765)) (lf 3383707)) (node (node (lf 1400995) (lf 1135039055815114796) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 7231925392399170682888) (lf 1663051) (lf 1663051)) (lf 70926621122617) (lf 13086933036))) (node (node (node (lf 1122437) (lf 9297969740255699828752) (lf 1122437) (lf 1122437)) (node (lf 33538930286643) (lf 107764958093380) (lf 33538930286643) (lf 33538930286643)) (node (lf 990912328639266970) (lf 8117414150532183326740) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375389)) (node (node (lf 13892722831) (lf 113257751363608) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558569) (lf 1044940128051331110) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852564549) (lf 990882085223497764) (lf 7852564549) (lf 7852564549)) (lf 3227987)) (node (node (lf 10478020867438799962132) (lf 1080976068271767592) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1135011022429913244) (lf 1099005865245966440) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16175194347) (lf 9003002001051137835064) (lf 16175194347) (lf 16175194347)) (lf 1134996725959720976)) (node (node (lf 88858040197222780681601030) (lf 8855355988668131672116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458688581) (lf 7748479262460251439112) (lf 51132458688581) (lf 51132458688581)) (lf 16846250171) (lf 107214463828020))) (node (node (node (lf 13355786375) (lf 85766202163224) (lf 13355786375) (lf 13355786375)) (node (lf 33538661720085) (lf 1044909887320743944) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103053766861) (lf 8560235087493820203028) (lf 139103053766861) (lf 139103053766861)) (lf 3211559)) (node (node (lf 5570453523) (lf 85766202294300) (lf 5570453523) (lf 5570453523)) (node (lf 12416630964) (lf 105015306715186) (lf 12416630964) (lf 12416630964)) (node (lf 15638257831) (lf 8560280133385698639910) (lf 15638257831) (lf 15638257831)) (lf 3260771)) (node (node (lf 270351) (lf 837768490630152236) (lf 270351) (lf 270351)) (node (lf 1597507) (lf 6125057697579801018376) (lf 1597507) (lf 1597507)) (node (lf 7986913395) (lf 990895279363031100) (lf 7986913395) (lf 7986913395)) (lf 138551552344088)) (node (node (lf 57727112224777) (lf 918834387595395126) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813011087502) (lf 9002902895471056437256) (lf 113813011087502) (lf 113813011087502)) (lf 141304224522429) (lf 112163272884288))) (node (node (node (lf 9195012228) (lf 112155286667288) (lf 9195012228) (lf 9195012228)) (node (lf 103916265447589) (lf 1044940126843371540) (lf 103916265447589) (lf 103916265447589)) (node (lf 843877) (lf 7231889378995314442276) (lf 843877) (lf 843877)) (lf 3424565)) (node (node (lf 10537312403) (lf 1080949679992602652) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393243) (lf 909834883244310596) (lf 138001394393243) (lf 138001394393243)) (node (lf 131957033582820) (lf 7748524317148222898218) (lf 131957033582820) (lf 131957033582820)) (lf 3309941)) (node (node (lf 1318945) (lf 113254932676652) (lf 1318945) (lf 1318945)) (node (lf 6912925767) (lf 7231871349203642138632) (lf 6912925767) (lf 6912925767)) (node (lf 13724936101522781798452) (lf 8560235114981610897478) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 1135014318951071772)) (node (node (lf 59927477723173) (lf 1135020364117164096) (lf 59927477723173) (lf 59927477723173)) (node (lf 12470404365078690807826) (lf 8560027921910960783380) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2056439) (lf 1080976073842098252))))) (node (node (node (node (node (lf 155653) (lf 981897981551394894) (lf 155653) (lf 155653)) (node (lf 25841409253391) (lf 138546787582016) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698569875) (lf 9002758786880050085908) (lf 14698569875) (lf 14698569875)) (lf 1153058960071049406)) (node (node (lf 5033287691) (lf 138546786959384) (lf 5033287691) (lf 5033287691)) (node (lf 134702591025301) (lf 860278799299035172) (lf 134702591025301) (lf 134702591025301)) (node (lf 942183) (lf 7305712384087305895972) (lf 942183) (lf 942183)) (lf 3391803)) (node (node (lf 1237015) (lf 918820093944234012) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 1044942872669577284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925227) (lf 909820590465564714) (lf 1925227) (lf 1925227)) (lf 3449251)) (node (node (lf 4362346521) (lf 138546787123244) (lf 4362346521) (lf 4362346521)) (node (lf 126457193447558) (lf 6936741458422261956616) (lf 126457193447558) (lf 126457193447558)) (node (lf 16980549813) (lf 1098987168515063878) (lf 16980549813) (lf 16980549813)) (lf 113260637044776))) (node (node (node (lf 1335435) (lf 79172890460176) (lf 1335435) (lf 1335435)) (node (lf 92487031301390908245950482) (lf 1135020364117508174) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443285653) (lf 7231952420594004721684) (lf 16443285653) (lf 16443285653)) (lf 3293443)) (node (node (lf 918820095555354756) (lf 119852807749656) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 101717107859607) (lf 1098983323445657636) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990851) (lf 882795694166409252) (lf 1990851) (lf 1990851)) (lf 3342661)) (node (node (lf 10537361555) (lf 1135006070465789992) (lf 10537361555) (lf 10537361555)) (node (lf 33538661785629) (lf 1044950569250971730) (lf 33538661785629) (lf 33538661785629)) (node (lf 110016824881924623630630988) (lf 7453367412465659838520) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 113262784528419)) (node (node (lf 88255274414891845003001860) (lf 9297978763947629002798) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291179273090748661770) (lf 7231952413996934955016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13872528070710259417144) (lf 13087211564))) (node (node (node (lf 1351813) (lf 79170609086480) (lf 1351813) (lf 1351813)) (node (lf 33538661834773) (lf 738665112055087112) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718605901) (lf 8117450179329202356244) (lf 68725718605901) (lf 68725718605901)) (lf 3522845)) (node (node (lf 13892968591) (lf 131949449314328) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136281) (lf 882798991828877354) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638241445) (lf 8560054953404329705510) (lf 15638241445) (lf 15638241445)) (lf 3424599)) (node (node (lf 12684861595) (lf 131948912230440) (lf 12684861595) (lf 12684861595)) (node (lf 516155) (lf 6272559592575707807752) (lf 516155) (lf 516155)) (node (lf 16040911055) (lf 7453367414664683094076) (lf 16040911055) (lf 16040911055)) (lf 13086588952)) (node (node (lf 1035927981531652258) (lf 98964100268084) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315628109) (lf 7305793433487435923464) (lf 7315628109) (lf 7315628109)) (lf 70926889558125) (lf 1135007172595253302))) (node (node (node (lf 13356032135) (lf 2953117720) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593222676) (lf 860277698713649172) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832738461) (lf 9003056024455457079316) (lf 14832738461) (lf 14832738461)) (lf 3391789)) (node (node (lf 14161207443) (lf 6715425576528734748700) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 990896933730746424) (lf 1531963) (lf 1531963)) (node (lf 15503777959) (lf 7231970447087142141994) (lf 15503777959) (lf 15503777959)) (lf 3244397)) (node (node (lf 778263) (lf 837769590141796396) (lf 778263) (lf 778263)) (node (lf 1614019) (lf 7231862342004387381256) (lf 1614019) (lf 1614019)) (node (lf 16577896691) (lf 891820485607211076) (lf 16577896691) (lf 16577896691)) (lf 837759151358033948)) (node (node (lf 90068884532267570048622626) (lf 102262634971194) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7583948877) (lf 8560235080896750436360) (lf 7583948877) (lf 7583948877)) (lf 1139548161054572732) (lf 119859854393408)))) (node (node (node (node (lf 548875) (lf 138551552344150) (lf 548875) (lf 548875)) (node (lf 16040452267) (lf 112158239801420) (lf 16040452267) (lf 16040452267)) (node (lf 2007251) (lf 7231889370199221420052) (lf 2007251) (lf 2007251)) (lf 8658067521)) (node (node (lf 1400971) (lf 98964099989528) (lf 1400971) (lf 1400971)) (node (lf 134702322458773) (lf 860290893927120932) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892581) (lf 8560118002699601379364) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 12282159251) (lf 9298239962830412316700) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026797) (lf 1098986069003329604) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040943819) (lf 846774593728774194) (lf 16040943819) (lf 16040943819)) (lf 3219847)) (node (node (lf 1319057) (lf 112158239719468) (lf 1319057) (lf 1319057)) (node (lf 860231) (lf 7748398197666958622728) (lf 860231) (lf 860231)) (node (lf 8121147495) (lf 1044956067077619804) (lf 8121147495) (lf 8121147495)) (lf 107214463729708))) (node (node (node (lf 1089541) (lf 9297861653864642740240) (lf 1089541) (lf 1089541)) (node (lf 100617462112403) (lf 131949449314390) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278219) (lf 8117396136133673811988) (lf 51133398278219) (lf 51133398278219)) (lf 3178773)) (node (node (lf 112160656195716) (lf 927853678659469336) (lf 112160656195716) (lf 112160656195716)) (node (lf 135801968418983) (lf 860290894061338662) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315726437) (lf 8117459195324550135844) (lf 7315726437) (lf 7315726437)) (lf 3260747)) (node (node (lf 12550627475) (lf 1135007169977434152) (lf 12550627475) (lf 12550627475)) (node (lf 95509714816837451367415836) (lf 1098993765584724050) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 110016824868412175078228012) (lf 8560181064089500958776) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 107212047908880)) (node (node (lf 125355399856260) (lf 9297978767246163886132) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634004080183119200394) (lf 8117396129536604045320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8255135803) (lf 138551552344108))) (node (node (node (lf 2617319431) (lf 981863889644470288) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412501) (lf 846751500964691976) (lf 64324987412501) (lf 64324987412501)) (node (lf 1567320846287716428) (lf 7453376399873705295892) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3522847)) (node (node (lf 10805715081) (lf 85766202261532) (lf 10805715081) (lf 10805715081)) (node (lf 31339638497305) (lf 1098983323848310826) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892455) (lf 8560118003799113007142) (lf 1892455) (lf 1892455)) (lf 3244381)) (node (node (lf 14832378013) (lf 1135039055815114792) (lf 14832378013) (lf 14832378013)) (node (lf 1564855) (lf 7231790284410349322248) (lf 1564855) (lf 1564855)) (node (lf 7584194665) (lf 8560181066288524214332) (lf 7584194665) (lf 7584194665)) (lf 112161125400600)) (node (node (lf 22542605918217) (lf 1135006070466347060) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738501) (lf 882780301003620360) (lf 14832738501) (lf 14832738501)) (lf 68726792364093) (lf 927843788759089210))) (node (node (node (lf 1677860873) (lf 112155286634520) (lf 1677860873) (lf 1677860873)) (node (lf 134702591025331) (lf 860288693830090772) (lf 134702591025331) (lf 134702591025331)) (node (lf 16980353181) (lf 6936723459416915230756) (lf 16980353181) (lf 16980353181)) (lf 3457327)) (node (node (lf 7748434236364146507923) (lf 819740898383806492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 882808887433527356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66527500754985) (lf 7305793452179133595690) (lf 66527500754985) (lf 66527500754985)) (lf 3285391)) (node (node (lf 1319055) (lf 100063611633708) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 8117306057544056471560) (lf 1613893) (lf 1613893)) (node (lf 16846315699) (lf 8560280149878373056580) (lf 16846315699) (lf 16846315699)) (lf 927831143905607708)) (node (node (lf 1053944579064422562) (lf 112155958018112) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 925773) (lf 9003001974662858768392) (lf 925773) (lf 925773)) (lf 974943) (lf 138549404860480)))) (node (node (node (node (lf 1204357) (lf 131954482544752) (lf 1204357) (lf 1204357)) (node (lf 16174669969) (lf 9298239989218691383372) (lf 16174669969) (lf 16174669969)) (node (lf 14161584277) (lf 8117333085738890510356) (lf 14161584277) (lf 14161584277)) (lf 17249050865)) (node (node (lf 13624500363) (lf 1080963973643681816) (lf 13624500363) (lf 13624500363)) (node (lf 9002857885867424645268) (lf 891802892548751396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1876131) (lf 8117414159328276348964) (lf 1876131) (lf 1876131)) (lf 3473729)) (node (node (lf 31337759285257) (lf 112155286667304) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860077) (lf 1044943972181205062) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772246187) (lf 9002902918560800620594) (lf 15772246187) (lf 15772246187)) (lf 3473789)) (node (node (lf 417827) (lf 131948912230444) (lf 417827) (lf 417827)) (node (lf 565257) (lf 9002776794681489833992) (lf 565257) (lf 565257)) (lf 16577880247) (lf 13086752812))) (node (node (node (lf 2483200005) (lf 79172890591248) (lf 2483200005) (lf 2483200005)) (node (lf 8929061900174174208146) (lf 105014367084580) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139035) (lf 7231970434992514236436) (lf 138003542139035) (lf 138003542139035)) (lf 3375385)) (node (node (lf 5301985295) (lf 112158239719448) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 909832139229970470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852630117) (lf 8117477209723059650596) (lf 7852630117) (lf 7852630117)) (lf 3293521)) (node (node (lf 8043618171440365453450) (lf 8053588008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971869) (lf 1098999263142862940) (lf 139100905971869) (lf 139100905971869)) (node (lf 7584210991) (lf 945857084065988664) (lf 7584210991) (lf 7584210991)) (lf 89619862044688)) (node (node (lf 56628540153895) (lf 918833285130879028) (lf 56628540153895) (lf 56628540153895)) (node (lf 5167996997) (lf 7231970428395444469768) (lf 5167996997) (lf 5167996997)) (lf 16980598971) (lf 95668451065902))) (node (node (node (lf 9597689991) (lf 85764591550488) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 945860934235734024) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853149) (lf 8117477200926966628372) (lf 14832853149) (lf 14832853149)) (lf 3309861)) (node (node (lf 3422724115) (lf 810733698323677212) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023593) (lf 882803389875388466) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040927463) (lf 8560172046994641551398) (lf 16040927463) (lf 16040927463)) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 95661806960684) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 8559955857719852957704) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17248952553) (lf 909830486070214716) (lf 17248952553) (lf 17248952553)) (lf 13086933016)) (node (node (lf 57727112241161) (lf 1080963973643763766) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 8117459179931387346952) (lf 131405532717255) (lf 131405532717255)) (lf 139105067245789) (lf 102265521111098))) (node (node (node (lf 79174032212100) (lf 98959536521240) (lf 79174032212100) (lf 79174032212100)) (node (lf 99517816152213) (lf 945860935041040404) (lf 99517816152213) (lf 99517816152213)) (node (lf 2105565) (lf 747687705345048612) (lf 2105565) (lf 2105565)) (lf 3277107)) (node (node (lf 10182836929063844724740) (lf 7527109337371195686940) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001394393267) (lf 105015977803836) (lf 138001394393267) (lf 138001394393267)) (node (lf 8121032745) (lf 8560172049193664806954) (lf 8121032745) (lf 8121032745)) (lf 3195253)) (node (node (lf 1564827) (lf 102262634922028) (lf 1564827) (lf 1564827)) (node (lf 1026932878448541828) (lf 6272640657369000624136) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 112434676557187077582389300) (lf 1098986069003436100) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 1080971123422527516)) (node (node (lf 33538124898341) (lf 113255469662272) (lf 33538124898341) (lf 33538124898341)) (node (lf 63228026216531) (lf 6789140490831622602772) (lf 63228026216531) (lf 63228026216531)) (lf 2105591) (lf 927853686511222860)))) (node (node (node (node (lf 1204359) (lf 702640708586242064) (lf 1204359) (lf 1204359)) (node (lf 1966224) (lf 113257751429198) (lf 1966224) (lf 1966224)) (node (lf 2007237) (lf 7305712375291212873748) (lf 2007237) (lf 2007237)) (lf 3219847)) (node (node (lf 10537279621) (lf 918836583665713176) (lf 10537279621) (lf 10537279621)) (node (lf 93696104730989123407757334) (lf 990896932388569124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892515) (lf 7305793448880598712356) (lf 1892515) (lf 1892515)) (lf 3178821)) (node (node (lf 1946378251) (lf 138546786959400) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311925) (lf 1098989367538212938) (lf 68723839311925) (lf 68723839311925)) (node (lf 68727060930637) (lf 8117414170323392626744) (lf 68727060930637) (lf 68727060930637)) (lf 3408255)) (node (node (lf 1466531) (lf 138546787581996) (lf 1466531) (lf 1466531)) (node (lf 50033081294923) (lf 8560090965708674318344) (lf 50033081294923) (lf 50033081294923)) (lf 66528306077753) (lf 119857706909740))) (node (node (node (lf 10000343173) (lf 837748699823554576) (lf 10000343173) (lf 10000343173)) (node (lf 31339638579237) (lf 12818677855) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126020867820241050) (lf 8560136008302017871892) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3391773)) (node (node (lf 11745222795) (lf 1135020364117164056) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558553) (lf 105014501408806) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564517) (lf 1044925280752042020) (lf 7852564517) (lf 7852564517)) (lf 3277139)) (node (node (lf 85837127663781805736280084) (lf 112158239719464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551150198940) (lf 1099005860212703327) (lf 138551150198940) (lf 138551150198940)) (node (lf 16175194343) (lf 1044936275868319800) (lf 16175194343) (lf 16175194343)) (lf 1135014318145765392)) (node (node (lf 88859811120685952419553314) (lf 918833288083767348) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 59928551710789) (lf 8117414143935113560072) (lf 59928551710789) (lf 59928551710789)) (lf 16846119099) (lf 107214464008244))) (node (node (node (lf 11208351879) (lf 918820090991050776) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299813) (lf 105012488142856) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810637) (lf 8560280123490093989908) (lf 1810637) (lf 1810637)) (lf 3260711)) (node (node (lf 10134659219) (lf 918820090991181852) (lf 10134659219) (lf 10134659219)) (node (lf 12416630964) (lf 1098983324385181746) (lf 12416630964) (lf 12416630964)) (node (lf 16040911047) (lf 1044926380263669798) (lf 16040911047) (lf 16040911047)) (lf 3309923)) (node (node (lf 778273) (lf 98960341893164) (lf 778273) (lf 778273)) (node (lf 565315) (lf 6272631650169745866760) (lf 565315) (lf 565315)) (node (lf 8255348851) (lf 1044938474891575356) (lf 8255348851) (lf 8255348851)) (lf 89620666974236)) (node (node (lf 57728185999369) (lf 981884782378696758) (lf 57728185999369) (lf 57728185999369)) (node (lf 130855776895118) (lf 8117477194329896861704) (lf 130855776895118) (lf 130855776895118)) (lf 139104664395965) (lf 113260637044800))) (node (node (node (lf 9664798854) (lf 113254932512792) (lf 9664798854) (lf 9664798854)) (node (lf 103916265447573) (lf 105013293449236) (lf 103916265447573) (lf 103916265447573)) (node (lf 876645) (lf 7305676355290286866468) (lf 876645) (lf 876645)) (lf 3359031)) (node (node (lf 12147925139) (lf 85769960554524) (lf 12147925139) (lf 12147925139)) (node (lf 102816351084699) (lf 945863686705791044) (lf 102816351084699) (lf 102816351084699)) (node (lf 131957033582820) (lf 8117459198623085019178) (lf 131957033582820) (lf 131957033582820)) (lf 3342709)) (node (node (lf 2214830105) (lf 5771886636) (lf 2214830105) (lf 2214830105)) (node (lf 5839052807) (lf 8117315064743311228936) (lf 5839052807) (lf 5839052807)) (node (lf 13724936103172250566708) (lf 945864780647383110) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 10939105320)) (node (node (lf 1351112876580225060) (lf 119852807929920) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 12470512451469747699730) (lf 9002749779680795328532) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2056431) (lf 112163273244748))))) (node (node (node (node (node (lf 548869) (lf 1135020368882270286) (lf 548869) (lf 548869)) (node (lf 11142328850567594852366) (lf 927853679196356684) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 6567806583544469602324) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2105473)) (node (node (lf 5033517067) (lf 918829986595848216) (lf 5033517067) (lf 5033517067)) (node (lf 103915996881045) (lf 860280998322323492) (lf 103915996881045) (lf 103915996881045)) (node (lf 942187) (lf 8560090981101837107236) (lf 942187) (lf 942187)) (lf 3473723)) (node (node (lf 1677910035) (lf 981870486714236956) (lf 1677910035) (lf 1677910035)) (node (lf 9224227824150619963546) (lf 107764958199876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315742795) (lf 990885383758381098) (lf 7315742795) (lf 7315742795)) (lf 3506553)) (node (node (lf 4362346513) (lf 927853678659469356) (lf 4362346513) (lf 4362346513)) (node (lf 581701) (lf 7231889363602151653384) (lf 581701) (lf 581701)) (node (lf 1135041812513980596) (lf 8560280153176907939914) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 131952334995496))) (node (node (node (lf 1597579) (lf 6862891436130552741904) (lf 1597579) (lf 1597579)) (node (lf 92487031319405306755432466) (lf 1080983764853276758) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1098999269451923604) (lf 7305739396888977145876) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3326211)) (node (node (lf 112159850840196) (lf 131948912050200) (lf 112159850840196) (lf 112159850840196)) (node (lf 135802102669479) (lf 860280998456541222) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990819) (lf 9002893903664964468772) (lf 1990819) (lf 1990819)) (lf 3162443)) (node (node (lf 10537361547) (lf 837769590141796392) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810925) (lf 115461539594322) (lf 68723570810925) (lf 68723570810925)) (node (lf 110016824881924623630630956) (lf 8117450199120411656248) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 734172510832263184)) (node (node (lf 88255274414894044026257412) (lf 1135002771931004974) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99740291233316286277107722) (lf 7305739390291907379208) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 2056315) (lf 138546786959395))) (node (node (node (lf 1613957) (lf 79172890787856) (lf 1613957) (lf 1613957)) (node (lf 64325524299827) (lf 860278797419986952) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398229021) (lf 8560172037099036901396) (lf 51133398229021) (lf 51133398229021)) (lf 3359007)) (node (node (lf 1187857) (lf 1135039055815114776) (lf 1187857) (lf 1187857)) (node (lf 35737953542185) (lf 945860936517435434) (lf 35737953542185) (lf 35737953542185)) (node (lf 16443547845) (lf 765703203366191142) (lf 16443547845) (lf 16443547845)) (lf 3490135)) (node (node (lf 14832345243) (lf 8053768232) (lf 14832345243) (lf 14832345243)) (node (lf 516151) (lf 6567707497755597504520) (lf 516151) (lf 516151)) (node (lf 16040714415) (lf 8117450201319434911804) (lf 16040714415) (lf 16040714415)) (lf 95668450738200)) (node (node (lf 1035923583015338118) (lf 981883682867068980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59929625468997) (lf 7453367386077380771848) (lf 59929625468997) (lf 59929625468997)) (lf 68727329366109) (lf 102265520652346))) (node (node (node (lf 1122313) (lf 98959536488472) (lf 1122313) (lf 1122313)) (node (lf 103916265447603) (lf 860278798225293332) (lf 103916265447603) (lf 103916265447603)) (node (lf 16980353181) (lf 1098959680724369428) (lf 16980353181) (lf 16980353181)) (lf 3457325)) (node (node (lf 12013756563) (lf 810733699129049116) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 105015709368376) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908841) (lf 8117414162626811232298) (lf 1908841) (lf 1908841)) (lf 3260781)) (node (node (lf 86441664369572614215221262) (lf 100059853537324) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 7305649318299359805448) (lf 1630403) (lf 1630403)) (node (lf 16846332147) (lf 9002902928456405270596) (lf 16846332147) (lf 16846332147)) (lf 89620667170844)) (node (node (lf 90068884532266470469812234) (lf 1135009369000771642) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302231057) (lf 945830695786921992) (lf 5302231057) (lf 5302231057)) (lf 1153060609204125884) (lf 131952334995520)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080983770423492698) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419407) (lf 1135019264605601868) (lf 11745419407) (lf 11745419407)) (node (lf 1728661) (lf 7305676346494193844244) (lf 1728661) (lf 1728661)) (lf 8658034801)) (node (node (lf 1663115) (lf 837769590141796376) (lf 1663115) (lf 1663115)) (node (lf 9002857885867424759956) (lf 882810541331480612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1925349) (lf 828752498637864996) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 12282159239) (lf 98959536521256) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 909835982755938374) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040943787) (lf 8560172053591711318066) (lf 16040943787) (lf 16040943787)) (lf 3375485)) (node (node (lf 303139) (lf 1135019264605519916) (lf 303139) (lf 303139)) (node (lf 581641) (lf 8117333079141820743688) (lf 581641) (lf 581641)) (node (lf 8121147479) (lf 1099005860212736104) (lf 8121147479) (lf 8121147479)) (lf 102265520603180))) (node (node (node (lf 1409359877) (lf 79167790317584) (lf 1409359877) (lf 1409359877)) (node (lf 6863008549520194945170) (lf 1135039055815114838) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357895706) (lf 8560117993903508357140) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277077)) (node (node (lf 3154255887) (lf 112155958018072) (lf 3154255887) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 882810541465698342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852597349) (lf 8560181053094384680996) (lf 7852597349) (lf 7852597349)) (lf 3342667)) (node (node (lf 14698111123) (lf 112155286831144) (lf 14698111123) (lf 14698111123)) (node (lf 103916399665309) (lf 1044956066809110620) (lf 103916399665309) (lf 103916399665309)) (node (lf 110016824881924623227781164) (lf 8117477220718175928376) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 918823943845543952)) (node (node (lf 1026919682161262724) (lf 837768491032854580) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058123378647646346) (lf 8560117987306438590472) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16980599027) (lf 95668450885678))) (node (node (node (lf 4764803079) (lf 1080943082923016208) (lf 4764803079) (lf 4764803079)) (node (lf 33538930286629) (lf 846751503112175624) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810651) (lf 8117459186528457113620) (lf 1810651) (lf 1810651)) (lf 3178789)) (node (node (lf 1187977) (lf 918820090991149084) (lf 1187977) (lf 1187977)) (node (lf 66524279119913) (lf 860288695843356722) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047274567) (lf 828753598149492774) (lf 7047274567) (lf 7047274567)) (lf 3277149)) (node (node (lf 12684861589) (lf 138546787581992) (lf 12684861589) (lf 12684861589)) (node (lf 1564847) (lf 7305577260705321746440) (lf 1564847) (lf 1564847)) (node (lf 8657969261) (lf 891816087560699964) (lf 8657969261) (lf 8657969261)) (lf 112163272884248)) (node (node (lf 57727112241189) (lf 837769590544482358) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960038027460) (lf 9002893888271801679880) (lf 120960038027460) (lf 120960038027460)) (lf 114852675792889672658419772) (lf 981886984287633466))) (node (node (node (lf 2751602697) (lf 131948911853592) (lf 2751602697) (lf 2751602697)) (node (lf 103915996995749) (lf 860290892853379092) (lf 103915996995749) (lf 103915996995749)) (node (lf 778331) (lf 7231871364596804927524) (lf 778331) (lf 778331)) (lf 3162419)) (node (node (lf 1220629) (lf 8855256896282189807644) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 945860937725395004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8121098345) (lf 7453367404769078444074) (lf 8121098345) (lf 8121098345)) (lf 3482023)) (node (node (lf 1564833) (lf 1135007169977434156) (lf 1564833) (lf 1564833)) (node (lf 6778626117) (lf 8560027915313891016712) (lf 6778626117) (lf 6778626117)) (node (lf 16309182643) (lf 990899677409542212) (lf 16309182643) (lf 16309182643)) (lf 927848736091652124)) (node (node (lf 1053937981793255562) (lf 1080976068271767616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 630801) (lf 1044909887589253128) (lf 630801) (lf 630801)) (lf 909407) (lf 138546787147840)))) (node (node (node (node (lf 1335429) (lf 1135039058432458864) (lf 1335429) (lf 1335429)) (node (lf 1425552) (lf 1135019264605880396) (lf 1425552) (lf 1425552)) (node (lf 1810629) (lf 8560054943508725055508) (lf 1810629) (lf 1810629)) (lf 2105597)) (node (node (lf 10537279627) (lf 100063611633688) (lf 10537279627) (lf 10537279627)) (node (lf 1499191) (lf 909832139095752740) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 8560136017098110894116) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 10330428900450345598996) (lf 5771722792) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860061) (lf 108858899685446) (lf 68723570860061) (lf 68723570860061)) (node (lf 1126030764498567338) (lf 8560235103986494619698) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3539325)) (node (node (lf 1351843) (lf 138546787303468) (lf 1351843) (lf 1351843)) (node (lf 7046995977) (lf 6789203534629336137736) (lf 7046995977) (lf 7046995977)) (lf 16577781943) (lf 112161125400620))) (node (node (node (lf 4630683653) (lf 810727101253910544) (lf 4630683653) (lf 4630683653)) (node (lf 8929061901273685835922) (lf 105014501302310) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 7305757411287486660628) (lf 138003407855819) (lf 138003407855819)) (lf 3424537)) (node (node (lf 9731956871) (lf 1135019264605519896) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 945860936248999974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693637) (lf 909817291930681380) (lf 7315693637) (lf 7315693637)) (lf 3162451)) (node (node (lf 1286173) (lf 138546787123240) (lf 1286173) (lf 1286173)) (node (lf 103916332548252) (lf 127556167499880) (lf 103916332548252) (lf 103916332548252)) (node (lf 7449927727) (lf 8560280143281303289912) (lf 7449927727) (lf 7449927727)) (lf 107212048089104)) (node (node (lf 30239724199943) (lf 98964100087860) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241755211) (lf 7305757404690416893960) (lf 6241755211) (lf 6241755211)) (lf 16846315739) (lf 95668451344430))) (node (node (node (lf 10134560903) (lf 85764859985944) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864357) (lf 945830694914506760) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832853197) (lf 8560199058696801173524) (lf 14832853197) (lf 14832853197)) (lf 3326245)) (node (node (lf 5570207763) (lf 819740897712635932) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023577) (lf 945860937054306354) (lf 66524816023577) (lf 66524816023577)) (node (lf 16577798375) (lf 882796793678037030) (lf 16577798375) (lf 16577798375)) (lf 3162467)) (node (node (lf 270363) (lf 918829986595848236) (lf 270363) (lf 270363)) (node (lf 11806492703664705601568) (lf 666607518889443336) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 140753663541480) (lf 8560235109484052758588) (lf 140753663541480) (lf 140753663541480)) (lf 119859854393368)) (node (node (lf 31338833158153) (lf 100063611715638) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813078204559) (lf 8560181037701221892104) (lf 113813078204559) (lf 113813078204559)) (lf 139105067049149) (lf 1135009371618508858))) (node (node (node (lf 79174032212100) (lf 100059182366744) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702322573477) (lf 990896931314827284) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810593) (lf 6789167521225479897124) (lf 1810593) (lf 1810593)) (lf 3309875)) (node (node (lf 10182836931262867980292) (lf 9297996768450533867548) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399583387) (lf 1098983325056270396) (lf 103916399583387) (lf 103916399583387)) (node (lf 108807751488355205487820840) (lf 882798992701292586) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3228021)) (node (node (lf 1237135) (lf 1135009369000722476) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 6789149491433807593480) (lf 1630279) (lf 1630279)) (node (lf 13724936103172250681396) (lf 8117477228414757322822) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 107212853674012)) (node (node (lf 59926403964965) (lf 1080977167783411776) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033618214931) (lf 6936714443421567451156) (lf 50033618214931) (lf 50033618214931)) (lf 2105583) (lf 112163272966220)))) (node (node (node (node (lf 1335431) (lf 79169132363792) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 1135020364117229646) (lf 1466419) (lf 1466419)) (node (lf 1613973) (lf 7453286327881157722132) (lf 1613973) (lf 1613973)) (lf 3252619)) (node (node (lf 13758505093) (lf 102262634922008) (lf 13758505093) (lf 13758505093)) (node (lf 101717107957927) (lf 990882084351082532) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990891) (lf 7453367401470543560740) (lf 1990891) (lf 1990891)) (lf 3227973)) (node (node (lf 3959660571) (lf 837768490630152232) (lf 3959660571) (lf 3959660571)) (node (lf 35738221912093) (lf 990907379560972370) (lf 35738221912093) (lf 35738221912093)) (node (lf 68727060930605) (lf 8560136028093227171896) (lf 68727060930605) (lf 68727060930605)) (lf 3441023)) (node (node (lf 1351717) (lf 6715425586424339398702) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 801715507710803976) (lf 58829979623499) (lf 58829979623499)) (lf 13872528070710259515496) (lf 131952334995500))) (node (node (node (lf 11074084997) (lf 837748701299949584) (lf 11074084997) (lf 11074084997)) (node (lf 31339638579221) (lf 860268901815189512) (lf 31339638579221) (lf 31339638579221)) (node (lf 1126020867820175514) (lf 846758101054357524) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3440925)) (node (node (lf 13892706443) (lf 119852807929880) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023607) (lf 1098983323579875366) (lf 66524816023607) (lf 66524816023607)) (node (lf 6778560549) (lf 9003056033251550101540) (lf 6778560549) (lf 6778560549)) (lf 3293523)) (node (node (lf 10478164998020239958042) (lf 1135019264605519912) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 138551150149788) (lf 134153237332076) (lf 138551150149788) (lf 138551150149788)) (node (lf 16175194319) (lf 9003056044246666379320) (lf 16175194319) (lf 16175194319)) (lf 89620666875928)) (node (node (lf 88859811084653856798556166) (lf 9298077846437966217268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625469003) (lf 8560136001704948105224) (lf 59929625469003) (lf 59929625469003)) (lf 9298289549712696230074) (lf 1135014320561684532))) (node (node (node (lf 13355835527) (lf 1080949679992307736) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299797) (lf 74774039224328) (lf 64325524299797) (lf 64325524299797)) (node (lf 2072797) (lf 990873289130475540) (lf 2072797) (lf 2072797)) (lf 3162411)) (node (node (lf 10403094675) (lf 85767678689308) (lf 10403094675) (lf 10403094675)) (node (lf 12416630964) (lf 860290895269298232) (lf 12416630964) (lf 12416630964)) (node (lf 16040911015) (lf 6936804527508742930474) (lf 16040911015) (lf 16040911015)) (lf 3342691)) (node (node (lf 221207) (lf 918833285130780716) (lf 221207) (lf 221207)) (node (lf 581699) (lf 6567779555349635563528) (lf 581699) (lf 581699)) (node (lf 7852679251) (lf 9003056046445689634876) (lf 7852679251) (lf 7852679251)) (lf 89620667007004)) (node (node (lf 1400875) (lf 1080963974181027894) (lf 1400875) (lf 1400875)) (node (lf 130855776862350) (lf 909801898767892488) (lf 130855776862350) (lf 130855776862350)) (lf 1153060609606975708) (lf 113262784528448))) (node (node (node (lf 9664798852) (lf 119852807585816) (lf 9664798852) (lf 9664798852)) (node (lf 134702859493557) (lf 81371108990996) (lf 134702859493557) (lf 134702859493557)) (node (lf 942181) (lf 7453250307880231714852) (lf 942181) (lf 942181)) (lf 3424567)) (node (node (lf 12147990677) (lf 1134992876326354972) (lf 12147990677) (lf 12147990677)) (node (lf 138001260109995) (lf 945863680263340100) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638249700) (lf 8560181056392919564330) (lf 15638249700) (lf 15638249700)) (lf 3252619)) (node (node (lf 2214830097) (lf 119852807749676) (lf 2214830097) (lf 2214830097)) (node (lf 126457663250626) (lf 8560036922513145774088) (lf 126457663250626) (lf 126457663250626)) (node (lf 16980549875) (lf 990900776921169990) (lf 16980549875) (lf 16980549875)) (lf 102265520603176)) (node (node (lf 1351139265865949226) (lf 131948912230464) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12470512453668770955282) (lf 6789149498030877360148) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2056383) (lf 1135019267223158860))))) (node (node (node (node (node (lf 155655) (lf 119859854393430) (lf 155655) (lf 155655)) (node (lf 11745452199) (lf 981896874993303628) (lf 11745452199) (lf 11745452199)) (node (lf 1810643) (lf 6789167512429386874900) (lf 1810643) (lf 1810643)) (lf 8658067577)) (node (node (lf 1171595) (lf 98960341893144) (lf 1171595) (lf 1171595)) (node (lf 134702859460773) (lf 860285396368900132) (lf 134702859460773) (lf 134702859460773)) (node (lf 876611) (lf 6936804524210208047140) (lf 876611) (lf 876611)) (lf 3506491)) (node (node (lf 3691192343) (lf 1080949679992782876) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 107759388057668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742763) (lf 1044928579286925354) (lf 7315742763) (lf 7315742763)) (lf 3539321)) (node (node (lf 10805813393) (lf 112155958018092) (lf 10805813393) (lf 10805813393)) (node (lf 7047012421) (lf 7305676339897124077576) (lf 7047012421) (lf 7047012421)) (node (lf 2023543) (lf 990902975944425546) (lf 2023543) (lf 2023543)) (lf 138549404860456))) (node (node (node (lf 1597587) (lf 702640711002193936) (lf 1597587) (lf 1597587)) (node (lf 92487031319406406267060242) (lf 119854821228630) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12618104422856248573974) (lf 7453313349478921994260) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3293449)) (node (node (lf 112160656195722) (lf 8053587992) (lf 112160656195722) (lf 112160656195722)) (node (lf 135802102669463) (lf 860285396503117862) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929278100447367282850) (lf 7453376408669798318116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195211)) (node (node (lf 12550643867) (lf 100059853537320) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810909) (lf 115455969452114) (lf 68723570810909) (lf 68723570810909)) (node (lf 110016382146554406048989228) (lf 8560172056890246201400) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 878287698908119056)) (node (node (lf 98967120789636) (lf 6863008549512073887796) (lf 98967120789636) (lf 98967120789636)) (node (lf 120410416455883) (lf 7453313342881852227592) (lf 120410416455883) (lf 120410416455883)) (lf 8389615707) (lf 138549404860460))) (node (node (node (lf 11074183301) (lf 1134986279256588304) (lf 11074183301) (lf 11074183301)) (node (lf 29140480991253) (lf 860280996443275272) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718605853) (lf 882786898073387028) (lf 68725718605853) (lf 68725718605853)) (lf 3408159)) (node (node (lf 1224996691971784712) (lf 138546787581976) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953542169) (lf 990896932791222314) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443547813) (lf 6936804525309719674918) (lf 16443547813) (lf 16443547813)) (lf 3490139)) (node (node (lf 10805813397) (lf 119854821228584) (lf 10805813397) (lf 10805813397)) (node (lf 516143) (lf 6789068426640514777096) (lf 516143) (lf 516143)) (node (lf 1974385) (lf 8560172059089269456956) (lf 1974385) (lf 1974385)) (lf 107214463729688)) (node (node (lf 1035927981061849222) (lf 1080962874669400116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980293) (lf 8117450172732132589576) (lf 13758980293) (lf 13758980293)) (lf 68727329366077) (lf 107214866481210))) (node (node (node (lf 1677795335) (lf 100059182333976) (lf 1677795335) (lf 1677795335)) (node (lf 101716973740197) (lf 860280997248581652) (lf 101716973740197) (lf 101716973740197)) (node (lf 16980353229) (lf 6272640672762163413028) (lf 16980353229) (lf 16980353229)) (lf 3359023)) (node (node (lf 14161240211) (lf 810733702887145500) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 1098983324787834936) (lf 32439015923739) (lf 32439015923739)) (node (lf 66528037642343) (lf 8560136020396645777450) (lf 66528037642343) (lf 66528037642343)) (lf 3309933)) (node (node (lf 1319067) (lf 918834384642424876) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 7453223270889304653832) (lf 1663171) (lf 1663171)) (node (lf 16443662515) (lf 8560199085085080240196) (lf 16443662515) (lf 16443662515)) (lf 107212853215260)) (node (node (lf 129205167055019) (lf 9298077849736501100602) (lf 129205167055019) (lf 129205167055019)) (node (lf 925775) (lf 8560280116893024223240) (lf 925775) (lf 925775)) (lf 1056863) (lf 131954482479168)))) (node (node (node (node (lf 1106053) (lf 119859854639194) (lf 1106053) (lf 1106053)) (node (lf 16040452263) (lf 8855419052257054507084) (lf 16040452263) (lf 16040452263)) (node (lf 14832787605) (lf 7453250299084138692628) (lf 14832787605) (lf 14832787605)) (lf 8658034753)) (node (node (lf 11476787339) (lf 100059853537304) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 882795693293994020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1990885) (lf 9002839860469435924516) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 100065692762246) (lf 102258474057768) (lf 100065692762246) (lf 100065692762246)) (node (lf 68723839311931) (lf 945864779774967878) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846250187) (lf 882803390747803698) (lf 16846250187) (lf 16846250187)) (lf 3391869)) (node (node (lf 319523) (lf 113255469662252) (lf 319523) (lf 319523)) (node (lf 7047012361) (lf 8560054936911655288840) (lf 7047012361) (lf 7047012361)) (lf 8121147447) (lf 10939269164))) (node (node (node (lf 2483101701) (lf 79169132494864) (lf 2483101701) (lf 2483101701)) (node (lf 8929061901273753084066) (lf 1135039055815180400) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439179) (lf 828743702544842772) (lf 121510733439179) (lf 121510733439179)) (lf 3293461)) (node (node (lf 3154239499) (lf 981896874993221656) (lf 3154239499) (lf 3154239499)) (node (lf 9076653869361651925158) (lf 882796792805621798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258181) (lf 891802893421166628) (lf 7047258181) (lf 7047258181)) (lf 3178833)) (node (node (lf 12550627467) (lf 113254932676648) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021045) (lf 120953527591004) (lf 139100906021045) (lf 139100906021045)) (node (lf 1957999) (lf 909828287046959160) (lf 1957999) (lf 1957999)) (lf 918841536031588368)) (node (node (lf 1026919682161262724) (lf 837768494790950964) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058124478159274122) (lf 828737105475076104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980599019) (lf 107214061174830))) (node (node (node (lf 2617368583) (lf 79172890968080) (lf 2617368583) (lf 2617368583)) (node (lf 33538930286613) (lf 882810539452432392) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832853197) (lf 891794097328144404) (lf 14832853197) (lf 14832853197)) (lf 3227941)) (node (node (lf 1319057) (lf 85769960357916) (lf 1319057) (lf 1319057)) (node (lf 66524279119897) (lf 860290894866645042) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047274535) (lf 8560136018197622521894) (lf 7047274535) (lf 7047274535)) (lf 3293533)) (node (node (lf 14832345237) (lf 819750793317302316) (lf 14832345237) (lf 14832345237)) (node (lf 11806208975238779568160) (lf 7453151213295266594824) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13577380161132323242088) (lf 8117477222917199183932) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 113262784528408)) (node (node (lf 31338833174537) (lf 837769594302578742) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214727) (lf 7453376393276635529224) (lf 5302214727) (lf 5302214727)) (lf 114852675792889672658288700) (lf 981891933633462330))) (node (node (node (lf 2751668233) (lf 8053391384) (lf 2751668233) (lf 2751668233)) (node (lf 103915996995733) (lf 882810540257738772) (lf 103915996995733) (lf 103915996995733)) (node (lf 778327) (lf 8117315080136474017828) (lf 778327) (lf 778327)) (lf 3195187)) (node (node (lf 15944596496403) (lf 819740902141902876) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916399648939) (lf 990896933999181884) (lf 103916399648939) (lf 103916399648939)) (node (lf 66528037642281) (lf 7748515309948968140842) (lf 66528037642281) (lf 66528037642281)) (lf 3539313)) (node (node (lf 1269911) (lf 102258876825644) (lf 1269911) (lf 1269911)) (node (lf 11953940561512599404548) (lf 738665112927502344) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2007157) (lf 1044942872938086468) (lf 2007157) (lf 2007157)) (lf 981874339434151964)) (node (node (lf 1053944578863022218) (lf 112158239719488) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 925713) (lf 9003056017858387312648) (lf 925713) (lf 925713)) (lf 115457138689183988937637950) (lf 138551552344128)))) (node (node (node (node (lf 1597573) (lf 1135039060579942512) (lf 1597573) (lf 1597573)) (node (lf 1966254) (lf 981897974504931406) (lf 1966254) (lf 1966254)) (node (lf 2007261) (lf 9002776801278559600660) (lf 2007261) (lf 2007261)) (lf 2105585)) (node (node (lf 13758505099) (lf 1135007169977434136) (lf 13758505099) (lf 13758505099)) (node (lf 31339772796967) (lf 945860936114782244) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 846766897147379748) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 10330428900450345598984) (lf 131948911886376) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738221977645) (lf 1098987168514957382) (lf 35738221977645) (lf 35738221977645)) (node (lf 62129722712141) (lf 9003056040948131495986) (lf 62129722712141) (lf 62129722712141)) (lf 3359103)) (node (node (lf 1368227) (lf 131949449314348) (lf 1368227) (lf 1368227)) (node (lf 860169) (lf 6936777487219280986120) (lf 860169) (lf 860169)) (lf 135805928259766) (lf 10939449388))) (node (node (node (lf 4630814725) (lf 810727105817378832) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 105015709261880) (lf 1482805) (lf 1482805)) (node (lf 138003407790235) (lf 7453331363877431509012) (lf 138003407790235) (lf 138003407790235)) (lf 3490073)) (node (node (lf 11745239183) (lf 113255469662232) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 990896932522786854) (lf 1515577) (lf 1515577)) (node (lf 7315693605) (lf 8560280132286187012132) (lf 7315693605) (lf 7315693605)) (lf 3195219)) (node (node (lf 51131384569877) (lf 927853678659469352) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551150198964) (lf 127550597431391) (lf 138551150198964) (lf 138551150198964)) (node (lf 7449731119) (lf 990893080339775544) (lf 7449731119) (lf 7449731119)) (lf 981891930814890000)) (node (node (lf 56628540203047) (lf 1135006070465888308) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315497035) (lf 7453331357280361742344) (lf 7315497035) (lf 7315497035)) (lf 16846315707) (lf 837768497676632116))) (node (node (node (lf 11208302727) (lf 819740897712504856) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864341) (lf 990866691188293640) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832853149) (lf 909808495837659156) (lf 14832853149) (lf 14832853149)) (lf 3162407)) (node (node (lf 3422740499) (lf 837755296490553372) (lf 3422740499) (lf 3422740499)) (node (lf 66524279021593) (lf 990896933328093234) (lf 66524279021593) (lf 66524279021593)) (node (lf 15638257863) (lf 891803992932794406) (lf 15638257863) (lf 15638257863)) (lf 3228003)) (node (node (lf 270359) (lf 819754091852234796) (lf 270359) (lf 270359)) (node (lf 11806492703664705568800) (lf 9002677715489687502856) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990771) (lf 8560280145480326545468) (lf 1990771) (lf 1990771)) (lf 13087211544)) (node (node (lf 57728185999397) (lf 1135007169977516086) (lf 57728185999397) (lf 57728185999397)) (node (lf 130855776895174) (lf 891787500258377736) (lf 130855776895174) (lf 130855776895174)) (lf 141304224719069) (lf 112161125400640))) (node (node (node (lf 79174032212100) (lf 4295327768) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702322573461) (lf 990873288258060308) (lf 134702322573461) (lf 134702322573461)) (node (lf 17181671584) (lf 6936741473815424745508) (lf 17181671584) (lf 17181671584)) (lf 3326259)) (node (node (lf 10182836931263069331460) (lf 918820090991345692) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138001394393259) (lf 891820484734795844) (lf 138001394393259) (lf 138001394393259)) (node (lf 131957033582820) (lf 7453376411968333201450) (lf 131957033582820) (lf 131957033582820)) (lf 3277173)) (node (node (lf 855771900466610318) (lf 112155286831148) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5839118407) (lf 6936723444023752441864) (lf 5839118407) (lf 5839118407)) (node (lf 13724918087124272316468) (lf 909835983628353606) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 1134996726765027356)) (node (node (lf 59927477723179) (lf 113257751363648) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512453668972421186) (lf 7305649324896429572116) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2105535) (lf 1080976071694614604)))) (node (node (node (node (lf 1597575) (lf 918813493921251344) (lf 1597575) (lf 1597575)) (node (lf 63225878470707) (lf 8855419053356566134862) (lf 63225878470707) (lf 63225878470707)) (node (lf 2007189) (lf 8560090972305744085012) (lf 2007189) (lf 2007189)) (lf 3260675)) (node (node (lf 13758603409) (lf 112155286831128) (lf 13758603409) (lf 13758603409)) (node (lf 101717107957911) (lf 105014367191076) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925315) (lf 8117450188125295378468) (lf 1925315) (lf 1925315)) (lf 3260741)) (node (node (lf 6107144219) (lf 98960341893160) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311917) (lf 990907373118521426) (lf 68723839311917) (lf 68723839311917)) (node (lf 62129722466349) (lf 846777892263657528) (lf 62129722466349) (lf 62129722466349)) (lf 3506559)) (node (node (lf 88255274414894044227608610) (lf 6862999539014284247086) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 50032947060747) (lf 9002812823478508863496) (lf 50032947060747) (lf 50032947060747)) (lf 113643749955258445950943288) (lf 131954482479148))) (node (node (node (lf 13221568645) (lf 9297996761853464100880) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864371) (lf 666607518017028104) (lf 64325255864371) (lf 64325255864371)) (node (lf 1126020317460381850) (lf 9002857866071852417044) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3473693)) (node (node (lf 11745222791) (lf 131948912230424) (lf 11745222791) (lf 11745222791)) (node (lf 31339772715033) (lf 860285396771553322) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443580645) (lf 1098968476817391652) (lf 16443580645) (lf 16443580645)) (lf 3342675)) (node (node (lf 10478164998020038606868) (lf 1080977167783411752) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 134148204101727) (lf 1564735) (lf 1564735)) (node (lf 16175194287) (lf 1098979471933669432) (lf 16175194287) (lf 16175194287)) (lf 107212852920344)) (node (node (lf 100617059360903) (lf 927840487338524724) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241755205) (lf 846751503984590856) (lf 6241755205) (lf 6241755205)) (lf 2072701) (lf 100066497396790))) (node (node (node (lf 11208417415) (lf 85769960259608) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 1098983321566609416) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810589) (lf 9003001981259928535060) (lf 1810589) (lf 1810589)) (lf 3244331)) (node (node (lf 12013707411) (lf 85769960390684) (lf 12013707411) (lf 12013707411)) (node (lf 1515702) (lf 882810542673657912) (lf 1515702) (lf 1515702)) (node (lf 16577781959) (lf 8560118005998136262698) (lf 16577781959) (lf 16577781959)) (lf 3211625)) (node (node (lf 221199) (lf 1080962874132037676) (lf 221199) (lf 221199)) (node (lf 614467) (lf 6789140484234552836104) (lf 614467) (lf 614467)) (node (lf 7852679219) (lf 7453376426261984362564) (lf 7852679219) (lf 7852679219)) (lf 878300893853155356)) (node (node (lf 32438747504683) (lf 1135007169977974838) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071970524325265550) (lf 9002920909869565952008) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1153060609606975676) (lf 13086933056))) (node (node (node (lf 1138699) (lf 131948911886360) (lf 1138699) (lf 1138699)) (node (lf 101716973625493) (lf 1098983322371915796) (lf 101716973625493) (lf 101716973625493)) (node (lf 827459) (lf 8117333094534983532580) (lf 827459) (lf 827459)) (lf 3506487)) (node (node (lf 12147925125) (lf 918820091662532636) (lf 12147925125) (lf 12147925125)) (node (lf 7010609527555859234970) (lf 990899676537126980) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16108036326) (lf 891806191956049962) (lf 16108036326) (lf 16108036326)) (lf 3375481)) (node (node (lf 4362346525) (lf 131948912050220) (lf 4362346525) (lf 4362346525)) (node (lf 113263053914246) (lf 747672312182259720) (lf 113263053914246) (lf 113263053914246)) (node (lf 16980549861) (lf 1044943972449714246) (lf 16980549861) (lf 16980549861)) (lf 10939269160)) (node (node (lf 1351139265865949220) (lf 131949449314368) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 102158438020456222074355730) (lf 6936723450620822208532) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2023663) (lf 1135019269370642508))))))
set_option maxRecDepth 524288 in
private def p18763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36a6168834e9993062423b4c898c6e1a5244ac05300ed219e26b84fc8e431aec34f46fd813e20da330c53d1b2a1bf41ed40738cc2192202ac03900e5014e029805502ed1c7e30f86448e3b14740ff471b8a7a0f7238cc53d0aa91bf64e283990b4e1bf206ec04101b91c5e0208dc68e23064c664470f8966373a385c4bb1b8116be2d78de28e13219c44a4703868232221b7c35b06dd1bf62368dea8ddb00cc6dc46d3831a3772368c0391b851b1e01a8dde8d3306646d44221832608821abc34106ad08161a3820483c706440f141e58322079214dc345053506ee0c781ba837b063c0de41b9831e06e21d1c35f0745068e0c681a2833f06340cf41a5831a0692113c193044d08960c9822486a70d041a9435186820d421a7c341069d0fee1b083fa87ef0d841fb43ff86c20ffa1fcc36107f110b6236842c8c4b1a6431246978d321a5a0b2c6d302c9190636986408d171b4c36346298da618a231bc6d30c6d0036345800c8cab1a2c32a46778d1619da30fc6d10c3d1b3e36886ce8d671b4435946bd8da21af2335c6ed0cd5199637686648cf31c0c33c46c38e061b0a37bc7110e1d1a0e38886828cc71c4433146d78e321b5a311c7190c451b0638c86c08d031c64340467b8e3219ea375c6eb0ded1b3637586cc8d971bf436546a98dfa1aa2358c70b0d61192e384864a86871c241a146b58e121ad22f7c7210bdd1b7638d85ee8db71c7c2f746d98e3a17ba36bc7170bdd122636c84888dab1b5c244464b8daa1222324c6dd0911191636d848882cb19240b246258c960592311c64502c90036312800c8c3f188c00646198c3e00321a1c61900190bae1a182ea85db0d0c176442788de109a1d2c35f07490e861af83a087fb0d841fe4e05869238126f8c4c11be1199e2718666834f06540d34dfd8a1237f22dac3670b6936f61ad8dbc835306540d44ded86ce37b26d9c3631b6508461a6821083d306640f441ed833207b20f5c19903d50dce1b18372875f0d9c1d742af86960aba159c34b05650ad61a582b4860f0d24183430186920c0217fc34905fd071e0cb81c683df06640f7422d833608b2118c19b046110161b4840487070d941c142ad86960ab2158c34b056108d60cd8234845f066c1174233833608ca0f8c19903e10e061b2838086fb0d941be437f86ca0dfa1d5c36707550eb61b383ac9b2b14f46ca4dff833237fa145c4c7051506b60ca81ac8a53065c29446358e0618d20e2c4e30389191e32381648d8b1b4c362467d8e0619f205fc62f0df102ee05f80bb0051249e16882b910ad223e0bf830d023a04ea321c6990c8514ee26c84fc8a7314ec29c84a68e031c0c3804867911e249c43482bd10cd249e16a82c3124d223e16b82c105a6223a703c4d909f106ae26481aa925317cc2fc85dc912b24a444a49739c0e2604186897293ab010403e430386920c0a330c68b0cc124a64ea82d1057624a24eac933057e275244ac89510de0ae44534e0989c2137430142238326088a703c311063a278a702c5b30605378e3098de28c4f1b443134e03807601e2700c36509ae0e020e1c19709b2070a182c349060937fe289809303dd37f60c8808503c906be0ca81ae86df12d41b746a18da21a820d6c4c9009206b2317c6d10c5d37ee2a985510c05069e02181a6835f010c0d74df98d4618c63458630835701240d54df7892a125c2de4d9789c6365a6fac0b907b532263058352851706541458c889bb712cc0178dda9be712cc2e3852a9be3130c6514cc98abe034c2bc8da7044919b6384866c9913011c0d64c6d991207540e78c6c991333240e58c88994b329425d84b71ae5329665184b3194907160cb8063041e0712333c29d1b2d18ee38c86668b5b1c4431d40ab8b5e16b425340a7814e00440554def832e07126f6c08d0755365e0cb8d969bd7047c2164c7f818631fa2dac08d075910062da8401087537a62618de7808606aa6f2c3490b72378e29c86029bc30d242dd86029ba312246e8852a9bbf092c06980f49bbb12c40d14ddb831a096c0fc81a49bb316cc3014dd78c2617726eac6e30c9d374e2d885dc8c671b0438c86329ba31b8438486d49b9f17142bc4dcd8a0a149a6e5c039019a02926e4c35b06dd371e0508141028e05da6e2c69d0dc71bf43714dc38292032c0504dc184b636fe2e385788c43188437b85789b7b12e401a836e9b77035407a4db98976097c0d24db786c2157406a83fc9b6b03d4328862d8dd618b26d9c04506e536c6084858d1b5f045c2d18dad8c6e1b4c382452d8b6210ea0d4c4c3035101f604580a080f701f4007807a8a531364151805f038d11ee296847b0a5136ae28283bd0a5536a6045820703d90376080802101b6033c05040db81ba036c0bb4da78cda1c243784c7f8a8a0f6a2f2c1f718fd178e2f185f10bc9368603080289b27066c13b8d928cbb368432e46a58e121a9263ec5070a0a31f2676c7090cb91b7e283850519d91aee31086ba8c37186c36f46738c4219ca6d2c6a90dfa1ae2337c4c30355196632c870b0cdd368e3528da18e121b820d5c1950355195e38486568c3b1b8c30e86f50af1367e338865f8dfa197a6cec195035d366e086810b00513666094843a9b2f018c0e34d95874e0f6a1aac34106a9364e06f8567046106860c681a09b2317dc2f881270605363e16382c90ead) (ReplayFast.packedGroup 6 0x27944eb89a501ce0474083867f02ca02c4057861e882315b455e8e551506011c11b813f00660694329862f0b3203d42088449155604dc33dc417156d11260238271154e15842058ab4882315b455e8e551506011c11b813f0066069432986a10c5e193435a859901ea105c09f85991caa2a0c0198ab70892111c6e483fd155a104455a456d9caa2a0c0238237027e00cc0d286510dd6194c3178599069608fc2b68964847f157c11f8aa68b3303540698ab501d22a9a2b6c047046e15dc72a8a83006603cc29a82c3155114d61a582de81d30d241a580e90ada08d2160c5bf06750afe2608db2847f0d241a585570aba08d40748ab4827f299455d867b008e08fc1378aa705122af42af8e55150612ec13d8aa9061208dc51a85fd069217dc19f834b069a053472d833b154a16fc2ee81f50882254c3c8896f12ca236417482e7053204fc31c82bf0ae61bec32a841d034a00dc55642bf897606342cc82c10dae067c29a8e48847f08fc55383490696037c11a85571caa2a0c0238277157a12ec1348aab046e2aec2e382bf0c42194215fce5515062af425d8aab1cce011c11b82bf033d19ee283867b154908fe555823f1ccf395454181f9157539964ff82c313a508fe1a4896f1cb608fa731c0cd0429396e1a4834d157125ae4c082bb12d5395630085f7069a37a472b4e41857a0aec07980bf0aed0afe5558aa9157a17f42fb834b1576177c2e389d7057e22a2559c567045d19ee1a4834d0a0614140f8809315650a2e1a582dc808f011c553867b051526763758650808f011c54183490516091c1208a651556255e0a6833485170d2c1a6828b133a0d244d3895703be2a9455cc08b03d1011e7208046847f0b9455240479cc22a9c0d68aad1cb60a2c1a58abd008e299455c8035047e26a42af82230cea19b431786f101e615dc16a8e549cc30d241a58e5f845e08b424780131b3908fe33d824b154d011e55e8349069626fc023823f154d396e72f8abd097612e472d4e5f9cc2397c5414e61895206ba72fc4bd08362ab272ec4b71575396e54181ad155939662af85769caf155410b4ab986920d2c06880d3045a2a9a145c34b05b20a2c5548ab905720afc4434ab990ca0aec48f4047957a0d2c0238d9d09862ae402982db0b362aa2145c67b154e0d2c1458a8304763952145c67b154e0d2c1458abd047f08fc72a428b8cf62a9c1a5828b14ca08f472ac2db155119ee1a4834b045e08b44df848f0ace004c5328d9d157a097c541456b8cf61a322b4c56b0ad1394e2d485d09ca3185c6e14da182ee038c6d04e4f826216ec21d4e3d8c2a38f2726c11d0b520baa725c595056938a619481df1c51392632a86489c8f366c014822b0561039e16181070b1e0a6a071c0e701c605da722c51f0a36266a721c51f118938860c1831b0c160b1c1a94e178c16169c2218e208bc30d240938176860b049c182454183da15042f04e038a8a030c1ee45ab8616077c2d54deb85da0d546cac6830d1d14060938e0489ff13fc2458500999300e405049cb80d6045a4e3c51103dd27162d385d0937f037c11649b5880a10924d7c36906ce10e2490c12702a5239e1d38836825b04b40bb48378be217d421e817107b51c5638a813c80d30104050405380d2014c41b888b8312389241bc9c707de20dc03483eb1991198602c8e0280a7117c034403b8076014c014406980d219840c584770c2e271c6f588e7136a1984034818b08ee18544e583210c2e271c2fa8e168cc3117422088e7136a05fc4e583210c16390c71c45e18a260f6a26fc4df070501a633089bf106e26d4473806907de271c30985e10b6626bc186807b12420b84445806d05a22e824dfc45d0cc3272c05388371c8a239c4da817f02f21a5434583ef138e185c23b816b138a19844df49c5888e27146ca89bf87d226fa722c8e7136a05fc0bc86950c820c84220813d1c87047c22689c49b73062c30a8db89c83131c0d74e3f8c26178271ec46108ed384e0c486171c2538ee0c484631c4938e61aa8e27827a190434a4125823a389a091c123024a00a2713c3151c4d38de0bb82a9042138d62f982b29c67048c07c81529c6317cc2fc85e09c5f16cc2f045698ad2180a716c537040905e619081789c5717fc1084e29823a389e2d482ec9c4b185c23b4e238c1638861aa85d11c3f1bdc34744658c2a119270ec61508c2370a70dc6550d4537061a98c89022d36a66cd82b2887f16ec21f49c38b5a04f238ac6430e2916ae09085ab05d915f62be85dc9377185c6e046fd8a7e1552228c4d91bdd05e6305835480d31bf430b89210612386c22884611b8611dc41b8179136a222c1688da900d21a4431a81170212270a228c9bb1c361bf430b83ed07c220dc4df818b0a7a37d405c847707ba11442aa84d709fa12341d680190705386e37e8617067a0624709c45f08ed382e27183828dfb382c70989c707de1bf2709ce130c2a0cf270bce1711ce26d46f186950d160f9c4df8df507320e9c4e2811f088e169c2164e199baa14aa70bc3ef106d38560c4846308ed384e4e38e0b07de20dc708c18b1c1f116c23b4e0d826216ec21e4e0b938e37ae1f589ba9bc705fc6efc61106a9332604f89ba88cb11946644ddd86aa07fc33286929b9f12fc27e4dc7811a02a2377c6970ddd370e0c584769b83062c6dcc45d08ed)) (q (ReplayFast.packedGroup 6 0x157411b82750df215e42df84f484eb157413a44f58692171c2e2822d95161e4454d421d81d20d241a5822d137e08bc0688567043a0d2419a8151084909d63508275076236f21fdc6e7078214aa13ac6bd0d420ff46de842904e70eec2da8a94843b2a8c54b8a8d14c62a2c139821d153d09ce2fe85f70bbd07861a4834b03c2397a10ec035069209742e38557136226dc37c830d14c907861fd8273047e03a411b826d04ce08740f08adf14d62b843798adc83c30874136823707f609d4139823f01d2011c0c781e115f62ba472d83610aba155c56086f10a0e192c2678de91601078611b8047031e0d6c0f08a7314da157472d85c714ce15e428386f10c9637a42678a7883c30d6c2fb85fd0bbe08dc1a5803509ea186c2ae80d51cb637a45648af103ee171c2ab86270de2266c0f082bd12d91bce2ab86f90d420f046de462786960d344d28e411345186e6f48b2089eb17dc2fe85df046e011c0c784cf03a2166c27a855d15da396c2e38ac503ee266a27ac35b0aee1bc437c86f30c961a8430d8dbd0a2e13d210ec27500e20d3410e8de916720e547318a5e87f709d41fd8b3c84eb0d241a5856704ea08ba1fdc273047e03a41a48b0514f62c9401a80d50aba189c57282571cc209b45798de907f62cd2313c2671cc109ce1a4834b04e626fa1fdc59b12e615dc05f80f4847f01c411f84ad09722c046f48a8c847f01c410e84af047e2a8c6f48b38847f12d41a4834b0ace08bc13a8a9e843b0874546823f04ea2c22038c071097a0bae25b8b0480e301c455441b9803202920b2c3c10ca61a846e4407187f606e44a9804702ca072406283fb006e06e412981a30ca6194431786270dd601c41758047006e03140e482530346194c31380710d4218bc3858dc894630344558470b8762094c01b80cd01d20d241a58a5314be03542b380f5046a04d4009802101510bae07483490696033452980d50aba36ec07985770af2044416182d505d60c544e642eb8ade03a410e834906960b0c16a89cd023a1094220813d0c721a041758e4d0ab615e20b2c3fb03722af43858953006e03a41a4834b0a6a28dc57080d502ca2b9c2b3822f046e09c40d18add0ca618bc07a8137082e2b8a0b2c25f02ca068a4a9c0cd072628f2385c04703961c2c0668a3c8e17011c0e5895304be1c2a4a9c0cd0696292452f826b05b51c2e02381cb006e03a433f81a5019a28c40b28a528cff396c02381cb019a2aea1fdc1b9157a03a410e804714722bec53780330cfe2aa4566895302ca068c0e5870a82cb157406a8361008e063c19f864d0ca6194435a862f0dd60fec1fe8dbb01e615dc2bc858d0212169c223811f02f6181c2d18db10e0a012c34581650686020c2164953818a00cc4a98046959b031410e867f0066011c11f8b0904d62b7c4a9c1c90346194c31380710e17033452740718096044c038467f846e097c11f45578aba36fa0dccabd01d2011c1a4834b1b262a9c4df8557093a08dc134826f0e162bec5848adf15d22ca41b081c9158207cc0cf864d0ca6194432786270dd61b8c33f8a4f005e06e457481f316120d3410c8547159a2c120dcc0470096195c1a4834b018a01c40dc81e105760b544b1830f0ae50786023818f06920d2c4b2896f036e078432541b9808e0d340dc82bb12a52b362e385070a491c2e1a58349137e09a411b834d006e1c2c37d86550346398c566470b86960d244df826f04d22a9c24784971b2636ac1a5870b0e122b72385c5570e16123c24b84fd166936ae27e8b3896530d241a681ea959b011c0e481cb14912af61c883970cfe293a208cdd50a4d011e30085f7008e104255dca4703ea296a55bcac103ea2c1255ac0d501e516662e58598956700dc0188a40956303541a4834b01d208d42b38b28955b034c06a8a8701d22a5a039c50900e637f2555c2c305aa2592554c34d04292a9e1a4834b01be08d2552cdad022908fe1a4834b16122acc5684047847e011a541c00f06e5299631780f4948b22cc3f6c7ed13b128d616e8acc8fdb0aec16189ee8cf703542ae83fa8c3f187c329423f86960d340e14047808e299411f841d1559166625b81a51baa36aa051c019014508fe0238a65070a0e4c5588661148904fe21785b4816301641c140af810a14241d240478b3204fc326866d0ca21bac02382371caa2a0c01986530c5e03d407987ed015e02c455e40af815e05fc0238237047e15e42bb83210c160b54555835315521a44132867d154e039c11140b1816219ea3f6ce55150602c455b84bd09762ab42108abc827f04fc72a8a830066011c11b8e5d034904fe72a813f15051e460a8833a81633954541818d0f222af4058813f0dd902c63c88abd047e395454184bb0b3200cc02382370ca6194431786eb01611e462cc8e55150600cc02382370cfe29143f686530c5e03d4079813702261e423f6ca451caa2a0c0198e5d1caa2a0c0238237034a068c73381d50f232aac13e8aa88cff0d3473140b181ea15e42df80b08adb05441a485db06750b0609a82c088930c544b74411869a395a057ce55150602bc09fce5b154a07d455d40af9caa2a0c72e80ae816304d41a4813706762aaa057ce55150604fc0198047046e0694329856d157a10443178047046e395454180330b3203d4079817b031a28d41a4833f06960d342c18a030fda) (ReplayFast.packedGroup 6 0x81c6f74221844209241258b4084432d1412f8b5c837717fc2aa41b785de07ba0dac513075905ce14e81c682cb18c407940f78bf217cc2c085de81d300dc0d2404f809e01c411f816501d205cc07b8241048e29b207bc173097a00dc07b8a6d07f6034c32686530d6a18bc35080f51b92102c20b8aed04422bba07bc173097a00dc023834b07f6193432986b50c5e1a846e481b501ee0a5c0db80d301ea0b7413e41b7808e0d241a68e5b14ce0b9413841b5806e12f41fd86530d423724317864d0caa05cc0da8417051506d62c1866d06b60d3406980f5026e105c2058b1d0ac2089411182e5062a0c3456381b5134905ce25e803714d22b3c12c83fb0ca618bc21d8137082e2b5a07bc34902da05cc1a581b681d312f401b834902da05cc1a5829105d603a456784f515b60fec32986510c5e1bac07b81b78472269c4d4815308d60c3c4d540f7959e29a413780f715aa36ec2ae81ba81ef2b3c53480f7026e101c56b40f794d205b40b980f7036e23942038152836f0d2c0db426f869225620dbc2bb146903a625e803706b60d240748a7f15ea034c1fd864d0ca6195431780f5026e2cc40db89ad064211744d841b7826a08e417281b7159503a6023834906960d341378a6d1cb603a4533426f8abe12f401b80470696034c13783fb0c9a19b4111829705ba2b72137c0d30abe12f401b83fb0c9a194c328866d0c5e1bac10ec2250d8e06ee18a857882cb08fc027807102ca06ec175828f097a00dc1a482c10ca618bc3508dc904de17f41a485f70516177419c813501ea034c56b83c515b106ee72d81bb046e176c16d41bb897a00dc16086530d4237240dd856d051506ee01b82c10ca618bc72d8349037610ec09a821d066910ee07a80d508162b52160c4bd006e0fea0ddc0d3097a00dc023864d0ca619b435a862f0d4203d46e4827d052e07240dd822284fb102c20b8ae115c60886222821e837715840698047037608842fe81730696102c20b843b163a2b1422281df12d10596027823f00e2059211ec22d0b41059672d84bd006e09f4175823d14ce059453d423d84fa0bac72d84bd006e11e411e8acb167a05960fa8165034908f606984bd006e157c11e82c1034908f61a6823d0cfd11e625e8037008e063c55f8ad915b607d40b286ec85d7189c534825f15b50b6e16d8a7b048e2b6216dc4bd006e0bac6e486a30caa11e45348a6703ea0b6a23cc24708f22afa175c28b05d6091c30d447983ea186a145ca75078a29ea13ec27d05150bae0fa83c5158d08fe027807115a2011c537823f052e14d456f423f808e0d3411f81cb1cc6293a11fc033048e034c11f8b0908162bec2b082230ce6194417581a2847f12ec2af81a3044619b432641bb847e19340d1847d08f2088c32c81ba847f195c336823e8cff00cc25d82c1034519260bf8e3885830d2432986510c5e1bac07a82c10af118b6380863c8c4f09241238a7e843f036410f42db897a00dc1a581a5046e08ec16d8a6a8c3712f401b834b15ae0f146e486a30caa06941298a348bb70d240a885db0671087e2b083fc83e30eec282852a836b011c0c78349069a06d20dbc047031e0d241a6821f061a26840dac1b7036a19241a1850300fe07c227ac1f31cb62afa241c00904490fee1a681a3034a08f633f8214845b1a5c38340e985ca267c11e89a6809f01c454680e9009e08b41458a8884e3267c11ec1b1123908b6543827114c608f411642838dd61b9211eca8905062a8c25c8237151608f4172855f044a19b437885790b8e2a7a138ca8702da05cc076829104e2105c0a9413f879204fa139c2250cee1922138ca8b1cb62a1417282710b060d2413988f5063e23c2139c349063a0ca44f242718692235c4b7858301030c844ba404f80e22a1c54680e915120a2c1a4823704f609f45318aa301a600d42af80810df218bc07a8135009e0cea040c4b9006a0d242bc85bf067604d40a880f5153618b434f83bf1b91013e551855f097200d4069823706120d6c5198047067e16fc2bc8e5b0de21be437d8a850cda18bc3508223044a03d40798dc9020e0b9c0bd804f0c4618e41df813c809f063c040804f001909be0a8833484730d241a589a713520c3447140e981d212d454f41e188560ff2074ca8703c2298c0748349046e08e44ab8a8a81d3298c074823d81b2103454b40e994c608f4074841f154503a602382970abe03a211ecab307f601ea0f0ca87008e0a5c0698035047a078454b83fb04de03cc315866d0446157c2058aa284df044c520803904e601641c28a90847f06ec2418222843b160c19d41e1847a00d40698047052e1584074c2230cea1a846e483c1153d01c6038823f03c22a3410e823701d22a8c13b827114c628c413743fb819a0e4c520426f94c62a2c54f83c104dd09ce0898075148109be01a8dc90d4618c407a8137082e2a6a116ce5b150903a603881e1153e01c407481e1152e157411f821d046e2a341378aa714c60d241a582350026034401082730af216fc2ab870f045909d609a80a884e700d437c862f0d4203d46de8135076202a2137ca9f093a2ca4542850704e6000c5568a6304de2a2c2e381f707f61a841e08dc884e712745948a850a0e03a454b855d046e09d4531826f1516171c0fb857907f61bd435e86e307fa37cc21483b104e509d624e80e9152e))) (q (q (ReplayFast.packedGroup 6 0x2e3c0e68b72993f15742bc4c9d993a2ef45b081cd16ed327664e8c9503a631aa64ec1cb03b2333a44ec30d113924de1f3893689e713cc2788a10990731141c98b5298cf320c0e981d918cd320e64081cb19852c865908b8507222e3a590c3971641306e60d8bbd07222eca60dc39717ef0e4c6a3404d809a012c66b4be380662d2a5eac4b703452f4625a8ca496bb2e040fa8b5e967b25ac43b489d823a192243ac96b10ea220242bc85711392ce6186831d12e12cd618889e090af0b5442b4b31802a008c0544b298c220d5a592c2bd05aa2242590c39319e5273e67183931705153e308854e938b18442a786ef1bbd23be04b809d1b350ed647783bf076a350a477cd4f0766351244ec8ef0576217a423c447138920ee44e82bb139d209e4238825904a209c18a883a904b0c3c1908824963b060c0bd88269133059c23b40a3801e028a2fec55f0bf915f62fd85f50af9215e42c82bd10ad223644c82bd11192c0608182b295f702e41ec4a898c1e2a22449c893057a22924eec9dd1cc92a2e3078a8a95eb36241dc8d6e8f731ee46c7805305aa1d1a3dcc7b90fd20b3c3a447918afe1e42579c089010e05da578c0450141143628681ec95df02440bb4aed84da0c1a573c00f003202a2572c45f1ca10b0616a82c0954b00641c04aa3954a168a4dec51d0a3e26f21a9c04300f90456220842481e303c418c8114858304242c681830c1e0c843818aa30d221b0c38082c0822b05ec1a986910d2a18d43208114858f0b1c029423d85aa38842b8823c94cf010408045838b06299a571c19703360aba09dc50d0c4d045609d811495c3005c01280a8864f0c9c46c4aab89da2a7a4b5caab12d51d063a08743094d1e8e3d087a3094d2b760a280a8953f0af45314a91995a0e24650496d811e07b24b4c31f05aa1c0a2d0c7010dee15c42d0487b90f60f8443c487392d20b54164887292d321dc167895a844325a44b6838f044125a64b48a9f15ba32f2110c221152117361c88c488b4317342f485a095bb092c12f8c8495b708a414849dd85aa0aec4ee463382122b543198116930b0f9c1f5898495ab042456a4ad985be2b5e0b782b495ab0ddc567c58d084d2a7e4b48bf892db25b454f4acd8e06387c4e24acb872a0e3c64d4ac9806e3722473c0b9011202344738a7b07b12b1e2e585c71a71293e527864c958b0e5c6734abf87760dba55ec1171b5a168255dc39317d92ace01b81a294f3039453c4715823e1c544e24221833a08845ab8247173d2ac6177828e8277057409d4aad84be11e2554c60f15452a9e16b88a49547060c6e04a9f99622fdc1258c8288b311642ee4a9b87262dba54bc131060d294e5298cb519460ee465c4a9580c637ba151c05f054524f628e851f12792a461108b7081cf183c0c180e69517060c544c353150f08b42d14a678bf617d45334a8597b22fbc1c38bcc94f701841c14a7985e208ca53ac5fb0bea11842ee4a738c0e15c42d04a6f8022006403c4445801e1112536c2ef11ad29960208a6494d717144c642a38546071a2b5c089028602a2073c0e70ad60d4a43ac2bd10e925764b0851b12b929a6233846b014d299e22e85dc94cb053408080210141298e2c785a294a7294c64f83bd1939294e1dd83c51965293e06a834294930f246f645818b02168a51ec08b014928de4c68971061e25da118c0e10461252e48b89390a42252a51ac059070128ce2af80d3044928c649a832911951bfe06986fe82e7123c245829d02e6006c11a407386be01ca2abc25d0aad1c461258710937f03346644271869209c20f8c4b503e126c618e8de2935b0c54726417982fe05e2376c18d0dd91c6e05c871a935726ac4d687d5061a1dda4d6c30f06421d8a4d5c7c50fd60c543b249a9824e0c1a4d3c045078e371a23cc4bd08f1269621783ac934712fc29d49a189a61354301423989b208e24cfc45311152676129825716e125d61d783cc92e7126424884f692df25bc1cb838b17a125be6bc838d17c5256626d838080bb01740bb40b5830e02d40bb495392b225bc4a9838b179125be4b78959872625624b7c953178525b64b68249048e31424b6cc1b04be344a4b4c9691a2e097c60f49698492091c6314959872e0e346b0495387220e145ea491d84d209940a948e7817205da3a9c18302291d463a88753094d206e0bf81850306206a365c6cb0d71238e22783a711ce10f623b816702d610f42fd83da88f300dc23c48d7811607ba3c8c5f50bf61772385c03304be15b237fc55f0445078606a81e08de700cc6da81a28dcf05344ea44c7898e0a1c0d746c18d821bfa36cc021002602822bbc03304be068c279857684df19b40c9864b044a140c13746bd819a01da33fc99d0345196637185228caf00e403c4627811607b230dc5050c9517fe163811519120d4a2fec0d9044913a6274864a837b133c02581d3037917de25881a080af015c03c42778ace037c13b823281d312f407445db8b3a160638086d88adb157405f8dba8a6b188434f44f5818a085223ccdc91c3603a20b2c1650d45111600c80a088770bbc19a40bf817e15e21fdc0b31c590ce670f85ce85d7097c0d142dd80b20dfa16dc58d0212183c16a83570d2218d43618701022e0b06213838f0b450a2e0318e0a84fb0cbc70242718c263762137c2e303dd08fe26c81728473) (ReplayFast.packedGroup 6 0xf41c8854b095a13942378a3915fe0f0c22585c515fa225457c839714a2136c0588a0d14120e8630a855485bb0b74330803d07220e2c57b8b110786112c39042dd87220e2c20a8af681c711b423783c9085e281a01ec03d07222c1a065c043014102c602c80b105ba125c1d383d5080a038c00980ca807b198401e86ab0d7619da01ec6cd07962cbc1e38b1907621984256847108da0e84242838b072e2c5452e841d0812016453e8b2703c21afc35a86550de215dc01e8aa08d9f14f46fa46cd80560e446d98b0680571984245802b09821b3459b838b072e28ea366c6cf0982102459186cd082a2cb244ac50514c2368c291472188122c3a368c40914a91b3e1cb838b099212a43678721082a1b42390c409091629540588b0e8da315741fb86bf0d6a195437886cd0aee107453b46cf882a102454e8a990d9b0f0c22546cb8902148a359c05900f119de1fb8409164d19a601f8668805700ac330455787ee2bf21fcc4730aa904b61e18b0681bf0234052402b891600ac06f839307220e1452c80b11625037e0158b0307162bdc1cb8b0b14a100f601e8078805712340968b0701be0f0c1db8aff15f204fc57e83f70d6a1bc4015814f02a229c42ab8aea8057123409f8afd07ee1afc32a8631160e130c54786b307f228d4528802b008219dc0378a7104be2f52359c6ed083229c233bc02b008229c412f8ab487ef1574236846f07ed037e0968b0709862a3c24680df15ee0e3452886770c9a194c32786a50d661b8c5308af907f21b2c1f7847b0b8e17145758aff02a22ce2365c47107e21ae62a384fe8cef2c1c2618a8f091a0fe43768a7108322bfc225840d15f9112e236846f0aba0ffc36583f687ff11b458b43f9807228e40fa81f915862bac04588d70da203344df81271129037e0968b0709862a3c254844b15fa157406f8a7104be03541fc80330d7e1ae435a86310caa1aa43788dbb01e6068c530870f026a01bc57c8aff1672294206fc12d08962bf458384c3151e1234254865714a200bc06f8063155e072c1ff864d1bb606840d18aeb03ea09245618a6d15a50ffe2ae846d08de1b3206fc02f0aba124c24884a900821b3c3268ddb15d6053406f802901162b0c0fa8a67046e069206fc55d08da11bc06880df07fe2b4c35f86b9049219dc35481a5044a29840fa82e315f237fc561465780b2195a367c493092211b423786a50d6a29841ff8af901a2023401446cd8d6a0fda225c12d160e130c54784a9091611b42068a7101620a2c12f803314a22abc0e5840703462bfc32985c50d9e112a096c393070a04b454084c308da2a4c52180370e4229542068a3f1b7a1a7c3668407162e295a390c46d08de1c82549c4c308da11bc5858a93006e2c3458787218aba1c841b74b0d806e1234236836f0d361a7c35286cd14c22c3409f8b11162f17142254b0b891602c2540c48b14772c540588a5c8e431c841fb412d89261244246848b07620efc1e083b3165e28ec58a8a5d163229241ea803900b229ec2da808d005204b4065c0cb00e919863308a811b562c2a540c661167e0f0c20a8b32810f021c04683da94c311c42368505074119863308b0b07260e441c28a6116762c5c26b80b08cc319845408b2b14c20e5c59d84c1008a2c6a595c661150200fc58d848b09822cec1c580b1162d2c6e59f847108da0dcc1e3840916362cac28283a11b4a0fe6236846f01aa0fe2330c6611b411c6630b87189b570f0459f466187260e145308661162d368620e8b0a9b1f158411143a58a0a0e926bcc5c7096614920dac0930369138e03184e29597185c29e847702d60f72548c015004602924e3c9c715962a42271c4e30701271e5b68b63070e2d9217bc2f7138d317624a848d09f9315e62e8c470772315a379c25f0de5358613c81a88acb13640e345638aca158c301485182fa0ca409e483d90a20c3c41e4ccf8b1a333a6a7c58d0b452b3e0848ace939706044e54d4589721b1c2af80be9a73065c1084cdf9c560ad266dc18506a933661b383630799333e27685a2999b08b41a84ccb8b520552543c1f7192919a602c807686732a1c1ab42058636182c19c8e2082bf11ac2f141598bf617c42aa41558616077c308853302aa08140ac815f1bd50556334863b0d061a3417681551bbd1c2e25d870a8aaf12cc2ab4b1d83022c7254ac4e315291406198850099930d946d04273832609ca661c34d1c6d32262a2853d042d24b64968cc3191227ba661c2d305ae227a644c2d111652ce601c8a358792371a46dc9771672236a08bc11719120d3a26dc4db07a628d265bc41905212dee13382b483a72dec0e981d9039633622a7c54f165131ce64581f519bd09ae13582b483a331cc5f681d116fd31ce0ed81cf19b531c66398c8d18e22dba639cc7318e207245bf4c73975e072c6664c7183aa073c63946ef8dde336c65d81cb17d91bbe3778b6f039a2dfa377c1d918e1153e377854e996b01bc08b4b8f87162e3a637c3950712360216dc18305b52dee5bd8b6b039a2f9a0e9ccb703a631ba634cc6905bd24b6435893b05aa24b2638cc7303a632ea634c29d05212d666348b7d16da2d640e88b5e96fb31c40eb81c916f931c665a8bac98d331a40ed81cf03aa31c2634ccbd18d2074c6454cbd83b2072c66544dd89ba37ba65ac1cd16e932ce2af857896e7)) (q (ReplayFast.packedGroup 6 0x2ce23487af06ca0d9c297853707ae1f72056c4690f5e0d941b380ad0166179c39546019afa0e1c6b645ed826a2b822a7c36506ce153a2f3cafb0fb911a62f685e70fde197430084690fce0f7c3ee836506ce1e4c19d851d1a9a0f3c6a9465d8c0217b42f387ef08d21f9c304876706ce0da401e87e3088e1e4c28e87150c4705ec3a446018bce17b43f7876706521e4a234c21308d117b62f38025002e02a42f5c36306ce119c1e645e788d2084c23483df0fba1f9c04f83e30fb1179628e8e528a8716343ef446987be1f74234872b07ca1f62234c36706c60f3423485428b4338ec2a1c025002e0282229c4530a850f7e2a283de8b3f1f1c2d3803d0fc50f7e1b2836701860f7a2bbc16f02d2054a2abc5570bca32e22abc1f303f234122a7c53d07ad150e09489ae8a5b2ac4149450b84520b8221ac43508490c0e167891e83db07b40f48511060513de1e083b71acd090e5fc82431909136e2af822489070b9424181e4895f14f44ac43ad8a1e10c41d640938126144c0f6449783ee14ac32e8dfc862b047418a813c8897111c38a442188420a4213ac2750d8d10fe24b848f09f910f62b48234880b062c0468df50c02150c4734401830e054a1ffc9dd11850fe628283b70a550fc60b7830287ab182c08f84470c91023e0f4808f15dd0cfe3ec87d700510a5e3a6874b00510a2614482c711650a2616482d51111036606c8d8e84f709ec4c6830f12e109ee18f830b13cd08b643a8b3c844712d425784b91b19080e1698aa6833f230c16889fe82c739144cb8521145d035e24a848d09ed01c60cc8d38809f13044334049809213241b9404781ae011c0b18e55069201c40278e5b15a22b04172822c81af39545468e5b156d011e11b81631caa2a3451c8047067e0d2c1a6807115a20a5c4a78965009e396c0768ac105ca0b9c1018ae904f60a240a68adf161223540e484bb0abe05fc0cf81390c9a18e4336862301ae088a14bc07115a23954023829715be0f54574827b009d0f560b182e51cb62b020b1ce55009e0f540238349069a058c4a881b1121d058e023834902c62ba4038814d15a20cd414b827b15bd0f5672a804f06960d244b1816315d23954546804707aa09ec56f81c912490f561a5834912c6058c116c95715d1058e72a8a8d03f22c120adc5070a5504b625d867f193d038e30582c90e061a442d0868e816315741fe40a3825206242298152805702c4015856f0bd611c40ad81630bce11bc20d8a1b13e622dc16a8abd00ca038c05184d706f902c6096802b08e602c411688e3025a185c23783d5141613b4504422d87f20fc41fc812d0bda11b40ad846f0c2e27ec512822d09da153a116c02b0ade17ac0ad85e70a9608b21fcc46d08de289a096c12d082e00aa096cdc3005615bc2f5846d02b6058c2f3846f025a212c4fd88bd00d60ffc513412d88ee059c6e1802b0ade17ac0ad81630bce11bc471812d07f227ac456806b14160ffe16a8abc825b00ac2b785eb02b6058c2f3846f10862084205884f0a5a393c16a883d02590fe601580b1883602c21f8c46d08de27ec16a88bc85bb04c42dd830281c70e4c1c68af68147038c0518b02845b0d5c116859e81c70e441cb8a50816302c4071412d957a0e5c54540b1877e04b201ec131087d00ae015803d089a11b423780b108b6281a058c46f08da11c450b83eb07da2894367884a807b11b4237803d05ba281c1f583ed144a3944425403d805600f441b843c807b00ac706803d0bd611c40ad846f143627a44f983ff140a22dc16a8a8901620c3c0358a1d1c3a21221d4c4bb0b92096c64f40e395fe0f04597402b807a0fe420280e307aa0d9c01586610bd611b40ad846f07d60fb422584771b86059c0c4884d10961ccc4218821080220a456583a9094e213c26b82d5165a0fc409b8a88889717ac0ad846f0c2e185451589fd145a22fc16a8a890b8e112a1eac5eb02b6179c23789eb14160f54456444b8b922cba202c3f901c611c42378a0507ff11bc23883eb07da2864728884887f311c423783f9074e00f40718405143627cc33085eb02b60ffc50e88b705aa2a242e38b2e880b0fe41d380e3007a1984237847113e617ac0ad8a1b07fe22dc50e82d50b922a221ffc6151ba50fe607182dc87e317ac0ad81630bce2a8a1eac2d506710f4e05c83dc85bb00f4236846f13f60b745128e51109622f451382d500d602c216ec46f08da27ec01e85eb02b6289c1f788bd10960b5470e8a8914520c8404f890481c7116c238846d08de038c2268a07142e0fac1f68a250e36212a071c46d08de038c2268a0681c71134238846d08de285c1e983eb0b6a31741f840b18bd6056c0b185e71b5d028e1c98a5880ab09b46ce403d89ca00f42a5839105ba02c41ea805507620edc0718af9014611342da40a3892a142c1f883a90702114c05143f188da11bc1fc8a2481c70e441cb80cd14a101561ea80b105ba198401e839107fe2be402a86af0d6a038c2ab40558722152c23883f1072e0314528805900a90ffe1c8854b08e2298435383970d6229441f880590072031403a43f7840e2a521eac415016300ac05883d5076236ca1eac0b1007a152c330847107aa102458f83f70d6e1ac41f88397018a01ec52b43d5872e198401e854b08960b7423883ff0d921ac41f880c50cd21b42058c2dd0cc2) (q (ReplayFast.packedGroup 6 0x540aa426381c608f4038819919ca0fec3e58ce901c60d941308023002a14743e880a102ab28d4367412184c20d9411e80e304c601c43b2876f0ec6169c0ef85ab0242055434386850d021dc4345866b0d1a10b41fd836307321b3c3b5426381c60d9413187e10f9a182c44e426381c608f41b2826100e2169c08f82630f8a077c71486870d0a1a04320868b0cd61c34428842d020a1ca41cc87e50d9e0a5e1fd87da84c7047c11e83650c161922071c23d06ca066c0cc80e305fe0a5c093826305961f041ea876085970d9c0cd8199060217c416584411b850b2e0cd819905fe049c130807104c60d9430581190602169411e8195032e19241b4875b03620b2a1b4ce2303061cf21b3c19b03320bfc093811484c7066414b87bf047a09840ca819704c601c40d8877e847b0d94130819b03320c7c194823d07ca1d921b2c261033606643f5836506160c743ea83e50eed0d961b2873904c201c40cc878706ce06c43e182970faa077c11380cd17050d9e1308195032e0664131436580e2080427a43638c16336c0bc872486b3185c708434f88362f02176c07104020852130c26100e208043ae821500e20804572821684c31e9c1308135135601c4100819b032a1e3c3c6860b02f216a434a868d0d1e190434086f7135a0bb410a8e510882223c2e780ed049615bc148878885db01c4100821684c31e9c0cd819905fe049c3ae826106421e3a130c19b03320bfc09380e304c21e3a165ccc103ea31aa160c071032a065c0cc8cd1192e33a406681df177e072c3be42978336065c0cc830105fe17e456b4263998231ac0fa8cd0844f06540cb81991982072c63b421980e2066418981df170504060cd8199135101c60808219044e02dc03885f51c2109863ae83d50f3508f63c787eb06261f12113c1010432086c0cb81990a7e185c108816b1c1d08660808227152208641098b31019a119411e826104c61e74290881484c7147c28d87a684c306542498197093613e4377423d8f0a0f8c3c14227820208643f8822704260f9c3fb422782021cb410c83e90fe10866061854500e108160a8888a82bb027c71d8218820304043d641158046005405041058c121792071c13101c504063da874505b61eca078cd4f0d822b3a071c19b033216ec18340c590360d3a056cb5d175d009e0c18b28803f11ac198801e804b18546e140178bce119400b401f8c2638ba00bc0170f56007c00b87bd10321d64167859f094612442c2836306d202b4307802703060c5c3bc85ff01da117c21240178946124400f8585015a1ee4062801700a61d1c0c189690d2218d4012875f05821eea012c36306d2117c21280ed020a1eea00bc01f015a031430587b9004a124400b8d9d0946161407187571c421a4431a815d004f009c1b1801706d204d40788101022905761b1836908e210940768809020b04243a940e38c16038c0828ccd14e504162518491093e12642c6875081c715c4305835906c60da47108183047a1a4434680e30bd216242c5858f0c6a19e4340851917a20814220842501da1d4c131826102ba04140c681f509120bb43398226818b182c2518491093e12643c587430f46150c11e40b385960b5c02940759a920ecc6a94025815a0c6c18f878a803f17ac1b283670b3a009400f897300ea1dd43b984ed0166116c3b48afb07c61db2059c77306c60d9c66c87690a362bd46c5407592e6062c1bb836306d2114c07e845f084a0a5c66c836d0ade14c403a80c50166146c1b183791ade35b42768443101d0de61b2837b06f102ce3fd87f5016613b42c685da86f70d9c22183b9101e13b46c443799b160e1c6be407599b2114c1b18365101a1fe4221879f0a4218046c5401f8bd61674012801f06c6005c1b2897300ea254a1bbc6090c0e204a1b6c32d12410a5e1a080ac818b11bc2368806804b0d941b3854f004a0314393873108a6117c71d87370e5e0db439a40c58c2e153c5728e110eda0f843b440258a9e128c013801f0922009424f8499002e0d941b380c50e7e1d3c229845f1c761d443aa829706db0ddc1cd84431ae90316062854f003e0d641b1801706ca0d9c1b4807507d214bc3b688010e46168422980fd00d61fcc401844317b62f845e98b51178e0e7c1ce83f507e60de41bd803506da1c7a2cec5eb003e0d8c00b836506ce0da43ac88190ef2114c07e845f102210942b7880b0b3a205c2a78ae51c76201439d80750ffe0ddc035839b179d16762c6836506ce1834276859d0e0a1b1456a880507de2bec39d45eb826a179e01280170152116c66c459f8212202a2a1c58d0f3114de19083d48a6316a42d387ce8a5f117c3b6447188be1dd2234c4bd1565089617282251b3e37f21f2c12705fd0f7e0c684b70a0a39240d2433f805e12dc20881a0816714cc29887b107be1fca056c0ad0fde36e42348219015a1fbc00f8017004e009405985eb067d02ce395854f07ca1f72056c0ad0ece02cc2318cd8816702b43b3845f015a1d9c22987e30fb2110c0c4836506ce11dc44585f50fce0f5c28d8d7d0fba0f3c6c340ad8a5e11a43d783470bda1fa42a18607016602b423886dd0d0638a43c9447188da11c43f188e30fb902b6311852f06d20d9c3e3803d0fc6047c3f486070a8611a43d78347016611b42f780ad0c4a1f7c08487488a5f0d9c1b485a90b3d) (ReplayFast.packedGroup 6 0x32a41af812e8b2f2d945b58b7116d20d74097459396b60e3463d4543831a07d42a1838d19f633dc1af850508361024680812f19f1150e5c38b8d17120d74282841b08122e4c0978b8a808f37a42c780cd0aa6164c26b84fd008e37a42c780cd0b26135c2a983930a860e4c26b85531bd2167c26b855303ea07e452389cf0b3a027c2cb459d89ae29ec22a814315ce0e0a023c0470b3a37c467a81f314f616846a4459d808e135c2a98de90b4631e453d81f708aa167464845a3808e07d40fc8ce314f616822a1c5431722296c0f98a7b177e16862ce84548b3f29045ad8a7b03ee11545b0859d8286165e1c18e1115cd164e2c985970b3a0e3464d81f519d516765c281f516c5165e5e5838d1ac5164e1c9838517ae2d940fa8b868b1f317410986268627163c2c988f1062623f21bec26d0a710b264328869059221ba17ac37d06fe122c54141eb83d60bd41ea459589aa165a2c9c30b063e23d213dc27b13c20c4c4f8458f863a0ca418889e483d707ac0f484951549162e30985de86470c5c191832511f90fd652283f5164a227a1fac3f50fd9162619d8aed067916160358832845f0bbc117849d11ad145628a81988ae318342d1456f897212f45e88cbe8a9f08a419d451f8692180c6f2851e8a872a6c65140fb81f600a229cc5bb152d0bce2fc82f3056913e62ea84f8895f12bc301453585660ad413282e08a630aec495452f9c12071a152c2a50c05147e2db81988a33124c501450f808628f227cc5d90c050fd61fa82c313a113d62908e4289bf0bd40a1833a895f16542c98198846b07bc24e8234894f123446b40b18162189a252c4a5176a0e145d944a5871a0e4c6a044a397420e4c68c44a180c2137a05fc0bf01e9126e250849b1779128624d849f871a352a24dc38b072e2ed224ccd1d072e2e8224bc3db09c6254a0f6c08b03d9124e4eb82c3115102260448adc89232dbc1cb8cba88e305c40b581528297052c5b183971941052e1c8839316d905160a5814502ed00f604585131bfe00f41d7446f98d20b82236ca31063a0c7c468446b81aa1bca234cd2104be308212bc2571931116657980a488ab033c064817681d705c40ba80ea815702ac2ee43ff93ba224c1ff426b89fa0b8416f84d504d5114e72884fe85d712ec01982ea886b10742048c28886312dc25d8c64885b171409644218a1e0eba1fdc507092d04be2ae84b30b8a1b5437186b90a450026259850506be10ac2ae86d509121aa435d8008825704bc095802887eb0aec16a89d8816b02d457343f3830e178205dc39318d9017e05d821080b7017c02d817687cb092c37f43e398fe15021eac05d07010ece1e582be873f0f2c6d9439d804207ba1cdc1f502b50e666f3848d0d3102c62468de680130e9400480b0849312ec1248cb2870f033403d437b849635120b2cdbd006a0592167c469097a386c5644289851227bc44f82cf136506e60668077807206e403b437991ee0b4c4664377801e06e21b9c43108690db60a4807c86d3157c25985c70a0e15e43788ced0cda120a1b3c4b9078a171429a836e86cb0e0c4a943638b62116200ac0150f010b2e0ad8da3015d0b0600a877a80bb018402e4297818200a2139c1bf19bd098e23385e284c3182c290831f1599048e54a8c7f09c5001e2608045078e0dca000c001000e03ca01ece4f149200f200bc017024508f600b8da8844f005c4774219802e391a01dc0170075073600b85388157005c055419b802e366a014c0170051066600b84a6802b00543cb81990f42005416d878e8333129424984a109361d0203ccc2d039a2fca011c0d30abe09ca00ac0150926126c27e401580f20b8400a802300e208047314023832e06640ca8c6716e62d6a00ac0710402038c10b8e13002a0cec2c183a0802b01c41008079042a033410b8e1300460054054819b032a065c0cc86ef03ea08642f985f115b20c1a10cc01d0aaa12bc10c83cb1b8508660ca89c6822f060c08b4079803a06540cb801500f22d620efc60d199d047608e8b7c82bb022c17b40bb802e080403880ba82ab0b5454541258c1e2aaa090c2d5155101ce0c88072823b075465e40e78576039a08ac60f153d041625a852281c7041423280e2820b038c08a8e1d1661038e0388201042a0474082844101c608f41b2826100e2394409081df0f8a1d8c3e887d302fe14cc28e84ed13890486130811d01c608f41b2819919d214743e887710fca04946ca8178823b01c40aa807104c204840ef823d033233a408e8a9082430414071823d06ca04840ae87c908861f34051841d077e35220aec07102ab08040ae412186ca038c130851d0a421f4471d87c8820b038c1b2826100e20804082812102aa14840ae87c882ab038c0908105047a066c0ca802302aa325c6858d59029e372c61e8bbf048e0e4c3db84211a910556082823d08c63562090c105047a0984038819903be33a40388201042a0476130823d00e2077c1b28521019a027c10c82270f010416071823d06ca09840388023002a04143b181df0142033410c82270eb50416071823d06ca0984038819902421f140ef811d1c52339434386850d021904335870d10a2041439487e502aa0a5a090c121047a0d941308071032a05e4346863b0d0238a413182c103ea2cc422a8c928583008c00a80a104c2038c11e82c082ab))))) (q (q (q (ReplayFast.packedGroup 6 0x142e458851d116913ce28e88c689df085410d80c9042101360268c8c89db022c054447d811a0f3207fc57b08fa15d207dc0ff01f5037606480dc8987022c105c20b0a1912be5d585c5175d11a626b84fa88bb02dc4b6445396be2e840fc8bae888711a464343f381c208ca1a6c93d1295085e1a68215842e08521f8c4bb1b19085e006821687ab090464a439b836a31fa1acc22907e20aca074c25901d1076e0a4814302ed039604581da81c30384072430389e624e4276893a859324dc49c405380a60b1e164830305aa0b1a181c30312650d2e194831d136d0b761f583e1127d0b461a584ae85730b4415c889685830b740da4203858214620cfc19f10da0d64498419f8406067a1b4c2930a9e0a3a0edc51105ee076c0f7435985aa25221a8c90109de240a123c1690a69090612382590482307a123cd09048e30ea122c24506d109862218260864726f44ae40b3864602ca19bc4b7073508665718218864f096412d8c30839b003417681cc863701bc31942838506149218cc2d5119508f6571823c85af0eec69640e581ca05da160c53110e1076e17e8290839b073428a41cf8636246a0d8c87311020b1c4c040e792c206c44ad40b381660c9c4c1409b812a026c0144047867a0fcc19b400d81ce003402389bb1235011e00680e71222011c1908ae511910206186808083630c8446940e793760034073887703b613944c182d71302181c57288d902f606c40e741db801a039c57288d90e3225e4006887702f606c416b89810c6625ea073c9bb001a0b5c0738046839f36c44bd40e7839e2b94073818306ae1a4431a81db0427042465a41db91ba0c844ca41cf8c1e182c4cd41c387162f62073c88306422152059c31b06322382023c00d01ce02cc06680470b46306a073c0cd0386011c00682d71742039c25181ab0982321c0e5853b198d07260e481d5039e31aa0e4cb6103922dda0ebc21303ae32540ea8bbc83af075c0ed8b608427347464381d91741070e0738c5d087e0b7c1a582e1008e37a40e18dfb1ca21174226841708322b6c2de41c389aa0a846e78cb708a505565a48bff03962fd2073c047019a039c0238213152a126a073cc9d012706ac60d4047801a024c02380b389ca218c00689191222183c16a83510d221c046a789148127168c02380930aa63842049c0470126084c00680cd01ce0d2c0aa84d9016505560068093008e033416b84e51bd204ac63883c102aa262c2c6898681cf0b5c0e180e706b2130c16040b3819e02ca1acc2d701ce379c160cc71078204ae6368ba2808f00340238863001a011c48c891105b62452023c35902560d2c049850b0356011c5ac815907a9011e00682c1007e011a285c093001a033416b82b487ab084c0c586171c1202ca16bc2d713020b4444042d785a60b5c43b412b8b46024c06683d4802f005c09540e792aa25dc4c5896701ce21e21efc79107bd024e04982e0892b03344a940938126160c309855508ba114a1efc57d03990c2e0a1845481270d6457282b70126003443d83df07c2244c037830a87bf26444bc82db131d024e10986cf0e36024c02885b515ce12541c1438186be0f7a0d8c87700de2442023c1b1008d055643c897702aa262a185c879130e042443c811712ed0b3619188e5063e23a2162c30b063a23ca0f5c087070102ce6f7800f0ad6016a029c0b300a60b1416688a680a707ac02944919b4e3962236c03f0d6507ae16b82d3110d04ee2cf81f90b3e07d4673408f8a162dba00ecb55072e3182006c00d0362084c09d8a9503d6018404781a7003a2dec16f401d811e07ac00781ab003a006400680cd0362084c09d8a95047a0f5638482b5856a0e5c1c98d26811f04ec0f58061011e003406681b104262a541ea82df0a6a11b4248850b072e341c0f98d5a8a1714e45c8446d827607ac00683d505be084c54a81b100c214d404780cd0b4211b41cb859e88db07d40fc8ac487ab07ac00e8019001e023c00680cd0362084c09d8a95047a1c2405683d5072e34ea1eac00d019a023c0f5801d042604ec54a800f0362006411e8709015a0e5c639437f8c2e15520f5c00d0e320dfc09d41bb99ba321c0fa8d1e811f0034109862703622ae472d85af092a032404585410162033c066813b152a0e041ea81eb00c2049c04782df0e122d642368498836317cc0dd40e78362039a15acba307222eb2047c08f05670acc28582b4827700340668543001a033409d81ab12a504ee00686170aaa084c09d80cd0b1d168e20a8e508b4316845ad81f716c116860fa81f91705167e5438c808b3b026c2c942f182860bc419d459383360b7a2c7c58f0b3a07d42c9459d970e0e5c67e458f8b3a07d42c7459d871a2e3a023c057008d04ae095833a8b2f163c2c9ccad072e2d922c7c38b071a2db22a1c5431afe0e5c5eb454387160e345f6453983e62efa097c2d705a223ea028c33d0676099429c404d99c207cc68f404794de066c29a400d9bd2163c0668047057e013c1d984c107620f1c27e853b099604bc2a1800d16de0e34657400d831a00341c6802f009a335c6bb81cb06be021420e841b0812313c6c18d7b149e0baa006c18d17ae2dfc5ee835d00a202141e78509083a10241d18b5517ca1ab401980d50019150e5c8838d19fd04be2a18c7d083610242c981910b2e0e346538cb11956) (ReplayFast.packedGroup 6 0x164260804f017a11a4628406988560ef4165405981ce2d5c01f8c630d7a0164034414789621ab435286550dc217dc2788dcc81cf0e5c631404f809e02960528c48809f00340278c170143011451e808b1c760282027c04f18ca141c1c38b57001a151c0d58bfb03ea0cfc1f6882c809f039c631838716ae013c61881d5028d013e0738c63070e2d5c0278c030396051e6f48bfa81cf0e1c5ab81d917f606ac2e6404f809e039a07cc4c10a75039e54a8c51017b0e1c1c68b56809f03e4171838716ae29fc103820f182e039c02782e5187e31946b08bfb005e02f207ccc65042a0e1c5ab8201040e305c2838de917f600bc21881f503c633b432681a5046e0b8205ec1f50a0e14a453f82e3042a083c10680e7009e0b9461f80bd03b60ec41e183c1014e317c2518c4881cf0a7411f8173003610f42a98e06817b12dc53f8c3f03b60cd419d82370b7e38640d240a587260e1c5ab40698716314201dc41d0832100c10b814702820bb40348099008203e420c814d1c6600ec20e840d1c2a222c2f885f51b3202f44a980d712e901a620f814d008202940468a3d083203f420e806905c2039a0afc28b055d039e0af82d70362039c14442d785ae146c026898c80d3155c0348419083a02341e680a68aaf03f40d343198632233a2aac21b042a14fc108451b8a36348468d85c51a3d153e09b8545806a03d46fc8dc88a73082410a4531897215e219cc54b19150b4e30782d3067114362a5847a88db13fc29d803c809f013c68b846d0716344a236c50d08da3442286c04f0a1911b60278d17072e11b45cf404f8a6214e45cf8393009e344229cc6570a63344c1c3838d173d094606e82508a3f053406e8a648a2306ac1e6450d8722345a1dac5d70ba6158c29c40e781ce0ed21dcc06b10610d2e62b834b18860ef462041f3983a0eec60c40e794a6039c2ab81f303f20ee4681450b906a01b448642f785ee215205fc55f01a602fa17bc8df11ba0b6c46c420b85ee082a0f2c50703c90d36273857281b3158406c81b30c89092e1258a3285730d3415c443b887635cc6b48c471a1e33d41af850905ca008a27ac2db128507b60f68127157113761e585e2838713741cb81c289bb36041c68bee894701140448454821f0184087448782c6285428e8a1088ff003427a800d0a1511f60c684cd00111126224898288af121c23f852a83230644004445384aa0b3a17dc56f194908d60cb80630051024604880e105f608d2152c20f0549110e111843b887635c42598d6e887712ac2568d7281cf07cc0fc8cf4816702cc073443988722e6c1c88b9888730e5c1c98d0c87ab35bc166c3971795039e16680e684870da419e42418482090c1ea440b801a13fa0bbc21702ed0fc610b81da82c3068c5ea83f0818f058406344038a62029a1ebc24517090e6e5f883c517d50d2e1e283bb18a50b361a582cc86bb0d6c1ae8d5e86ef206c42c40eb842203ac02f40b5816a0dda004c3bd001109160fb8244864f115c201432585da00343fb426b897e09aa011c24b0045095e19285188417082c30142518db2299a095c12b11b5093e1cd80c2849b0c9c126824f04ae2fd2127c251049e2fea193c443064e323c12e8bf2849b094c1268255187d0c364138825107e0c34415439d918a217419088a4860328b4190890685fb31fc54a82fc817b02f41ee42d185a20e441c98bee81f3051c07c42fd87b20f5c06084dc85a32f341cb8d70858f0b0c6fb42978a661b6a05ec0bd052d0b1618082ff0be22262161c1290871073e169885e83772a146378d65071e35c20d4c51105fa0e7421e416d87820edc6a1412b858a2cd447b40fb8cb2193a074c2c3139902ee2e2847c807b00f4043c541042900f605d803d010e0b1c30b845b08ee05ac0b48e3b0aa210fc62e82150422235c074833d087609c4156859481d303a4718827081d3073c251403d9bd2185c22d83cd1c7600342a88c5d08b611dc0b6816b05da111410a80fb0079021e04380bb801a384c0534087810e014c0d4812b18e2185c21f855108b611dc0b6816b079a023471d83b118ba003417682150376084428688d706de1a8c32a80bb168e03a419e82f704e2375c2bf82d10b2903a65af845301d22e82043ce13010e057600680a6810f185c2a88c5d001a0bb422d847702d605b46f48087088a085407dc21102ba03ec4d08dce810f116c30b847702d60f340068551007b37a40468069042a021c14982111c06102c01e43179c7a029a0e7c317121a073c488451b958e34fc2e48d368823141c208447d88fa0dba28cc85711d6216428ac2c311f50c96194831d0a310c5e1928935062e248a1bec37d067909ee13d8a3685af145428d83c505ad03e607c814100ba00a228acd291a6e0ee4697440388063662192c325063e247a23ecdc5020906ee0b58169083211f438b404d809a14540dd451b9a4a0ef46914411896e10440d243499762097c5a341eb87822eca0e6c00d05da0d2428f85f9039a15a418041c19b2e07040f5819a8573245c48d851b1225080e28c82b90405150630b86fc837f06fc10a445187ba030422840fb8116235c07d852c8a7326840cc40c38a8a030c1084087888a135c70084fd010e12fc03482928a6b081c10a4421879a0234210453188fa01a2047c5a1011d14560fb81f918e914360188035168d)) (q (ReplayFast.packedGroup 6 0x2fac1cd84b50a9d051611183870502297c00280491bce143c0f88de90916123422e814514f606ea111c1e3038208dc2af84b30b8e088c128c6f10af1088e0e082230005078e002804903820e1c001828117e22f2c0f18b9103e61b1c31582238cda092c10fc2e30061078e140838717e2000c0028049179607042af8279177e08dc172824b0cea19b4021862f0de21b1c2988135026e0ca45f481e3146a2f720f9c13503e106f62e384b3038200141c3800304f2099c11b8245170a37a411f81bc8113022451a82ff17be0eec4b841f1808613b20e0c0430cde099c1c381ab087104162f088d6800b0e1c1408105000a07040d58bcc83830e5c6f48105000a0a040d58d70800b07c41cb8387020a07c4256821f035609e45d985c70a9608dc13380031bd207cc00282230dc211045cc855f03260f240e08bc5099e0d7c30d42238762148c28283c9178900165cc855f01a6171c1d883cd178e023438780bf048a1bc437a800516421b8c365826e843f06ac0f88105070e0b320f8c1051bd207c40d58d6e83e304146f4838703e206ac5e441f1800600b4259810503e637a413c8267046e07c405f85c70356351a0f8c02d0966343468485c70ada102468a410583e637a41d883870006099c10f8dbd0d4618c4363825104ce000c10f81f3076236f435186310d8e0e1c0828395173904160f88003043e0ec46de869d0dc61a7c3758de90502088c11b85c70af212142a5810483e337a41b581f0843f37a4140836b043b0e1c16841f39bd20e1c14081ab05a2087415b82370502099c13c8003070e37a40d581f308860ec410f825187262e6a10fcdbd0d3e1bac35186310d3619b4069855f07ca092c05e8e5902ca14c46ad860702f61714531862d062908760d5839103e737a41c3828105a237a41c382670872000c0f98137050237a4133827f043a087c6b68d6f19aa0f240918d63099a0e6421d421f83e608740018137050237a422183b10b8e087c6b58cd30792359c128839919e5087e0f98003026e064c2af821d072e07061408de908860ec41c38bc717962f245bc83c90a96171c0918bc51786070428284cd043d08762af8193000604dc1408de908860ec41c3821d178e2f2c5e483c90a96171c2678bc506be141410fc64b0dc2148a10ecde9043a0e5c6b7421d800604dc1408de908860ec42e383971ad60f246b3825119e6022c6f3848d03de0b8c38841f39bd207c61c38279183506f60c9837b017e157c002802d0af22f2c5e28bc90dd609142828b850912133c1cc8b7882b712cc25c8d48819709140f18d68817b12e4069855f0439000e6f4800304fe0e1c00e407399060e5c05e4031894e379a001c1ab1bd2000c021828104fe013c0de85c7006212cc13382370196056c0ed81f30326157c039808b0a1e379c054800d091a04d446b82e30a020cac48d87a913321a2428b84e880e7157c2e384b3046e07c46208c0b0dbe0b9414480730dc21bc41a68d7883e30eec1228c0e82b7032c10f8003050209fc02781bd0b8e00c4133823704fa07c40ad828283e3301460781f1181509f602182671bce02244c6848d04fa235a065c28104f2098c06541f18abe171c259861d03e10a0e13f82670506307a0adc5c70966141c0ad86e1051333b4336828884a30b941fd40cb8762000c140827f009e06f42e3803104f2099c06582c1188a0e4c12842c180620a0413f804f037a171c13382370582157c14142c1896614ac37286eb0f521e946e8857309d6246a065c5030a0a141c62a8c0f0a96022c31388d71332003437e8d9101950a262af8482843f087c0018510843f09e4140800304fe06f401881ab0bc6013c2e3834b1319000e046828104fe013c0de85c7006212cc1338237043e0ec41e483c700060a0c2af85790dea1b8c286428387223062001c27f04ce0a24140827f009e06f42e38031096608dc2af82450af21bc437a86e308ae14ac2408de918b630546228367000609ba10fc1bd050209fc027827904ce08fc10f8283048a0a266f48c1e850737a460a421f8a96099c13c823f011a06f4018828104fe013c11b821f0356372c60c83931689087e2e384b30abe09142bc825d0de21bd428186b50dc616d423d8429043e304421783c31825097625982830af108fe28982c111ad06f613f82790163010c0d5866f18660e4461d403184fe09e401880b11bd230ea058c27f04f200c4058813f870e2d22058c1ab072a30ca018c23f050209fc02784b304ce08dc2e381ab073200c46008c19016237a42af8201188a0e1c5a581bd0c42196a018c28104fe013c13380310abe04fa018c27f04ce00c409fcde9183e0e1c1ca8b44806309741ca828104fe013c11b825d00620d9c11f85c7096637a46f38c5b091a235c17185790de21be433686a10bfa2afc62c813f18a909761c88de904a309fc1c38b52847f09fc13c81ab1bd208fc12881f7072230ca128c27f04a20e1c5a1425184fe06ac60582791bd20e5411fcc3b03ee305202bc00d05ba0b2201fc03f00ad089600181a483b70edc0ed41e384ba034c2af822483b713dc1e184151b0905f62f8817c83830d7c1ae41b1842e09420d4c197038102ee1e280ba82fb17ec0d4417382f605f40bf881c81cf039c695838d1759039e1c58397174902f65a98391169502962a5833e80b306ac147404f814a) (q (ReplayFast.packedGroup 6 0x102c29d83b3008a08542aa805f01d605c40b58216800f13040038045083a0a4c204853b09fe13f400684d309aa041401c821d0db2017c10a403f97ba07d45c440398a5a317446b403581ca0412005cd37025a3232004c039184610d401c8c23018e00e4611800b09820afc61784fd001600e461184cb09b200240c78bfc801700e46118c2f00160f0c20a8c2a801705945f98c2d185e00e461181b9091a002c1e38c27006a1a6460380a5007e2d1a01ac16517e600e4611803517f9002e01c8c23037212340b28bf3185e01140ec81f503f2301c61084ed147a1a6446b8331001a002c15c41d9985a00e461181b9098a013c617854b082a2624615815914d506e601c8c231b6600e461183cb185630b40b28bf3185e0e1c5a381d9005e106c204804f044a10b46144165807206ac611410b897e381a01cc03907262d1a01cc0390d660e146124035985a133c6178397168e102420d8c29009e06e40c6800987960f1c6158009184d004e17788d7011608bc24e8035046629e40b28013021604fc1b64225833a0e5c05f40a58a1207640fa83b7014902fe11280bf069108965af899d1681036e02080db046903a644682d501d107ce41d89e2801f003c00c81bf0479061e0c38e3301c6026a0aec9c303e5009e0ae8901044a240c47f858d119a0d442b887070d2e23dc112802710b508961bc89028447096c25d855d075210ac37886fb0d6a195411283fc843f0034476885d057623e210ec151065a0ccc1634217923a1b62104c4cd17a503ee25b82eb0b8a03ea0f4c02f17c504b601982eb0ca618bc32686b504be04b46db84471b7502fe12980be827b12e46e44035841207a200dc2ab09c2071c00d813c805700ac01a420b805616020f9c02b0c8d07c601585ee83d700ac36b41e59a6e152c69a41ad850e06b20f1c32312be26e429089c882b305646eb41738bf60eb41ed40ab883602aa0b0c6d302c102ae05581eb03c902ae0f8846103c60dc470e82ed0c2a1774055847709b210740b582df035615540b9828e83e30dc40f28e1d05da118430a81eb0bc624a4055847709b2091a0f5ca750741079670e821a83c71194230861504c60cd42d985dc838317cc70841bd842e147a0ddc2170769068610b820a81bb085c06e4091842e02420c9c217054905f610b845882e7085c0be4165842e0fca070c21701c1056e10b830a82ab085c27c4145842e14ba02dc21700b502d610b80b4827f085c22a405d842e017209ec217087904de10b8af2820f085c4d04105842e37ea07ac2171991036e10b80da81bf20bc1f4892e817f0954027408186260bdc0408448816309a417040038522000c14640898a7a380c2284079811230cc05f8c3b098214ec0448c33008a01e405880cb878e037a058cc37016202fc61d8089186601142608bf500f230f41cf80cb03ea302403e857708e2384c0c480d70209032e0448c33017e30ec260839f187230f41c38b4901622fd40178155096e068432786e307f21714063c41b009d018e0318238817f02fc1cb8b48817f02246198079071619a461a4089872604fa03cc0cd00f200345a48089098213ec26b838d186902265a48397187501e66198393019a2d22035c06b0c6e18a406389ca8097111c08f817f1c4d00d61a382968063000c0d3402382e62c741bb400b80f22ff2002c06d00de207a001cde90382041c2af8089000600d40168005046e012c25985c70356032c0188395001602fc2bc81350de207c433686b519e2092c188854b04ba140c36f85b5011a26942148db719dd002e2e384b30abe07dc172850704960a2433886e10de2197c292857303ca139c0058022817b00344364031817a00c2065c5c7096604dc05f40bd83560224083804b0b8e0704002838700060dec122813503e22c82018c089020e012c2e384b30382157c00182370062092c3368250806306ac04481c105c60b940188cf2809706ac02181070382001400180cb009601fc05e824b0cea18bc13a40bd8382022401a82e305ca00c41ca8d068097041c0018089006a00b40e080d3046e0e2405e804b01ea19b41f2824b052a0b9410f8cff1b2e331207ac02d0c56019c07940bd86b6034c0c983430c3218ac37886730179032e0018107038203d4125866d0502110c0448035000a08dc06540f58112070417182e5006233d2065c0430abe00b4069862b0de203d42bc8135026e0ca40f88d6d19ea28d4065410783560a046f4821c811300141c382791bd2012460d4035800607040698005070e09e41338281046e01240f180891782056c5d98035047e07c45db8135037500d61c38005009209e40448bb303c60a045e08003006a08dc0e0855f06ce0d6c0ad8a4b149a034c0c982b71706141c0a28dbd02ca151434d869f02f619b432586eb07ca092c2bc810705d20b9c2e1813d0b2218f431c867d0dae134414d414583c609e40448387000a01240f5408983c60014024800303820e1c1408145037a2f341e08387050209e400180050382078c0a281bd046e01245e680d304ce022425a854483770eec2a24089837a08dc09a8b9305ca034c02481bb179a07dc0218088837b012411b855f0b8e0f5c01a836706f609142988135171a1be402186a1157e28d45c4414583c6001402480030382034c1c38281046e05140dd85c703e60dec0de41bb979a) (ReplayFast.packedGroup 6 0x2a5405b81c5019e010406d8061026d04ee4938852819735ac1cb8bc681370e4c1c883bf17cd01fe06682b5125a00341f5819e80cb02e41fb83e31bfe01fc38480530942026a017c387005e053c10d402f9836053c6ad8153005e04ec2a08156805f04ec6ad854700ca32545de802f19ce032c20e824082af053c0f6805e827701946ad81570276130c1bf4157829e356c0a98157014a35420abc065192a356c2a38bbd0a0a0cfc0eb8c9d0cce127a0a9c0a503b501960328387177901960328092829f054c1c38157193a053c1c3849b00260f1c0914157829e019c64a814f082a106c6ab8d5d025a10246aa41538356053e5fb80cd177905360f78554810b0034176808482930ec4009412f8796004a07ec0fd025e0c620a3c00d130a03920a0c3c7002504a611b810c824b0a140de40ab8066032a044c41b082e0e1c25f84ff08da14ec712816904d5007e00f84d91b9e007c0068e130c26029c29d84c101560a2c04440ab86c6119c21085dc803f02ac2a8800d18ba0b8400f88d70aaa05ac2328316803f0cbc00f40ab870e00f405582be822f37540d2410d812206c2085c5490b8207c2083c37d067503f642c81cf10a503de04889d4817b086c05e804a80f7254c24a807a81d708a400140e590fe264c4bf82db132d036646184f31101013e027859b17da044c630404f809e044c5f8405d82c6017203ac16d00e902f600680bd09ea24c205ac08b0341024601d80fd029a053c0a0809f030e02d408682d8801f003c10c40219bd2021a00fc01f001a029c13880f70b6638fc2c58613001a0bb41e483a1020e024410a81e70399006e2f9801a80230044010403f8c2200fa060c03703d1023e0b8808e81530a14143804e8147063c06c406180c206a204dc22902bd024625f81ba811f059c048407f80a61c2411482ac80bb121c4c5404b80ba25241f783eb106624ec70e809f0095017602e88cf08ca253471d893b1266003441981851232148418f8e17133e251a02ec9191266003418e805d12760fb4419405d801a116c437807b128a042400685851c76233c41983e9022e250415b88e31596251c1458537007a02ac4a6404b929a24cc467894907ce25041f5893b11c614dc4a3402b814622d404788b10e960fbc1f3881f1156062c05c889f0096009c22f8dc3115a17c42fa8df507ba0dd4145805d036a00ac184830f060a226a02ec129064e017404d402b916616341a0808f1162028c45a8609115e093c2d38885005614cc36281eb084e1a340ab807e8097023c45883ef103e22cc1f388ab0172028c45a817906421a4402586c30e0222bc2268dc30be617d41ee8125115a0dd414588910b1a077c21382b71601028e43c889f011e22c4232802713621a4438088b3115a24b40ef408f811e227c006881f030a22cc43584e505a61634456408f801a207c1f48719115502161ef83a080bf022c57840218042022c02f407f86aa377c01f407d97460f045d740778312118c0a94067883a01e2031c2d5092501660ce81c903aa0adc0eb805909b2038c03384bf00c6094c11d8079172e159c13b8d93055606642dc81050215018e5df819d00ee042c2a3806280cf07540ce81c9056e075c02c8bc104aa019a031cbb3078200dc20884a500c62e0a03bc535011d019e5df8bb3033a0f0423c808f00c6129202cc2bf13462f0412a8007078e0f2c26e8bb705fa2efc5dd85c513820f3c2718bb48093181c6d84005800a0ee4435403f8c1e182c517400b801634ca016c09503360fc2009c01300ee0002009c0cd0003006420a8db30812123400080130586366404683ab0bf60f4c05240138032106c20e84150812000423280c1057e004c0168045014605240a181351b6612a4245804908ee222c2fa896f0b2e070c02c846b04be074c0f1853500b600fa02ccb51071a3132016cdb3091a16d400c841b083a1054000846501820afc23883d91116126c0e185c700f9004e6d9848d0032106c20e84150812000423281350182012415f8045002611c42bb806700b2033c2f088d7005901660c4817c802736cc24680190836107420a8409000211940608049057e01fc02c813500ce0884009802c80ff04d419688d700ce00b64b78597038607d42e2870b005a2d0a033c1c30b8a0f0c4c640599116078a000c0011b72029a01fc4ef038e0a8c15480588003269c0608db30952102420a841d0836012415f8045003225bc276800100ce00fc5b58b6d16e22d9c5ad8b65099a064201fc033007e2fac5ef8bef172602141de842b03ea051c1d2403f8066157412f803f17ce2f6c5c681f504120e0201fc25f0aba1c3c37886fb0d6a19540f0803f0dd9019e0278b4116a22d3c5a9847d1699000627680a7015201fc2cb81c3000200b41c68c4b189a30342e28068805b07d41c68c0c800300bc0c6836101aa097c000847f00de019c30f81608003063401681a50c9a194c1a1862f00ce0002060c2bf0032150a005cc2f001634fa051c15b029205f200cc2f51b66122c1c180c1003229ec2468415008a107405483f10312028c23b85b501c903a601981f904b21662072c5f507b5032e0fa8410818f03a40f940a5808a032a03ec03907ce23145008a2f05b628b201cc8bb13f2288c16d8a1c806b1b6403e805e800f10740d584c109fe13f426a80350812130427e84d3000e)))) (q (q (ReplayFast.packedGroup 6 0x38c00082e105be009c1ac812a804f000416f82270566020200ec0010026011404b82df0102164c15940178002004416f8535001a0a7416280810049003600883091b86181400082b7019a003419e826505be085400b8ae70026102c00d802b0606002c24a8365057201741ba828b1c9601bc0788103024227aa00dc0cd0136002c1e180ca802f080403880c9013a089c09f801709be09ca008c01b07d6102c008801d0002033420a8419082e0bec005814b00e60b442a580c104be0cf419d826505c610e412586750ce61a843288dbd03461bb45e481f503962c8429a8cd28037003422d844d0036009c00083e1005202e4202817305be08542398193049d00a650f8a210a6e27d2013c01108b6009c00082b706120034485885d11f2060c381868f0cc60394290826103fa24240ee80508023116c00840258816003a00dc02713da284c29b8a0e80230044205800f0036000415b800d073a060c01f83570d2218d405e82130601006e008800d0816003c50088f906520392008c01107d6102c4f88027001e0ca44bb401187d6009c205800f063a0c844c6400f819a00b41cb802e800300040d580cd009e003427f8001003a03340068c1b001e08b41ff83eb07ea387404f8256801f000400e80cd1836010c03f8e1d013e025c0e0800f0165002e066800b07222aea005c0cd07a9000600580010836003427f828b0929000600684ff019a0044000801b00a60ad200dc0110016062c10a820f00520a3c1498041004a0cbc00d8154808308541078535019a000400684ff01920bc46618d97092900a60668001001a13fc00580410929004600684ff0192002c04b80290022010420e84948053027c70e800d09fe0334029833d01661262008c09d1c3a002c0cb818b051e0a4c070802905e2016a005c00b008e003402a8057191208541e984ef0022019202ac09d012e384438485f30479002e023800d081602f402a841b0812107420a8009001607942a583391a7a04b46984055819a013e20582b4808f033400684ff16b100de1f489f6805b00dc016809316c100de0168de916c100b6525804f09ca018c5d98037177e0f040168ba101122f040238bbb027a171434f86eb04922e5c058807904be1c3c07f84850ab2156c05d854d0a92082a023c441009e018c5d98bbf078200b45d08089178212f401b819d149601641e48bb70a0a019c02a836f16ee1a6c35186a10cda1a9435a8631010a01e412f80a30a8a03cc0bd8083021219ec02340a381aa011a041c0a30236020c0ae40a38a0a0e941d1811f07a20572050c66d01a60f942af81b304dd021625e835b021a02c411b8b97081e0b3c0518bb880cf0f045568079025211e202cc04f09fe003422f80a6805b013c016805900c6114c5d94063809e06740228bbf00c6168404580891782001c0338a3d00be02941e584dd177610742e2807908e2097c1f1883907d22702033c013001a013c5df80630112001c5e0819d0b42130c1e583c709ba027c5dd8df501ba171403c825f13920f9c4e04063809e02245e08013096e0f2c1e38bbb176e171403183f8809f013c60d80850142019c017804f18362efc2a5819d01ca011451e80a501ee01541d883cb176e01e464e8bbb0a0a03ec1a740a9824e01da050c02f177e152c0ce81d7017a013c60d80858142019e0178bbf0a960034072800d005e2efc2a5819d00aa327405e404f98362efc5c1802f0a960524033841f009e02ac03c4067805e2e0c0ce85a10a9605245e084b10a0e149c031c6e90caa1bb403340558a6a1682027c387069e097c0334047880e2ee2016c0891781007e00f800d14d1007e016801f02b100b60448084803b36e40ca80430192011c0d38195098e010c06480cf024a0074171833b02a2050c0d5809501b637a40d5807a803b032402180b7032a0074196802d018d007605b800d06120674031816f009e007405480d1020e162402a85a50a320ffc304851d03fe199438986930ba205e422388a281a337a405b8309033a0e6411680d102762162068c1dd019a00340fd86650d2605e4452851d03a221a2054c8a9112e0af4463401d80c6013c05b801d0405013e0b78de90192010c01880cd032a089c0cd84ed011a16242fc85fb055e06ac24b401d80c608dc0928de9098e02dc28c80cd0152013c00e80d101de043c6308b55071e313a027c51d12d50076027801d02260452054c00d07fd018e19d8237024a37a40678043098e02dc01880cd061206740ca813f023204c400b80d901ea018c054820301fa0bdc10f851d003903f6006817b027218fc2d686650d1e05e407e89650e3a274a07ec17b027218fc3328643001a0ffc30480fd03fe112c4be40fd8c120d14085854b0532307a031c0fd00c6280c15d89de81fb044c066819d01fa0444077814f009e04520a7c00d12d614741ff4115973a2fb45f884db095a1242088c51511d503f608882bb05aa182c07e82f7043e14746ee40fd8a6e276a07ac1bf0559036600680d9114a231442e85371181036602a800d01ea22a443086110c9226c40bf84410d22377423b87010a9603642f981150562225a07ac6090a3a07fc33287130d2603d442c8847114503d64d880fc80ab0bdc43e88770a6e220a023c26d00aa0cf4023848f005a08c206dc0f5084902de06681ab006201866f482b48083) (ReplayFast.packedGroup 5 0x4a013c0431512012a010c01f0012021c2a88553004a00bc21f803b01120082012c02b0676085426f82f900a20842010c17708ea26d2007c2e10013384c10a800f001200ac01d8021003e009401e82070a8202242b2824306d20134126803e804b085429f800f008a050401a80f90246039a007c03b0042007c10a870900a60da404485408013019402c8ba300c2002400784af0065003e02c8ba3175e003c282805a801f003c012805f16be01645d18baf175a152c01384ab00ba148c374865505d600ce20d8bb0804f14d408e402580b22e8c01281ab16bd00960ce8059174601840448bb1095e2ebc259800f004a011c0278009017e04d4019856d00d5003e007803b0011003e02c8ba30836009c5af803301da2ebc25b8b8100c201745d880bf095e003a013cb81004a018401384af098e2ec2013c0591746016c01280591746009c03181ad1761018e5d7850700ba12cc291854b1bd22eb2013c0611756017402c8ba30dc21a94057842b00d500960308bab00b22e8c5d7802d0b96018c5d38067176212cc0138025170207dc034806b88122ea2013c067176201645d18baf00c62e9c0308bab005a2d7c07481f90012088c2098ba8804b0184032806b004a009c2bb80a9157201dc70a82071c6a023a035c059174613240338003035d019e02c8ba3175e018c5d38061175600b42628067001203a46f38b5e80cf01642118ba280cb016420e8ba280c701640a08ba280c301640978ba280bf01640d58ba280bb01645d18baf076e016e0a08ba680b32ebc01d836b00c20164056853500b202b45af81f9005a022c03e8009174612d41ad803d16ea0ad40448bb1017e36f4167869b0142035c0db8b9480b32d7c15a808917622e8c00483c11559015e71284fe805304ac1f68028806300c42374055830201aa028c1930289006e00c820500350006000814c809f000402f4035800200d2023c0010dcd010e00080de80470004011403b800200ea020c0010aa900fe000850a805f000436c400580020012015c001088900a6000830c804f00041a940258002143a00ec0010189006e00080a68033000410d40178002210200ac001109d004e00088228023000440e400d8002210a005c845000300041d8800d0816117c009801a8003003404f80150022004c205807b004a00040668019001600c40a581f9028d0046006846502a2370c2f880170192004200bc071064a1f5c3ca87fd0202332c3e440158172005c00a8010802f0004006809108ca117c2008025024e09ea008c00d07e202542ce8000801f07d408b8336801b36e400b800d01c600446e185f10be6102c007801d0036)) (q (ReplayFast.packedGroup 3 0x5dc0998105086610dc1e6400d8016021c004803b003e05ac02b8c5d087e022417082df000608a415081050b7a113c006899f0051003e043800b0012317401d808905c20b7c01882150006030c11488d6801b00b4002837300e9002e00d8e3b0012003c1328215003e0cec005817102ea14e4106830705e60b7a005c009010e154c16f800b0a520a9c05a804080170024043801f0aa2154c01280230676006c18484e5056e05dc23a83cd00420e9c6f08587004e008c009800b002a005c006831b00210056005806d07d227cc01c80491141002e01b800a8027007454486910d2a18d4009805504260052009c8b907d2) (q (ReplayFast.packedGroup 2 0x317401d8089003e00046f68e1305c20b7c0018229005200b403a80048003003400580870012317401d80890022026417082df006203ac0004011801e021c005800918ba00ec044801108ea0b8416f83cd000602341d782a106e60412008c00d0016021c01d800901120b8416f8003053e08a411582a1026e) (ReplayFast.packedGroup 0 0x320e1c00480870112000400382e08003003c043800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18763 : (runProg 6 (evenMask 217) (s18763,get4 s18763 0) p18763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h70 h84 h86 h88 h96 h104 h106 h108 h112 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s18763 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4628 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1129,(R Z5751 u96 96),Z1129,Z1129⟩,⟨(R u106 Z2115 106),Z7058,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4950 u76 76) u86 86) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1329,Z6167,Z1329,Z1329⟩,⟨(R u49 Z2514 49),Z7199,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3589⟩,⟨⟨(R Z506 u76 76),Z5162,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1495,Z6558,Z1495,Z1495⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z7460,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,Z3860⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5371 u86 86) u96 96) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1814 u100 100),Z6781,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3009,Z7795,Z3009,Z3009⟩,(R Z4218 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4745 u76 76) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1256,Z5836,Z1256,Z1256⟩,⟨(R u106 Z2179 106),Z7107,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3324⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z5004 u76 76) u96 96),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1371,(R Z6227 u118 118),Z1371,Z1371⟩,⟨(R u113 Z2536 113),Z7254,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3639⟩,⟨⟨(R u15 Z634 15),(R (R Z5233 u84 84) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1516,Z6662,Z1516,Z1516⟩,⟨Z2773,Z7642,Z2773,Z2773⟩,Z3886⟩,⟨⟨Z887,(R Z5420 u96 96),Z887,Z887⟩,⟨Z1892,Z6818,Z1892,Z1892⟩,(R Z3094 u44 44),(R (R Z4306 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4851 u96 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1293,Z5962,Z1293,Z1293⟩,⟨Z2348,Z7129,Z2348,Z2348⟩,Z3456⟩,⟨⟨(R u79 Z344 79),(R Z5048 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1403,Z6310,Z1403,Z1403⟩,⟨(R u113 Z2570 113),Z7296,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3716⟩,⟨⟨(R u70 Z702 70),(R (R Z5290 u84 84) u124 124),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6731,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2846 127),Z7688,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨Z961,Z5565,Z961,Z961⟩,⟨(R u40 Z1936 40),Z6838,(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z3182,Z4450⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4920 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1311,Z6027,Z1311,Z1311⟩,⟨(R u112 Z2388 112),(R Z7170 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3525⟩,⟨⟨(R u65 Z446 65),(R Z5087 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),Z6470,(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2635 113),(R Z7432 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3810⟩,⟨⟨(R u15 Z735 15),(R Z5339 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6753,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2932 49),Z7738,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4138⟩,⟨⟨Z1038,(R Z5654 u96 96),Z1038,Z1038⟩,⟨(R u40 (R u36 Z2031 36) 40),Z6870,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,(R Z3227 u118 118),(R Z4534 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4688 u107 107) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1158 88),(R Z5804 u107 107),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7071,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4970 u76 76),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1333,Z6186,Z1333,Z1333⟩,⟨(R u49 Z2524 49),Z7228,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3598⟩,⟨⟨(R u15 Z519 15),Z5184,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1500,Z6566,Z1500,Z1500⟩,⟨(R u49 Z2719 49),Z7585,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3866⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5387 u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u36 Z1822 36),Z6785,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z3019 63),(R Z7815 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4258 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4762 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1262,(R Z5856 u107 107),Z1262,Z1262⟩,⟨Z2295,Z7112,Z2295,Z2295⟩,Z3397⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R (R Z5011 u76 76) u96 96),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1381,Z6246,Z1381,Z1381⟩,⟨Z2541,Z7259,Z2541,Z2541⟩,Z3665⟩,⟨⟨(R u79 Z648 79),(R (R Z5245 u84 84) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1520,Z6670,Z1520,Z1520⟩,⟨Z2777,(R Z7650 u118 118),Z2777,Z2777⟩,(R Z4006 u96 96)⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5510 u96 96),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1911,Z6823,Z1911,Z1911⟩,(R u63 Z3128 63),(R Z4311 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4877 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1297,Z5982,Z1297,Z1297⟩,⟨Z2368,Z7136,Z2368,Z2368⟩,Z3465⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z5057 u84 84) u86 86),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1407,Z6338,Z1407,Z1407⟩,⟨(R u113 Z2577 113),Z7333,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3743⟩,⟨⟨(R u70 Z711 70),(R (R Z5310 u84 84) u124 124),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6737,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u40 Z2862 40),(R Z7695 u118 118),(R u40 Z2862 40),(R u40 Z2862 40)⟩,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨Z972,Z5585,Z972,Z972⟩,⟨(R u70 Z1959 70),Z6845,(R u70 Z1959 70),(R u70 Z1959 70)⟩,Z3196,Z4478⟩⟩,⟨⟨⟨Z158,(R (R (R Z4926 u76 76) u84 84) u96 96),Z158,Z158⟩,⟨Z1317,Z6118,Z1317,Z1317⟩,⟨(R u106 Z2392 106),Z7176,(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3538⟩,⟨⟨(R u65 Z452 65),Z5114,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1465,Z6494,Z1465,Z1465⟩,⟨Z2654,(R Z7442 u118 118),Z2654,Z2654⟩,Z3817⟩,⟨⟨(R u79 Z743 79),(R Z5347 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6758,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2953 113),(R Z7746 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4156⟩,⟨⟨(R Z1070 u86 86),(R Z5681 u107 107),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z6879 u118 118),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,(R u63 Z3237 63),(R (R Z4548 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1181,(R Z5814 u124 124),Z1181,Z1181⟩,⟨(R u106 Z2170 106),Z7076,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z237 65),(R Z4982 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1339,Z6198,Z1339,Z1339⟩,⟨(R u113 Z2528 113),Z7238,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3616⟩,⟨⟨Z577,(R (R (R Z5197 u84 84) u86 86) u96 96),Z577,Z577⟩,⟨Z1508,Z6587,Z1508,Z1508⟩,⟨(R u113 Z2744 113),Z7596,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5395 u86 86) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z6791 u118 118),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,(R u63 Z3036 63),(R (R Z4271 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4775 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1285,Z5875,Z1285,Z1285⟩,⟨Z2329,Z7117,Z2329,Z2329⟩,Z3420⟩,⟨⟨(R u15 Z317 15),(R Z5026 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1390,Z6258,Z1390,Z1390⟩,⟨(R u49 Z2545 49),Z7264,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3690⟩,⟨⟨(R u79 Z660 79),(R (R Z5265 u84 84) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,Z6698,Z1536,Z1536⟩,⟨(R u63 Z2814 63),Z7675,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4020⟩,⟨⟨Z922,Z5531,Z922,Z922⟩,⟨Z1924,Z6828,Z1924,Z1924⟩,(R u127 Z3153 127),Z4336⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4893 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1301,Z5991,Z1301,Z1301⟩,⟨(R u112 Z2377 112),Z7144,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3493⟩,⟨⟨Z406,(R Z5072 u84 84),Z406,Z406⟩,⟨Z1411,Z6410,Z1411,Z1411⟩,⟨(R u49 Z2607 49),(R Z7351 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3756⟩,⟨⟨(R u70 Z717 70),(R Z5315 u86 86),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1628 u24 24),Z6744,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u88 Z2892 88),Z7709,(R u88 Z2892 88),(R u88 Z2892 88)⟩,(R (R Z4098 u76 76) u107 107)⟩,⟨⟨Z979,(R Z5599 u96 96),Z979,Z979⟩,⟨(R u40 Z1981 40),Z6850,(R u40 Z1981 40),(R u40 Z1981 40)⟩,Z3201,Z4502⟩⟩,⟨⟨⟨Z162,(R (R Z4936 u76 76) u84 84),Z162,Z162⟩,⟨Z1321,Z6131,Z1321,Z1321⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7185,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3557⟩,⟨⟨Z471,(R Z5127 u96 96),Z471,Z471⟩,⟨Z1479,Z6522,Z1479,Z1479⟩,⟨(R u36 Z2666 36),Z7449,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3842⟩,⟨⟨(R u79 Z748 79),(R Z5354 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1755 106),Z6763,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2978,Z7767,Z2978,Z2978⟩,Z4178⟩,⟨⟨Z1075,(R Z5724 u96 96),Z1075,Z1075⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z6883 u118 118),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,(R u127 Z3248 127),Z4590⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4732 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5825 u107 107),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7097,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,Z3317⟩,⟨⟨(R u70 Z282 70),(R (R Z4991 u76 76) u96 96),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1345,Z6211,Z1345,Z1345⟩,⟨(R u113 Z2532 113),Z7247,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3620⟩,⟨⟨Z618,(R (R (R Z5206 u84 84) u86 86) u124 124),Z618,Z618⟩,⟨Z1512,(R Z6623 u118 118),Z1512,Z1512⟩,⟨Z2762,Z7633,Z2762,Z2762⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5416 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z6808,Z1871,Z1871⟩,Z3084,(R (R Z4292 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4825,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1289,Z5915,Z1289,Z1289⟩,⟨(R Z2343 u111 111),Z7124,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3451⟩,⟨⟨(R u79 Z335 79),(R (R Z5034 u76 76) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1399,Z6282,Z1399,Z1399⟩,⟨(R u49 Z2549 49),(R Z7288 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3701⟩,⟨⟨(R Z692 u6 6),(R Z5282 u84 84),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1549 u96 96),Z6706,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u127 Z2834 127),Z7684,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4046⟩,⟨⟨Z938,Z5556,Z938,Z938⟩,⟨Z1929,Z6833,Z1929,Z1929⟩,(R u127 Z3165 127),(R Z4380 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4910 u76 76) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1305,Z6019,Z1305,Z1305⟩,⟨Z2382,Z7160,Z2382,Z2382⟩,Z3500⟩,⟨⟨(R u1 Z426 1),(R (R Z5077 u86 86) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z6442 u118 118),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2624 113),Z7392,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3771⟩,⟨⟨(R u15 Z728 15),(R Z5328 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1659,Z6748,Z1659,Z1659⟩,⟨(R u49 Z2914 49),(R Z7728 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,(R Z4120 u76 76)⟩,⟨⟨Z986,(R Z5623 u124 124),Z986,Z986⟩,⟨(R (R Z2025 u104 104) u111 111),Z6855,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3219,(R Z4520 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4943 u76 76) u86 86),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1325,Z6158,Z1325,Z1325⟩,⟨(R u49 Z2509 49),Z7192,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3566⟩,⟨⟨(R u106 Z492 106),(R Z5145 u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1483,Z6539,Z1483,Z1483⟩,⟨(R (R Z2695 u84 84) u124 124),Z7455,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3848⟩,⟨⟨Z758,(R (R Z5365 u86 86) u96 96),Z758,Z758⟩,⟨(R u36 Z1773 36),Z6769,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2990 u42 42),Z7784,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4188⟩,⟨⟨Z1094,(R Z5731 u96 96),Z1094,Z1094⟩,⟨(R Z2105 u42 42),Z7050,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3253 127),Z4612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1141,(R (R Z5752 u96 96) u124 124),Z1141,Z1141⟩,⟨(R u106 Z2116 106),Z7067,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u1 Z207 1),(R (R Z4951 u76 76) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1330,Z6170,Z1330,Z1330⟩,⟨(R u49 Z2515 49),Z7218,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3591⟩,⟨⟨Z512,(R Z5163 u124 124),Z512,Z512⟩,⟨Z1496,Z6559,Z1496,Z1496⟩,⟨Z2700,(R Z7466 u118 118),Z2700,Z2700⟩,Z3861⟩,⟨⟨(R u15 Z764 15),(R (R Z5372 u86 86) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6782,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u106 Z3010 106),(R Z7796 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4749 u76 76) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1259,(R Z5837 u124 124),Z1259,Z1259⟩,⟨(R u106 Z2182 106),Z7108,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3325⟩,⟨⟨(R u70 Z295 70),(R (R Z5007 u76 76) u96 96),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1375,Z6230,Z1375,Z1375⟩,⟨(R u113 Z2537 113),(R Z7255 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3641⟩,⟨⟨(R u79 Z645 79),(R Z5234 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1517,Z6663,Z1517,Z1517⟩,⟨Z2774,Z7644,Z2774,Z2774⟩,Z3942⟩,⟨⟨Z888,Z5442,Z888,Z888⟩,⟨Z1894,Z6819,Z1894,Z1894⟩,(R Z3096 u44 44),(R (R Z4308 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4853 u96 96) u107 107),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1294,Z5963,Z1294,Z1294⟩,⟨Z2356,Z7133,Z2356,Z2356⟩,Z3458⟩,⟨⟨(R u79 Z346 79),(R (R Z5054 u76 76) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1404,Z6311,Z1404,Z1404⟩,⟨(R u113 Z2571 113),Z7304,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3719⟩,⟨⟨(R u70 Z705 70),(R (R Z5300 u84 84) u107 107),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6733,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2849 127),Z7689,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R Z965 u84 84),(R (R Z5575 u107 107) u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1938 40),Z6839,(R u40 Z1938 40),(R u40 Z1938 40)⟩,Z3188,Z4466⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1314,Z6102,Z1314,Z1314⟩,⟨(R u112 Z2389 112),Z7171,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3528⟩,⟨⟨(R u65 Z447 65),Z5102,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z6478,Z1447,Z1447⟩,⟨(R u113 Z2636 113),Z7434,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3813⟩,⟨⟨(R u15 Z737 15),(R Z5340 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6754,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2940 113),(R Z7739 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4142⟩,⟨⟨Z1045,(R (R Z5661 u96 96) u124 124),Z1045,Z1045⟩,⟨(R u40 Z2033 40),Z6871,(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R Z3228 u118 118),(R Z4536 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4692 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u88 Z1159 88),(R (R Z5805 u107 107) u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z7072,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4977 u76 76) u124 124),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1334,Z6190,Z1334,Z1334⟩,⟨(R u113 Z2525 113),Z7235,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3613⟩,⟨⟨(R u79 Z550 79),Z5191,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1502,Z6567,Z1502,Z1502⟩,⟨(R u113 Z2738 113),(R Z7586 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3868⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z5388 u86 86) u124 124),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6787,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u63 Z3023 63),(R Z7849 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4260 u86 86)⟩⟩,⟨⟨⟨Z35,Z4767,Z35,Z35⟩,⟨Z1264,(R (R Z5860 u107 107) u124 124),Z1264,Z1264⟩,⟨Z2300,Z7114,Z2300,Z2300⟩,Z3412⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R Z5021 u76 76),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1382,Z6250,Z1382,Z1382⟩,⟨(R u49 Z2542 49),Z7261,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3666⟩,⟨⟨(R u79 Z656 79),(R Z5246 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1525,Z6671,Z1525,Z1525⟩,⟨Z2778,Z7657,Z2778,Z2778⟩,(R Z4008 u96 96)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5520,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1920,Z6825,Z1920,Z1920⟩,(R u63 Z3140 63),(R Z4312 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4889 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1298,Z5985,Z1298,Z1298⟩,⟨(R (R Z2369 u42 42) u48 48),Z7137,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,Z3467⟩,⟨⟨(R u70 Z390 70),(R (R Z5062 u84 84) u96 96),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1408,Z6346,Z1408,Z1408⟩,⟨Z2594,Z7340,Z2594,Z2594⟩,Z3745⟩,⟨⟨(R u70 Z712 70),(R Z5311 u84 84),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6738,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u40 Z2871 40),Z7702,(R u40 Z2871 40),(R u40 Z2871 40)⟩,(R Z4086 u76 76)⟩,⟨⟨Z973,(R Z5586 u124 124),Z973,Z973⟩,⟨(R u70 Z1968 70),(R Z6846 u118 118),(R u70 Z1968 70),(R u70 Z1968 70)⟩,Z3197,Z4482⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4928 u76 76) u84 84),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1318,Z6122,Z1318,Z1318⟩,⟨(R u106 Z2393 106),Z7177,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3540⟩,⟨⟨Z455,(R Z5116 u96 96),Z455,Z455⟩,⟨Z1470,Z6495,Z1470,Z1470⟩,⟨Z2656,Z7444,Z2656,Z2656⟩,Z3823⟩,⟨⟨(R u79 Z744 79),(R (R Z5350 u86 86) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,Z6760,Z1712,Z1712⟩,⟨(R u113 Z2956 113),Z7763,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4158⟩,⟨⟨(R Z1071 u86 86),(R (R Z5719 u96 96) u107 107),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6880,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,(R u63 Z3242 63),(R Z4550 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4724 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1218 88),Z5815,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2171 106),Z7078,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z239 65),(R Z4988 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1340,Z6199,Z1340,Z1340⟩,⟨(R u113 Z2529 113),Z7244,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3617⟩,⟨⟨Z579,(R (R Z5199 u84 84) u86 86),Z579,Z579⟩,⟨Z1509,Z6591,Z1509,Z1509⟩,⟨(R u113 Z2745 113),Z7604,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3877⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5405 u86 86) u107 107),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6792,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R u127 Z3057 127),(R (R Z4272 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4782 u84 84) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1286,Z5887,Z1286,Z1286⟩,⟨Z2331,Z7118,Z2331,Z2331⟩,Z3432⟩,⟨⟨(R u15 Z320 15),(R (R Z5027 u76 76) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1392,Z6262,Z1392,Z1392⟩,⟨(R u49 Z2546 49),Z7268,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3694⟩,⟨⟨Z669,(R (R (R Z5266 u84 84) u96 96) u124 124),Z669,Z669⟩,⟨Z1545,Z6699,Z1545,Z1545⟩,⟨(R u63 Z2815 63),(R Z7676 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4026 u107 107)⟩,⟨⟨Z926,(R Z5533 u96 96),Z926,Z926⟩,⟨(R u40 Z1925 40),Z6829,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u127 Z3154 127),(R Z4346 u107 107)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4904 u76 76) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1302,Z6006,Z1302,Z1302⟩,⟨(R u112 Z2378 112),Z7148,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3495⟩,⟨⟨(R u1 Z414 1),(R Z5074 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,Z6411,Z1412,Z1412⟩,⟨(R u113 Z2621 113),Z7359,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3763⟩,⟨⟨Z720,(R (R Z5316 u86 86) u96 96),Z720,Z720⟩,⟨Z1629,Z6745,Z1629,Z1629⟩,⟨(R u88 Z2903 88),(R Z7710 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,(R (R Z4100 u76 76) u107 107)⟩,⟨⟨Z980,(R Z5605 u96 96),Z980,Z980⟩,⟨Z2015,Z6852,Z2015,Z2015⟩,Z3209,(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4938 u76 76) u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1322,Z6146,Z1322,Z1322⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z7186 u118 118),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,Z3559⟩,⟨⟨(R Z483 u42 42),Z5129,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1480,(R Z6526 u118 118),Z1480,Z1480⟩,⟨(R u36 Z2667 36),Z7450,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3843⟩,⟨⟨(R u79 Z749 79),(R (R Z5361 u86 86) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1761 u100 100),Z6764,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2987,(R Z7768 u118 118),Z2987,Z2987⟩,Z4180⟩,⟨⟨Z1081,(R (R Z5726 u96 96) u107 107),Z1081,Z1081⟩,⟨Z2095,Z7041,Z2095,Z2095⟩,(R u127 Z3249 127),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4733 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5826 u107 107) u124 124),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z7098,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3320⟩,⟨⟨(R u70 Z284 70),(R Z4993 u76 76),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1366,Z6218,Z1366,Z1366⟩,⟨(R u113 Z2533 113),Z7248,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3632⟩,⟨⟨(R u15 Z620 15),(R (R Z5207 u84 84) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1513,Z6627,Z1513,Z1513⟩,⟨Z2767,Z7639,Z2767,Z2767⟩,Z3882⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5417 u86 86) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,Z6815,Z1873,Z1873⟩,Z3086,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4838 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1290,(R Z5947 u118 118),Z1290,Z1290⟩,⟨(R Z2344 u111 111),Z7125,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3452⟩,⟨⟨(R u79 Z340 79),(R Z5035 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1400,(R Z6286 u118 118),Z1400,Z1400⟩,⟨(R u49 Z2550 49),(R Z7290 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3703⟩,⟨⟨Z694,(R (R Z5283 u84 84) u124 124),Z694,Z694⟩,⟨(R (R Z1550 u86 86) u96 96),Z6707,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u127 Z2837 127),(R Z7685 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4048⟩,⟨⟨Z939,(R Z5557 u124 124),Z939,Z939⟩,⟨Z1930,Z6835,Z1930,Z1930⟩,(R u127 Z3166 127),(R Z4400 u107 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4912 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1306,(R Z6022 u118 118),Z1306,Z1306⟩,⟨(R u112 (R u106 Z2385 106) 112),Z7167,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3503⟩,⟨⟨(R u65 Z434 65),(R Z5079 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),Z6446,(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2632 113),(R Z7395 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3773⟩,⟨⟨(R u15 Z730 15),(R (R Z5329 u86 86) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6749,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2917 49),(R Z7730 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩,(R Z4122 u84 84)⟩,⟨⟨Z990,(R Z5645 u124 124),Z990,Z990⟩,⟨(R (R Z2027 u104 104) u111 111),Z6859,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3222,(R Z4522 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4944 u76 76) u86 86),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1326,(R Z6162 u118 118),Z1326,Z1326⟩,⟨(R u49 Z2510 49),Z7193,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3572⟩,⟨⟨(R u106 Z495 106),(R (R Z5146 u96 96) u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1490,Z6546,Z1490,Z1490⟩,⟨(R (R Z2696 u84 84) u100 100),Z7457,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3849⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5367 u86 86) u96 96) u107 107),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1774 36),Z6775,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2991 u42 42),(R Z7785 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩,(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R (R Z1097 u6 6) u24 24),(R (R Z5738 u96 96) u107 107),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R Z2107 u42 42),Z7052,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3254 127),(R Z4616 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4648,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1153 u24 24),(R Z5790 u107 107),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2135 u107 107),Z7069,(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3264⟩,⟨⟨(R u1 Z213 1),(R Z4957 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1331,Z6174,Z1331,Z1331⟩,⟨(R u49 Z2518 49),Z7224,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3594⟩,⟨⟨(R u15 Z513 15),(R Z5178 u107 107),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1497,(R Z6562 u118 118),Z1497,Z1497⟩,⟨(R u49 Z2706 49),(R Z7484 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3863⟩,⟨⟨(R u15 Z766 15),(R Z5382 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6783,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R Z3013 u124 124),Z7812,(R Z3013 u124 124),(R Z3013 u124 124)⟩,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1260,(R Z5854 u107 107),Z1260,Z1260⟩,⟨(R u106 Z2187 106),Z7109,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3327⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R (R Z5009 u76 76) u96 96),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1376,Z6234,Z1376,Z1376⟩,⟨(R u113 Z2538 113),Z7256,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3661⟩,⟨⟨(R u79 Z646 79),(R Z5235 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1518,(R Z6666 u118 118),Z1518,Z1518⟩,⟨Z2775,Z7648,Z2775,Z2775⟩,Z3978⟩,⟨⟨Z889,(R Z5463 u96 96),Z889,Z889⟩,⟨Z1896,Z6820,Z1896,Z1896⟩,Z3124,(R Z4309 u86 86)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4857 u96 96) u124 124),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1295,Z5966,Z1295,Z1295⟩,⟨Z2357,Z7134,Z2357,Z2357⟩,Z3460⟩,⟨⟨Z353,(R Z5055 u76 76),Z353,Z353⟩,⟨Z1405,Z6326,Z1405,Z1405⟩,⟨(R u113 Z2575 113),(R Z7305 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3722⟩,⟨⟨(R u70 Z706 70),(R (R (R Z5301 u84 84) u107 107) u124 124),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6735,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2852 127),Z7693,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4062 u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z5579 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1941,Z6840,Z1941,Z1941⟩,Z3194,(R Z4470 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z4923 u76 76) u84 84),Z141,Z141⟩,⟨Z1315,Z6106,Z1315,Z1315⟩,⟨(R u112 Z2390 112),(R Z7172 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3531⟩,⟨⟨(R u65 Z449 65),(R Z5104 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R Z6486 u118 118),Z1452,Z1452⟩,⟨Z2647,Z7440,Z2647,Z2647⟩,Z3814⟩,⟨⟨(R u15 Z741 15),(R (R Z5341 u86 86) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6755,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2943 113),Z7740,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4146 u96 96)⟩,⟨⟨Z1048,(R Z5662 u96 96),Z1048,Z1048⟩,⟨(R u40 Z2034 40),(R Z6872 u118 118),(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R Z3229 u118 118),(R Z4542 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4700,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1161 88),(R Z5806 u107 107),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7073,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4979 u76 76),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1337,Z6194,Z1337,Z1337⟩,⟨(R u113 Z2526 113),(R Z7236 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3614⟩,⟨⟨(R u79 Z555 79),(R (R Z5194 u84 84) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,Z6571,Z1503,Z1503⟩,⟨(R u113 Z2739 113),Z7594,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3873⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5389 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6789,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u63 Z3024 63),(R Z7852 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4768 u84 84) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1282,(R Z5861 u107 107),Z1282,Z1282⟩,⟨Z2319,Z7115,Z2319,Z2319⟩,Z3417⟩,⟨⟨(R u15 Z308 15),(R (R Z5023 u76 76) u107 107),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,Z6254,Z1388,Z1388⟩,⟨(R u49 Z2543 49),Z7262,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3670⟩,⟨⟨(R u79 Z657 79),(R (R Z5259 u84 84) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1532,Z6691,Z1532,Z1532⟩,⟨Z2779,Z7663,Z2779,Z2779⟩,Z4014⟩,⟨⟨(R Z914 u84 84),(R Z5521 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1922,Z6826,Z1922,Z1922⟩,(R u127 Z3151 127),(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4891 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1299,Z5987,Z1299,Z1299⟩,⟨(R u112 (R u106 Z2375 106) 112),Z7141,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,Z3488⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z5064 u84 84),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1409,Z6402,Z1409,Z1409⟩,⟨(R u49 Z2597 49),(R Z7341 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3746⟩,⟨⟨(R u70 Z714 70),(R (R Z5312 u84 84) u124 124),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6739,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u40 Z2873 40),(R Z7703 u118 118),(R u40 Z2873 40),(R u40 Z2873 40)⟩,(R Z4088 u76 76)⟩,⟨⟨Z974,(R Z5587 u96 96),Z974,Z974⟩,⟨(R (R Z1971 u104 104) u118 118),Z6847,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3199,Z4494⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4934 u76 76) u84 84),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1319,Z6126,Z1319,Z1319⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7178,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3553⟩,⟨⟨Z459,Z5124,Z459,Z459⟩,⟨Z1471,Z6510,Z1471,Z1471⟩,⟨(R u36 Z2664 36),Z7445,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3830⟩,⟨⟨(R u79 Z745 79),(R Z5351 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1724 36),Z6761,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u113 Z2958 113),(R Z7764 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4160⟩,⟨⟨(R Z1072 u86 86),(R Z5722 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z6881 u118 118),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,(R u63 Z3244 63),(R Z4551 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4726,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5816 u124 124),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z7079,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u70 Z275 70),(R (R Z4989 u76 76) u124 124),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1341,Z6202,Z1341,Z1341⟩,⟨(R u113 Z2530 113),Z7245,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3618⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5202 u84 84) u86 86) u107 107),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1510,(R Z6595 u118 118),Z1510,Z1510⟩,⟨(R Z2750 u118 118),Z7620,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3879⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5407 u86 86) u107 107),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1834 36),Z6806,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u127 Z3062 127),(R Z4278 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4785 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1287,Z5891,Z1287,Z1287⟩,⟨Z2338,Z7119,Z2338,Z2338⟩,Z3434⟩,⟨⟨(R u79 Z331 79),(R Z5028 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1393,Z6270,Z1393,Z1393⟩,⟨(R u49 Z2547 49),(R Z7270 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3697⟩,⟨⟨Z671,(R (R Z5267 u84 84) u96 96),Z671,Z671⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z6702 u118 118),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u63 Z2824 63),Z7682,(R u63 Z2824 63),(R u63 Z2824 63)⟩,(R Z4028 u107 107)⟩,⟨⟨Z934,(R (R Z5540 u96 96) u124 124),Z934,Z934⟩,⟨(R u40 Z1926 40),Z6830,(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R u127 Z3162 127),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4905 u76 76) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1303,Z6007,Z1303,Z1303⟩,⟨(R u106 Z2379 106),Z7149,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3496⟩,⟨⟨(R u1 Z415 1),(R Z5075 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,Z6426,Z1413,Z1413⟩,⟨(R u113 Z2622 113),(R Z7360 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3765⟩,⟨⟨(R u15 Z726 15),(R Z5318 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),(R Z6746 u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2906 u104 104) u118 118),Z7720,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,(R Z4104 u76 76)⟩,⟨⟨Z984,(R (R Z5606 u96 96) u124 124),Z984,Z984⟩,⟨Z2016,Z6853,Z2016,Z2016⟩,Z3213,Z4510⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4939 u76 76) u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1323,Z6154,Z1323,Z1323⟩,⟨(R u112 (R u108 Z2493 108) 112),Z7190,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3560⟩,⟨⟨(R Z484 u42 42),Z5137,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1481,Z6530,Z1481,Z1481⟩,⟨Z2669,(R Z7451 u118 118),Z2669,Z2669⟩,Z3845⟩,⟨⟨(R u79 Z751 79),(R Z5362 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z6767,Z1765,Z1765⟩,⟨(R Z2988 u42 42),Z7772,(R Z2988 u42 42),(R Z2988 u42 42)⟩,(R Z4184 u124 124)⟩,⟨⟨Z1083,(R Z5729 u96 96),Z1083,Z1083⟩,⟨Z2096,Z7042,Z2096,Z2096⟩,(R u127 Z3250 127),(R Z4600 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4740 u76 76) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1235,(R Z5827 u107 107),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7099,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3322⟩,⟨⟨(R u70 Z286 70),(R (R Z5000 u76 76) u124 124),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1369,Z6219,Z1369,Z1369⟩,⟨(R u113 Z2534 113),Z7249,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3635⟩,⟨⟨(R u15 Z621 15),(R Z5223 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1514,Z6658,Z1514,Z1514⟩,⟨Z2768,Z7640,Z2768,Z2768⟩,Z3883⟩,⟨⟨Z864,Z5418,Z864,Z864⟩,⟨Z1879,(R Z6816 u118 118),Z1879,Z1879⟩,(R Z3092 u44 44),(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4843 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1291,Z5958,Z1291,Z1291⟩,⟨(R Z2345 u111 111),(R Z7126 u118 118),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3454⟩,⟨⟨(R u79 Z341 79),(R (R Z5042 u76 76) u107 107),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1401,Z6290,Z1401,Z1401⟩,⟨(R u49 Z2551 49),Z7291,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3704⟩,⟨⟨(R Z695 u6 6),(R Z5284 u84 84),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z6710 u118 118),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u127 Z2840 127),Z7686,(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4050 u76 76)⟩,⟨⟨Z940,Z5558,Z940,Z940⟩,⟨Z1932,Z6836,Z1932,Z1932⟩,Z3175,Z4420⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4918 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,(R Z6023 u118 118),Z1307,Z1307⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z7168 u118 118),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3517⟩,⟨⟨(R u65 Z437 65),(R (R Z5082 u86 86) u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z6450,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2633 113),Z7423,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3774⟩,⟨⟨(R u15 Z731 15),(R Z5331 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6751,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2920 49),Z7731,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4126 u86 86)⟩,⟨⟨Z1023,(R Z5650 u124 124),Z1023,Z1023⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6861 u118 118),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R Z3224 u118 118),(R Z4524 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4947 u76 76) u86 86),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1327,(R Z6163 u118 118),Z1327,Z1327⟩,⟨(R u49 Z2511 49),Z7194,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3575⟩,⟨⟨(R u106 Z504 106),(R Z5147 u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1491,Z6547,Z1491,Z1491⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z7458,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,Z3854⟩,⟨⟨(R u15 Z760 15),(R (R Z5368 u86 86) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1812 u100 100) u107 107),Z6776,(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨(R u106 Z2997 106),(R Z7792 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4206 u84 84)⟩,⟨⟨(R (R Z1100 u6 6) u24 24),(R (R Z5740 u96 96) u107 107),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R Z2108 u42 42),Z7056,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3256 127),Z4618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4676 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1156 88),(R Z5802 u107 107),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z7070,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4968 u76 76) u96 96),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1332,Z6182,Z1332,Z1332⟩,⟨(R u49 Z2519 49),Z7227,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3595⟩,⟨⟨(R u15 Z518 15),(R Z5180 u107 107),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1499,(R Z6563 u118 118),Z1499,Z1499⟩,⟨(R u49 Z2707 49),(R Z7486 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3864⟩,⟨⟨(R u79 Z786 79),(R (R Z5384 u86 86) u107 107),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1821 36),Z6784,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z3018,(R Z7813 u118 118),Z3018,Z3018⟩,(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4757 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1261,(R (R Z5855 u107 107) u124 124),Z1261,Z1261⟩,⟨(R Z2214 u44 44),Z7110,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3357⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R (R Z5010 u76 76) u96 96) u124 124),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1377,Z6242,Z1377,Z1377⟩,⟨(R u113 Z2540 113),Z7257,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3663⟩,⟨⟨(R u79 Z647 79),(R (R Z5236 u84 84) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1519,(R Z6667 u118 118),Z1519,Z1519⟩,⟨Z2776,Z7649,Z2776,Z2776⟩,Z3980⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5509,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1899,Z6821,Z1899,Z1899⟩,(R u63 Z3127 63),(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4858 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1296,Z5970,Z1296,Z1296⟩,⟨Z2358,(R Z7135 u118 118),Z2358,Z2358⟩,Z3462⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R Z5056 u76 76) u124 124),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1406,Z6334,Z1406,Z1406⟩,⟨(R u113 Z2576 113),Z7332,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3739⟩,⟨⟨(R u70 Z708 70),(R (R Z5305 u84 84) u124 124),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6736,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2859,Z7694,Z2859,Z2859⟩,(R Z4068 u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z5584 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u70 Z1957 70),Z6844,(R u70 Z1957 70),(R u70 Z1957 70)⟩,Z3195,(R Z4472 u96 96)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z4924 u76 76) u84 84),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1316,Z6110,Z1316,Z1316⟩,⟨(R u106 Z2391 106),Z7173,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3536⟩,⟨⟨(R u65 Z450 65),(R Z5113 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1464,Z6490,Z1464,Z1464⟩,⟨Z2652,Z7441,Z2652,Z2652⟩,Z3816⟩,⟨⟨(R u79 Z742 79),(R Z5343 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6756,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2947 113),Z7745,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4148 u96 96)⟩,⟨⟨Z1064,Z5679,Z1064,Z1064⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6878,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,(R u63 Z3235 63),(R Z4544 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4704 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1162 88),Z5808,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2169 106),Z7074,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z232 65),(R (R Z4980 u76 76) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1338,Z6195,Z1338,Z1338⟩,⟨(R u113 Z2527 113),Z7237,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3615⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z5196 u84 84) u86 86),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1504,Z6579,Z1504,Z1504⟩,⟨(R u113 Z2743 113),(R Z7595 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5391 u86 86) u107 107),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1828 36),Z6790,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u63 Z3025 63),(R (R Z4270 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4773 u84 84) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1283,(R Z5872 u124 124),Z1283,Z1283⟩,⟨Z2326,(R Z7116 u118 118),Z2326,Z2326⟩,Z3418⟩,⟨⟨(R u15 Z314 15),(R Z5024 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1389,Z6255,Z1389,Z1389⟩,⟨(R u49 Z2544 49),(R Z7263 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3689⟩,⟨⟨(R u79 Z658 79),(R (R Z5260 u84 84) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1533,(R Z6695 u118 118),Z1533,Z1533⟩,⟨Z2806,(R Z7665 u118 118),Z2806,Z2806⟩,Z4016⟩,⟨⟨(R Z915 u86 86),(R Z5530 u124 124),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1923,(R Z6827 u118 118),Z1923,Z1923⟩,(R u127 Z3152 127),(R Z4328 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4892 u107 107) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1300,Z5990,Z1300,Z1300⟩,⟨(R u112 Z2376 112),(R Z7143 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3491⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R (R Z5071 u84 84) u124 124),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1410,Z6406,Z1410,Z1410⟩,⟨(R u49 Z2598 49),Z7350,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3747⟩,⟨⟨(R u70 Z715 70),(R Z5314 u86 86),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1627 u24 24),Z6740,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2881 u24 24),Z7708,(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R Z4092 u76 76)⟩,⟨⟨Z978,(R Z5596 u124 124),Z978,Z978⟩,⟨(R u40 Z1978 40),Z6848,(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3200,Z4496⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z4935 u76 76) u84 84) u124 124),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1320,Z6130,Z1320,Z1320⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7184,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3555⟩,⟨⟨Z460,(R Z5125 u124 124),Z460,Z460⟩,⟨Z1478,Z6518,Z1478,Z1478⟩,⟨Z2665,Z7447,Z2665,Z2665⟩,Z3832⟩,⟨⟨(R u79 Z747 79),(R (R Z5352 u86 86) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1737 u42 42),(R Z6762 u118 118),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2965,(R Z7766 u118 118),Z2965,Z2965⟩,Z4170⟩,⟨⟨(R Z1074 u86 86),(R (R Z5723 u96 96) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6882,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,(R u63 Z3247 63),(R Z4552 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4728,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5823 u107 107),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z7081,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u70 Z277 70),(R Z4990 u76 76),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1343,Z6210,Z1343,Z1343⟩,⟨(R u113 Z2531 113),(R Z7246 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3619⟩,⟨⟨(R Z590 u44 44),(R (R Z5205 u84 84) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1511,Z6599,Z1511,Z1511⟩,⟨Z2756,Z7631,Z2756,Z2756⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5415 u86 86) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z6807,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,(R (R Z3068 u107 107) u124 124),(R (R Z4290 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4824 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1288,Z5907,Z1288,Z1288⟩,⟨Z2341,Z7120,Z2341,Z2341⟩,Z3437⟩,⟨⟨(R u79 Z334 79),(R (R Z5030 u76 76) u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1394,Z6278,Z1394,Z1394⟩,⟨(R u49 Z2548 49),Z7287,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3699⟩,⟨⟨Z690,(R Z5277 u84 84),Z690,Z690⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6703 u118 118),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u63 Z2826 63),(R Z7683 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4032⟩,⟨⟨Z935,(R Z5541 u96 96),Z935,Z935⟩,⟨(R u40 Z1927 40),Z6831,(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u127 Z3163 127),Z4374⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4908 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,Z6015,Z1304,Z1304⟩,⟨(R u106 Z2381 106),(R Z7150 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3498⟩,⟨⟨(R u1 Z420 1),(R Z5076 u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1414,Z6434,Z1414,Z1414⟩,⟨(R u113 Z2623 113),(R Z7368 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3769⟩,⟨⟨(R u15 Z727 15),(R Z5327 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1631 u24 24),Z6747,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2912,Z7727,Z2912,Z2912⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨Z985,(R Z5607 u96 96),Z985,Z985⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6854 u118 118),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3215,(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4941 u76 76) u86 86) u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1324,Z6155,Z1324,Z1324⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z7191,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3561⟩,⟨⟨(R Z485 u42 42),(R Z5139 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1482,Z6535,Z1482,Z1482⟩,⟨(R (R Z2694 u100 100) u124 124),Z7453,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3847⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5364 u86 86) u96 96),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u36 Z1770 36),Z6768,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2989 u42 42),(R Z7774 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4186⟩,⟨⟨Z1085,(R (R Z5730 u96 96) u124 124),Z1085,Z1085⟩,⟨(R Z2104 u42 42),Z7044,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3252 127),Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4742 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1248,Z5829,Z1248,Z1248⟩,⟨(R u108 (R u106 Z2178 106) 108),Z7104,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3323⟩,⟨⟨(R u70 Z288 70),(R (R Z5003 u76 76) u96 96),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1370,(R Z6226 u118 118),Z1370,Z1370⟩,⟨(R u113 Z2535 113),Z7253,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3637⟩,⟨⟨(R u15 Z622 15),(R (R Z5224 u84 84) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1515,Z6659,Z1515,Z1515⟩,⟨Z2769,(R Z7641 u118 118),Z2769,Z2769⟩,Z3885⟩,⟨⟨Z886,Z5419,Z886,Z886⟩,⟨Z1880,Z6817,Z1880,Z1880⟩,Z3093,(R Z4304 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1292,Z5959,Z1292,Z1292⟩,⟨(R Z2347 u111 111),Z7127,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3455⟩,⟨⟨(R u79 Z343 79),(R (R Z5044 u76 76) u107 107),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1402,Z6298,Z1402,Z1402⟩,⟨(R u113 Z2569 113),(R Z7292 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3706⟩,⟨⟨(R Z696 u6 6),(R Z5289 u84 84),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1553,(R Z6711 u118 118),Z1553,Z1553⟩,⟨(R u127 Z2841 127),(R Z7687 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4052 u76 76)⟩,⟨⟨Z960,(R Z5564 u124 124),Z960,Z960⟩,⟨(R u40 Z1935 40),(R Z6837 u118 118),(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z3177,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4919 u76 76) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1308,Z6026,Z1308,Z1308⟩,⟨(R u112 (R u106 Z2387 106) 112),Z7169,(R u112 (R u106 Z2387 106) 112),(R u112 (R u106 Z2387 106) 112)⟩,Z3521⟩,⟨⟨(R u65 Z440 65),(R (R Z5086 u86 86) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),Z6454,(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2634 113),Z7431,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3794⟩,⟨⟨(R u15 Z732 15),(R Z5337 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6752,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2921 49),Z7733,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4136⟩,⟨⟨Z1025,(R Z5652 u124 124),Z1025,Z1025⟩,⟨(R Z2029 u111 111),Z6862,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z3225 u118 118),(R (R Z4532 u96 96) u107 107)⟩⟩,⟨⟨⟨Z194,(R (R Z4949 u76 76) u86 86),Z194,Z194⟩,⟨Z1328,Z6166,Z1328,Z1328⟩,⟨(R u49 Z2512 49),Z7198,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3578⟩,⟨⟨(R u106 Z505 106),(R Z5159 u107 107),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1494,Z6555,Z1494,Z1494⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),(R Z7459 u118 118),(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,Z3858⟩,⟨⟨(R u15 Z761 15),(R (R Z5370 u86 86) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6777 u118 118),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u106 Z3008 106),(R Z7794 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R Z4210 u84 84) u96 96)⟩,⟨⟨(R (R Z1102 u6 6) u24 24),(R (R Z5750 u96 96) u124 124),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2109,Z7057,Z2109,Z2109⟩,(R u127 Z3257 127),Z4620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18763 ok18763)
