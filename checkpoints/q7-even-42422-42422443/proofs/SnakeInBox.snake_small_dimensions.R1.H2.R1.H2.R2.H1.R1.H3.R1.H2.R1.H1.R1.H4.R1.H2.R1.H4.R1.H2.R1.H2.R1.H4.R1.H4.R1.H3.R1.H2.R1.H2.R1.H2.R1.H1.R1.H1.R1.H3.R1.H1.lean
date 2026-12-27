import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s37626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105535) (lf 9127264264) (lf 57349)) (node (lf 6936696433977169445004) (lf 100066497314840) (lf 1098997064119550008) (lf 6936696433977169445004)) (node (lf 12684992669) (lf 819740897712504856) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 117659958689846) (lf 1925349) (lf 1925349))) (node (node (lf 9740061028098951421958) (lf 3408159) (lf 108861583835156) (lf 9740061028098951421958)) (node (lf 127005875314855) (lf 1134999476013858856) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893197963) (lf 117655797940248) (lf 13893197963) (lf 13893197963)) (node (lf 131957033582760) (lf 14630518874) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 13892706443) (lf 3162443) (lf 1044949469739221028) (lf 13892706443)) (node (lf 59927477723149) (lf 927848738104918074) (lf 59927477723149) (lf 59927477723149)) (node (lf 63227757748243) (lf 6715389554328785485864) (lf 63227757748243) (lf 63227757748243)) (node (lf 13577312605488510992464) (lf 81370236092436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910035) (lf 3195253) (lf 15570108472) (lf 1677910035)) (node (lf 1107989974220161190) (lf 1135026965952036954) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571270) (lf 7600923344060025405484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 115461539381304) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1597575) (lf 8658034753) (lf 76969572335628) (lf 1597575)) (node (lf 1269911) (lf 13087211544) (lf 8707908145663846449220) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 783720896249823256) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726437) (lf 9298023806540972556346) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3424553) (lf 9002947938064399990804) (lf 9597722763)) (node (lf 31338833158153) (lf 963864889196724268) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027366541) (lf 756690507358601244) (lf 14027366541) (lf 14027366541)) (node (lf 68727060930667) (lf 1080981565830070358) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 114908697059465) (lf 3293523) (lf 108862791794726) (lf 114908697059465)) (node (lf 11142112669538808283150) (lf 105564055797824) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1744981) (lf 102265856147496) (lf 1744981) (lf 1744981)) (node (lf 1153054011597586640) (lf 778276) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 48929945346057) (lf 3506557) (lf 118760409858116) (lf 48929945346057)) (node (lf 11511308769138242289688) (lf 79171279847440) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 12691900407449987498068) (lf 981879283209945132) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16980599019) (lf 972885284470063172) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 114358605185036) (lf 4630683653)) (node (lf 6509830161) (lf 927848736091652124) (lf 6509830161) (lf 6509830161)) (node (lf 1728707) (lf 95663954444312) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611204) (lf 113262583201856) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 9887652990688889487364) (lf 3359031) (lf 458788) (lf 9887652990688889487364)) (node (lf 32438613270539) (lf 864786790463569966) (lf 32438613270539) (lf 32438613270539)) (node (lf 114912858300615) (lf 8043600157037493141532) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091621) (lf 860285394489851912) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5570224147) (lf 3318163) (lf 97867943788586) (lf 5570224147)) (node (lf 12282388627) (lf 16107724912) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771155) (lf 11275272232) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846315731) (lf 12819185706) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361555) (lf 13087211555) (lf 129756331606096) (lf 10537361555)) (node (lf 138001260109995) (lf 774698307187736592) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 7822284274044454305838) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227553852) (lf 1062960569982378058) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 10134560903) (lf 3522833) (lf 7969930265536739541004) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 864783498371137576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 12885426200) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 117661569302606) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 3473729) (lf 134148203675684) (lf 95118293049477)) (node (lf 129205167022219) (lf 878307492667850806) (lf 129205167022219) (lf 129205167022219)) (node (lf 1513271053890756686) (lf 9298023790048298139676) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7449731119) (lf 9396019212) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944596496389) (lf 3228009) (lf 7969930282029413957674) (lf 15944596496389)) (node (lf 134153036513428) (lf 963886881576763476) (lf 134153036513428) (lf 134153036513428)) (node (lf 16443416725) (lf 6863008545114027376684) (lf 16443416725) (lf 16443416725)) (node (lf 16980549845) (lf 13959299135) (lf 16980549845) (lf 16980549845))) (node (node (lf 10478020865789331144716) (lf 954870333050617872) (lf 1098986069003108408) (lf 10478020865789331144716)) (node (lf 68723570745373) (lf 9298023783451228373008) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827031) (lf 963865985822670894) (lf 1827031) (lf 1827031)) (node (lf 16980484285) (lf 666607514057605128) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 90119) (lf 2023663) (lf 114358336749576) (lf 90119)) (node (lf 778273) (lf 105564055535640) (lf 8707800054874742849596) (lf 778273)) (node (lf 9298023808194401632412) (lf 85768349646872) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1925351) (lf 138550679928886) (lf 1925351) (lf 1925351))) (node (node (lf 756683911430455428) (lf 3522847) (lf 118757188632596) (lf 756683911430455428)) (node (lf 6715398561535624495238) (lf 819749693805658147) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027415749) (lf 8053850136) (lf 14027415749) (lf 14027415749)) (node (lf 7315742795) (lf 16107044960) (lf 7315742795) (lf 7315742795))) (node (node (lf 7600842263877932630150) (lf 3342667) (lf 1044953867785797668) (lf 7600842263877932630150)) (node (lf 130303739125901) (lf 102265520914490) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438020456222074355730) (lf 7600833269868454576168) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507192107241) (lf 105013293023252) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691175955) (lf 3252619) (lf 108864268189756) (lf 3691175955)) (node (lf 35737953558569) (lf 138549404860512) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 9298023798844391161900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 882808887433527356) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335443) (lf 17249050865) (lf 972854491231846412) (lf 1335443)) (node (lf 1564823) (lf 878294296783290396) (lf 9002956972751445442630) (lf 1564823)) (node (lf 106115624304800) (lf 11543085080) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852630117) (lf 131953878499386) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3375405) (lf 91263223513124) (lf 11476787339)) (node (lf 10920940896786378440712) (lf 94568939520044) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1941701) (lf 7600833263271384809500) (lf 1941701) (lf 1941701)) (node (lf 68726792429613) (lf 1135039055815114848) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 114909770817673) (lf 3539285) (lf 129753513033766) (lf 114909770817673)) (node (lf 96218744414351) (lf 1135012670153392192) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 9297996775047603634216) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 107758515421220) (lf 7852679251) (lf 7852679251))) (node (node (lf 48932092846089) (lf 3408255) (lf 114362497499206) (lf 48932092846089)) (node (lf 67623924949035) (lf 85771570872336) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564376788) (lf 1135001672419639340) (lf 14564376788) (lf 14564376788)) (node (lf 16846315707) (lf 1062957271447494724) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221568645) (lf 3260681) (lf 129751768203276) (lf 13221568645)) (node (lf 12953329809) (lf 981891931620196380) (lf 12953329809) (lf 12953329809)) (node (lf 1459221259480481796) (lf 837769590141796376) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 12885688384) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 3211577) (lf 13556596772) (lf 86321394720907)) (node (lf 90068884478223274941366282) (lf 954870335063883822) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813078204559) (lf 7084387479601361141788) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 909832137216704520) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013707411) (lf 3473761) (lf 108863060230186) (lf 12013707411)) (node (lf 16308920467) (lf 16912769148) (lf 16308920467) (lf 16308920467)) (node (lf 14295916693) (lf 1080956277062631464) (lf 14295916693) (lf 14295916693)) (node (lf 2007157) (lf 936842187357421610) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 756694357259911184) (lf 129756465823826) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 95667175669776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794205) (lf 864786794020339758) (lf 1794205) (lf 1794205)) (node (lf 16980599029) (lf 1062963868517261392) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13355835527) (lf 3326229) (lf 882786895388770324) (lf 13355835527)) (node (lf 30239724216359) (lf 11274838056) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035941177349128326) (lf 105561169854488) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642281) (lf 13825409102) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 6346382602072256233604) (lf 3178821) (lf 945863679390810148) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 981884785264377910) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16174948559) (lf 10469769244) (lf 16174948559) (lf 16174948559)) (node (lf 16175194287) (lf 891817738975625228) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981044251920580612) (lf 3195245) (lf 103366038880306) (lf 10182981044251920580612)) (node (lf 1499191) (lf 981902379597906006) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 7822239236948668891180) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 14497079384) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914386186381) (lf 89619862126608) (lf 936859778536783928) (lf 103914386186381)) (node (lf 139101174472891) (lf 119856431841296) (lf 139101174472891) (lf 139101174472891)) (node (lf 12987084341976450662432) (lf 9298239972726016966702) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056863) (lf 74770549080072) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1106053) (lf 9445859000902036996286) (lf 134149546344456) (lf 1106053)) (node (lf 188431) (lf 113262784528408) (lf 9002920942854914785348) (lf 188431)) (node (lf 516143) (lf 774711497837576216) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 100063611977782) (lf 1990891) (lf 1990891))) (node (node (lf 92368641532038) (lf 3260709) (lf 7748434233061047418900) (lf 92368641532038)) (node (lf 8486322024707295297670) (lf 837764099630121004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663173) (lf 138546787581976) (lf 1663173) (lf 1663173)) (node (lf 16846266603) (lf 138554572243056) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361882121) (lf 3539279) (lf 1099005860212703268) (lf 44531361882121)) (node (lf 129753983303820) (lf 102265521111098) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605361377491) (lf 9297933724652820332584) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507057856721) (lf 891794096455729172) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429642899) (lf 3506553) (lf 118759872987196) (lf 14429642899)) (node (lf 66524279136297) (lf 1135039060579942512) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106603545) (lf 119858310889516) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056315) (lf 1062952873400983612) (lf 2056315) (lf 2056315)))) (node (node (node (lf 872488965) (lf 3162371) (lf 6936741460621285212172) (lf 872488965)) (node (lf 2214830105) (lf 819744752848519196) (lf 9002956978249003581520) (lf 2214830105)) (node (lf 1597507) (lf 1080958476085461016) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 8855419042361449857082) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3408175) (lf 972868784883023908) (lf 13624500363)) (node (lf 127554691580040) (lf 94568939716652) (lf 127554691580040) (lf 127554691580040)) (node (lf 1062963874826322060) (lf 7084333436405832597532) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13429788191944845590572) (lf 860264503768612872) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 936836693155233932) (lf 3473751) (lf 7231970444888118886438) (lf 936836693155233932)) (node (lf 1071961176664260774) (lf 14228676692) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 8855301938875533361192) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255332435) (lf 114355585286180) (lf 8255332435) (lf 8255332435))) (node (node (lf 84628054252200188107194376) (lf 107212852977692) (lf 115462277578826) (lf 84628054252200188107194376)) (node (lf 94905178124557991190806554) (lf 756683908678221840) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794139) (lf 7822239238048180518958) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 945864779774967878) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 882786900221427845) (lf 3244301) (lf 936825693676175372) (lf 882786900221427845)) (node (lf 319523) (lf 1080971123422527516) (lf 319523) (lf 319523)) (node (lf 14295801989) (lf 100062001020952) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 927847084408291392) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537246859) (lf 3440955) (lf 15570108452) (lf 10537246859)) (node (lf 96218878664843) (lf 1080959575597105187) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297806) (lf 8855274910680699322396) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906676909) (lf 945830694914506760) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 3162467) (lf 127554758180906) (lf 12013756563)) (node (lf 133603213598867) (lf 963883583041880142) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564368581) (lf 9298239969427482083368) (lf 14564368581) (lf 14564368581)) (node (lf 112434676557187077582389332) (lf 12819251250) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14698373275) (lf 878301992559493136) (lf 134154915053656) (lf 14698373275)) (node (lf 35738222026781) (lf 819734305072136208) (lf 35738222026781) (lf 35738222026781)) (node (lf 2072733) (lf 117659421818926) (lf 2072733) (lf 2072733)) (node (lf 141304224719085) (lf 1098993770618060882) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1122313) (lf 3522841) (lf 945837291111481364) (lf 1122313)) (node (lf 56628540137479) (lf 963862690173468712) (lf 56628540137479) (lf 56628540137479)) (node (lf 58829979639883) (lf 14630469656) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044840) (lf 14227865684) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 3154255887) (lf 3293509) (lf 1098986069003108388) (lf 3154255887)) (node (lf 24741897609229) (lf 100066497855542) (lf 24741897609229) (lf 24741897609229)) (node (lf 131955422773392) (lf 8855364982673246896156) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040911023) (lf 936853735249412108) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 3285391) (lf 118759201898546) (lf 117108525670547)) (node (lf 65424633258007) (lf 117658683899990) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 7084387488397454164012) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 15839256684) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805813397) (lf 1135014318145765392) (lf 945870276460675128) (lf 10805813397)) (node (lf 139100906021037) (lf 138548129792016) (lf 139100906021037) (lf 139100906021037)) (node (lf 876645) (lf 7822257256844736544822) (lf 876645) (lf 876645)) (node (lf 974943) (lf 972852292208590856) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1597573) (lf 8658067553) (lf 81373255860236) (lf 1597573)) (node (lf 1319067) (lf 10939531288) (lf 7969939303522319876164) (lf 1319067)) (node (lf 1564847) (lf 954855485616750616) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 8043645209526441345082) (lf 1990819) (lf 1990819))) (node (node (lf 5033271307) (lf 3211559) (lf 7969876226739257507860) (lf 5033271307)) (node (lf 57727112241189) (lf 11544059948) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663117) (lf 92369446043676) (lf 1663117) (lf 1663117)) (node (lf 16846250155) (lf 1135020364117311566) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389081661512728584) (lf 3342673) (lf 8707628905994274553894) (lf 10035389081661512728584)) (node (lf 1433647) (lf 12886237248) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 100066832859176) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837160) (lf 1044916484390510612) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 963870385950048390) (lf 3375485) (lf 108864805060676) (lf 963870385950048390)) (node (lf 66524816023577) (lf 819734300642705424) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526963769429) (lf 138550008840236) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255332411) (lf 936856487451033668) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1409392645) (lf 3260675) (lf 103363488743436) (lf 1409392645)) (node (lf 2214797329) (lf 864780749122306076) (lf 9003074085033454960744) (lf 2214797329)) (node (lf 680003) (lf 837765192095219736) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 1135009369001033786) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740152582155) (lf 3162419) (lf 936842186350477348) (lf 24740152582155)) (node (lf 1400875) (lf 1135014320024813612) (lf 1400875) (lf 1400875)) (node (lf 61028331806791) (lf 783712105122873372) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057873069) (lf 105012487553032) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1543675923) (lf 3359067) (lf 8707773021182350671910) (lf 1543675923)) (node (lf 11289668611578869858322) (lf 1597536) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12544308436063486623764) (lf 117659019165736) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443662547) (lf 127550328922148) (lf 16443662547) (lf 16443662547))) (node (node (lf 6107144219) (lf 105564055560256) (lf 134153975529546) (lf 6107144219)) (node (lf 103916399583387) (lf 6862963493724590800912) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696389844702937114) (lf 7822257252446690033710) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 68727329366077) (lf 936859779543466058) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617319431) (lf 3408145) (lf 7969840193544191967244) (lf 2617319431)) (node (lf 1400995) (lf 774711505823563816) (lf 1400995) (lf 1400995)) (node (lf 12027664488512300269574) (lf 102261024309272) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 105561170116672) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731940485) (lf 3350935) (lf 108856349229092) (lf 9731940485)) (node (lf 129204227498123) (lf 1135014320159031342) (lf 129204227498123) (lf 129204227498123)) (node (lf 62128917192783) (lf 7600923335263932383260) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 1098983321566609416) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 3342691) (lf 7674692304856976687146) (lf 1220629)) (node (lf 16443138197) (lf 1080977173353726030) (lf 16443138197) (lf 16443138197)) (node (lf 119311307415701) (lf 95669054717996) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724936103172250566740) (lf 13154902084) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 85835946946058649289785356) (lf 10939924496) (lf 9002893911361545863218) (lf 85835946946058649289785356)) (node (lf 68723570860061) (lf 105562780467216) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 138550143057966) (lf 778331) (lf 778331)) (node (lf 17249050813) (lf 630578717038575624) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 22541666230281) (lf 3473693) (lf 9002776801278559600660) (lf 22541666230281)) (node (lf 100617059377319) (lf 1080956280485314600) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328513094792527882) (lf 16912449560) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131957033582820) (lf 14362083414) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9731956871) (lf 3227975) (lf 972888576092618788) (lf 9731956871)) (node (lf 59926403964941) (lf 864793393975787578) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834460741651) (lf 1134992876326617116) (lf 47834460741651) (lf 47834460741651)) (node (lf 62129856946281) (lf 1062954524816015372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295474325) (lf 3482023) (lf 13556596792) (lf 14295474325)) (node (lf 100617327796375) (lf 119859854442586) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 8855274919476792344620) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 105015306289202) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386137229) (lf 107213658325016) (lf 972892974139195448) (lf 103914386137229)) (node (lf 16980123837) (lf 79172891050000) (lf 16980123837) (lf 16980123837)) (node (lf 942183) (lf 105565330604086) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 93467615510536) (lf 2105595) (lf 2105595)))))) (node (node (node (node (node (lf 90117) (lf 2056439) (lf 103363220307976) (lf 90117)) (node (lf 270363) (lf 107214597963800) (lf 1099008059235991608) (lf 270363)) (node (lf 16980091053) (lf 837755296490422296) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 12214599734) (lf 1990885) (lf 1990885))) (node (node (lf 9740061028098951421956) (lf 3440927) (lf 111060607123476) (lf 9740061028098951421956)) (node (lf 100617059360903) (lf 783720896249823267) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772377291) (lf 119854821228568) (lf 15772377291) (lf 15772377291)) (node (lf 131957033566376) (lf 131956025983066) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 11745222791) (lf 3195211) (lf 1062963868517138468) (lf 11745222791)) (node (lf 11068532865973856059404) (lf 963872585778118714) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438020456222141603906) (lf 6862963506918730334248) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242064) (lf 12819005460) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1677910023) (lf 3277173) (lf 15838576696) (lf 1677910023)) (node (lf 1107989974220161174) (lf 131954482479200) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191327264458147414166) (lf 864785692898099244) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 129755190755384) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1204363) (lf 8657969249) (lf 846753699786424332) (lf 1204363)) (node (lf 1269903) (lf 138549404860440) (lf 9003056050843736145988) (lf 1269903)) (node (lf 11806492703664705601568) (lf 819749693805658136) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852597349) (lf 116560715481146) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403029131) (lf 3162411) (lf 7969939277134040809492) (lf 10403029131)) (node (lf 57728185999397) (lf 963877534184423468) (lf 57728185999397) (lf 57728185999397)) (node (lf 1941713) (lf 9297915703657241051164) (lf 1941713) (lf 1941713)) (node (lf 68726792478765) (lf 117655798022230) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 88520417976457) (lf 3342675) (lf 114360350015526) (lf 88520417976457)) (node (lf 11142328850567594852390) (lf 1080969474624847936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972369477) (lf 837761896110571560) (lf 48933972369477) (lf 48933972369477)) (node (lf 1990771) (lf 105015306240036) (lf 1990771) (lf 1990771))) (node (node (lf 31337759285257) (lf 3539325) (lf 127556503011396) (lf 31337759285257)) (node (lf 1531963) (lf 79172890460176) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438565912) (lf 981879284820557868) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16980599003) (lf 972885278027612228) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 115458116829196) (lf 4630814725)) (node (lf 6510092321) (lf 954870333855924252) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 1080959575597105176) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 116561118134336) (lf 1892455) (lf 1892455))) (node (node (lf 9887652997286160605194) (lf 3424567) (lf 12616957988) (lf 9887652997286160605194)) (node (lf 58827831877675) (lf 11678277678) (lf 58827831877675) (lf 58827831877675)) (node (lf 131405666967751) (lf 8855256896282189807644) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177957) (lf 105012487716872) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570453523) (lf 3375457) (lf 11408965674) (lf 5570453523)) (node (lf 16308953267) (lf 1335416) (lf 16308953267) (lf 16308953267)) (node (lf 119311307530389) (lf 138549740404776) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846315699) (lf 105014769418282) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537361547) (lf 107212047581200) (lf 134154378182736) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 8855211853688846254096) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1794261) (lf 7896071250339426730030) (lf 1794261) (lf 1794261)) (node (lf 14020088513050675347516) (lf 945870277333106768) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208302727) (lf 3178773) (lf 9002947933666353479692) (lf 11208302727)) (node (lf 10773348921001831055364) (lf 878307491728326696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211393151111) (lf 927847081589604376) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 119860592590926) (lf 1908841) (lf 1908841))) (node (node (lf 10537246853) (lf 3506497) (lf 936852081955274788) (lf 10537246853)) (node (lf 6862972516324592599178) (lf 13087719478) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1513262256791076880) (lf 113260167282716) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194347) (lf 105012756152332) (lf 16175194347) (lf 16175194347))) (node (node (lf 46731190542357) (lf 3309929) (lf 8707800044979138199594) (lf 46731190542357)) (node (lf 16376021140) (lf 981901280086278228) (lf 16376021140) (lf 16376021140)) (node (lf 134704470204565) (lf 7084369473998944649260) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 13960208464) (lf 16443547861) (lf 16443547861))) (node (node (lf 10478020867438799912972) (lf 963877532305375248) (lf 909835981346619448) (lf 10478020867438799912972)) (node (lf 12953559227) (lf 113259361976336) (lf 12953559227) (lf 12953559227)) (node (lf 1827023) (lf 1080959575597514798) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131196) (lf 81372987424776) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 155655) (lf 2023615) (lf 118756383326216) (lf 155655)) (node (lf 221207) (lf 107215269134360) (lf 7969885260326791331908) (lf 221207)) (node (lf 532543) (lf 1080949679992307736) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 927841586850152502) (lf 1990887) (lf 1990887))) (node (node (lf 79174032212100) (lf 3178789) (lf 127553281785876) (lf 79174032212100)) (node (lf 8486322024707362447522) (lf 819749701120606252) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712331) (lf 138546787385368) (lf 1712331) (lf 1712331)) (node (lf 7315742763) (lf 983136) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3359055) (lf 1062968266563715108) (lf 1187857)) (node (lf 130304812884109) (lf 107214866743354) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410953392339) (lf 7895981175048344272936) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107217) (lf 81370236256276) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5838921751) (lf 3375481) (lf 111063291478076) (lf 5838921751)) (node (lf 35737953558553) (lf 138551552344160) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 113261241024556) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943320) (lf 909830485197799484) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 1597587) (lf 17249050817) (lf 91268860657676) (lf 1597587)) (node (lf 1564815) (lf 774708756574732316) (lf 7748569370736682729546) (lf 1564815)) (node (lf 140750441922748) (lf 927836086473162776) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693637) (lf 12483231802) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3391789) (lf 846767993437601828) (lf 13624270987)) (node (lf 128104447402121) (lf 1080958479508570156) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613965) (lf 774704904257503260) (lf 1613965) (lf 1613965)) (node (lf 13429788193594314408036) (lf 138546787582048) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 720655664502898824) (lf 3359063) (lf 909818389160460326) (lf 720655664502898824)) (node (lf 131403384971431) (lf 13825761358) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 105564391079976) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 108864469516324) (lf 7852679219) (lf 7852679219))) (node (node (lf 84628054144109948558278664) (lf 3441023) (lf 118760544075846) (lf 84628054144109948558278664)) (node (lf 94902964506261946789871642) (lf 6346436645261274316816) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564376788) (lf 1080958476622889004) (lf 14564376788) (lf 14564376788)) (node (lf 16846250203) (lf 1098986074036666436) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 10000375941) (lf 3293449) (lf 134149814779916) (lf 10000375941)) (node (lf 105563922071696) (lf 89620667432988) (lf 105563922071696) (lf 105563922071696)) (node (lf 11953940565910645915652) (lf 12214255640) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798631) (lf 131954281152576) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743115) (lf 3277113) (lf 13959299108) (lf 95117487743115)) (node (lf 90068884532266470469812234) (lf 963877534318641198) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532684431) (lf 102265050841116) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177901) (lf 909801897895477256) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161191059) (lf 3490145) (lf 111062083518506) (lf 14161191059)) (node (lf 102816619585683) (lf 16912449603) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319301) (lf 92367030583336) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867123) (lf 972882534281707562) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14698111123) (lf 774708755769425936) (lf 134154512400466) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 783705508053106704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980336797) (lf 9298023799943902789678) (lf 16980336797) (lf 16980336797)) (node (lf 16980599021) (lf 972892974609006674) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11208417415) (lf 3326231) (lf 891794094777729044) (lf 11208417415)) (node (lf 30239321546759) (lf 13087604776) (lf 30239321546759) (lf 30239321546759)) (node (lf 1035945575395639430) (lf 13825064984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820840) (lf 138552290541646) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1171471) (lf 3195205) (lf 972885277557686308) (lf 1171471)) (node (lf 8633913991695749628042) (lf 981891933365026870) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448465) (lf 131951865233436) (lf 14027448465) (lf 14027448465)) (node (lf 16040943823) (lf 891789698409218060) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981046450943836164) (lf 3244397) (lf 107764085456946) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 117658683703382) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587159) (lf 819749696624312364) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 14967046232) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684861595) (lf 1080971122617221136) (lf 945866977925742648) (lf 12684861595)) (node (lf 12685107373) (lf 9664462864) (lf 12685107373) (lf 12685107373)) (node (lf 12987084341976450596896) (lf 1135002771931463726) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007727) (lf 846751500763168776) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1138821) (lf 2105473) (lf 846751500763332616) (lf 1138821)) (node (lf 778263) (lf 117658683621400) (lf 7969930296323065118788) (lf 778263)) (node (lf 1581247) (lf 837761893560287256) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 9298239977124063477814) (lf 1925315) (lf 1925315))) (node (node (lf 92368641532036) (lf 3309861) (lf 9002812830075578630164) (lf 92368641532036)) (node (lf 1384489) (lf 878304193461829676) (lf 1384489) (lf 1384489)) (node (lf 15906463941) (lf 6715371533333206204444) (lf 15906463941) (lf 15906463941)) (node (lf 15906726091) (lf 16912449656) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035172900632860393480) (lf 3178833) (lf 1099008059235991588) (lf 10035172900632860393480)) (node (lf 1062952877763674252) (lf 107214866939962) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 120410953375891) (lf 95668786282536) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303419347153) (lf 909808494965243924) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282159239) (lf 3539321) (lf 127555966140476) (lf 12282159239)) (node (lf 66524279136281) (lf 138551552344184) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769431) (lf 11543511084) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 891820491177246788) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 7969759128750899150860) (lf 1409359877)) (node (lf 2214830097) (lf 878301993364799516) (lf 9002983999846767853648) (lf 2214830097)) (node (lf 565315) (lf 94566053412888) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 981886981401952314) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3457327) (lf 1062940778772611108) (lf 7453250302387237781643)) (node (lf 127554691580040) (lf 94566053601324) (lf 127554691580040) (lf 127554691580040)) (node (lf 1695823) (lf 95667980976156) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314358828) (lf 630578720997998600) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 936836693155233928) (lf 3490135) (lf 7453331373773036159014) (lf 936836693155233928)) (node (lf 1071961176664260750) (lf 14362894422) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610133) (lf 9298023796645367906344) (lf 64327403610133) (lf 64327403610133)) (node (lf 7718199347) (lf 115461539381284) (lf 7718199347) (lf 7718199347))) (node (node (lf 1269787) (lf 92369916026920) (lf 118760812511306) (lf 1269787)) (node (lf 103916399648939) (lf 756683910288834576) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626072694859) (lf 819750797746552878) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 1044943972181205062) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3293453) (lf 945832893065134092) (lf 1105927)) (node (lf 352291) (lf 107212853674012) (lf 352291) (lf 352291)) (node (lf 1026937276495052932) (lf 864793387331960856) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 954868682172563520) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988683) (lf 3473723) (lf 15838576676) (lf 11610988683)) (node (lf 129204361732267) (lf 1080959575597277230) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125265038) (lf 837755300651417628) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484269) (lf 972882532000006152) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161240211) (lf 3228003) (lf 129753781469226) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 981897981551394894) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443449557) (lf 6715398563727063498796) (lf 16443449557) (lf 16443449557)) (node (lf 13724936103172250681428) (lf 1564728) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 8043618171440365453450) (lf 837759150552727568) (lf 129757942218856) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 7084387473004291375120) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553096568988) (lf 11677728814) (lf 138553096568988) (lf 138553096568988)) (node (lf 17249050869) (lf 1062968266563772504) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 13745036271623) (lf 3375389) (lf 972858889278357524) (lf 13745036271623)) (node (lf 88859811084653856798556166) (lf 981877088682983464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081278475) (lf 786456) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196226605860028456) (lf 131955623329876) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5301739535) (lf 3342661) (lf 909835981346619428) (lf 5301739535)) (node (lf 59926403964965) (lf 107214598504502) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 963856088607408156) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 945860934504169484) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295408787) (lf 3375473) (lf 12616958008) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 117660831383638) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 102266124582956) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 15838576735) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914654638221) (lf 89620666875928) (lf 972891874627551288) (lf 103914654638221)) (node (lf 139100906021021) (lf 963849491537641488) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 8043618185729653817398) (lf 942181) (lf 942181)) (node (lf 909407) (lf 91268592222216) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1138823) (lf 8658067521) (lf 7231790286609372577804) (lf 1138823)) (node (lf 1319063) (lf 13087014936) (lf 9002956971651933814852) (lf 1319063)) (node (lf 1581121) (lf 92365419511832) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 864793389479493690) (lf 1597603) (lf 1597603))) (node (node (lf 2885902347) (lf 3227943) (lf 8560172037099036901396) (lf 2885902347)) (node (lf 31338833174537) (lf 11543273516) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906463885) (lf 7600815248872875294748) (lf 15906463885) (lf 15906463885)) (node (lf 15772246187) (lf 9298239990318203011150) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389081661512712200) (lf 3162451) (lf 97867675353126) (lf 10035389081661512712200)) (node (lf 25841409253391) (lf 13087801408) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929188018558074372242) (lf 819747497601056808) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1085498367919587536) (lf 1062930883168428052) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13745439023113) (lf 3391869) (lf 111063828348996) (lf 13745439023113)) (node (lf 66524279021593) (lf 864770297587499024) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332287332377) (lf 8855364991469339918380) (lf 53332287332377) (lf 53332287332377)) (node (lf 8255266875) (lf 936856481008582724) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 107761535320076) (lf 2483134469)) (node (lf 4362346521) (lf 10940022812) (lf 4362346521) (lf 4362346521)) (node (lf 1614019) (lf 864786790262095896) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1080966173204283450) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944059559941) (lf 3277107) (lf 972870983906312228) (lf 15944059559941)) (node (lf 32438747504683) (lf 878301994572759086) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556295) (lf 9297942725255005323292) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484331) (lf 74773166325768) (lf 16980484331) (lf 16980484331))) (node (node (lf 1812111379) (lf 3391835) (lf 7969930279830390702118) (lf 1812111379)) (node (lf 11289920813158002606098) (lf 16107044899) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12544308436063486509076) (lf 119858042454056) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16443662515) (lf 129749620613156) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959644179) (lf 113262784528419) (lf 115462680232016) (lf 3959644179)) (node (lf 138001394393259) (lf 7084324422609508073488) (lf 138001394393259) (lf 138001394393259)) (node (lf 14698569931) (lf 8855274920576303972398) (lf 14698569931) (lf 14698569931)) (node (lf 14020102025499227619436) (lf 945866978798223434) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 4764803079) (lf 3440913) (lf 8707709956493916209164) (lf 4764803079)) (node (lf 1466531) (lf 819747502097350696) (lf 1466531) (lf 1466531)) (node (lf 12027736546106338197510) (lf 1080966172666970136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 1135012667535917120) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293082253) (lf 3375425) (lf 111055640920100) (lf 95118293082253)) (node (lf 102816082649227) (lf 837769597188259894) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412305) (lf 864776896805077020) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584210991) (lf 76972189581324) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944596496403) (lf 3506535) (lf 7969840210036866383914) (lf 15944596496403)) (node (lf 16443220117) (lf 113262784872526) (lf 16443220117) (lf 16443220117)) (node (lf 134704738771093) (lf 783720899605282860) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980549875) (lf 13154115652) (lf 16980549875) (lf 16980549875))) (node (node (lf 10477894764999764770828) (lf 13087408144) (lf 9002956961756329164850) (lf 10477894764999764770828)) (node (lf 35738221912093) (lf 7822284257551779889168) (lf 35738221912093) (lf 35738221912093)) (node (lf 778327) (lf 9298086850338686091310) (lf 778327) (lf 778327)) (node (lf 16980549869) (lf 6272523563778688778248) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 79790579942186610048679940) (lf 3490077) (lf 9932570644) (lf 79790579942186610048679940)) (node (lf 96218610196615) (lf 1080971124227833896) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328519691862294538) (lf 113257751363608) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1080992019110461608) (lf 131955757547606) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11745239183) (lf 3260743) (lf 1098989367538040868) (lf 11745239183)) (node (lf 33538124849165) (lf 12483584058) (lf 33538124849165) (lf 33538124849165)) (node (lf 63228026200147) (lf 1080949680529866780) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129722695761) (lf 1062926485121916940) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295408773) (lf 3506545) (lf 13959299128) (lf 14295408773)) (node (lf 135801968418983) (lf 1080983770423492698) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 837764096744439852) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 1044932977064927282) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312397) (lf 94568939094040) (lf 1062964968028782648) (lf 10537312397)) (node (lf 106115557073053) (lf 1134986279256850448) (lf 106115557073053) (lf 106115557073053)) (node (lf 942187) (lf 7600923349557583544374) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 6936741458422261956616) (lf 2105591) (lf 2105591)))))) (node (node (node (node (node (lf 155653) (lf 2056431) (lf 107761266884616) (lf 155653)) (node (lf 270359) (lf 102265520603160) (lf 7674728343549600366652) (lf 270359)) (node (lf 16980091037) (lf 864776894657298456) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 131953610063926) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454791) (lf 3473695) (lf 114359142055956) (lf 92918464454791)) (node (lf 127005875364007) (lf 783720897659125804) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504331) (lf 1135026961187029016) (lf 14698504331) (lf 14698504331)) (node (lf 1925227) (lf 14630715482) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 3244363) (lf 1098992666072973348) (lf 13892706439)) (node (lf 103915460059277) (lf 963877535123947578) (lf 103915460059277) (lf 103915460059277)) (node (lf 102157552558725185994768402) (lf 7084324435803647606824) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132323209296) (lf 9932890132) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3691192343) (lf 3309941) (lf 16375513144) (lf 3691192343)) (node (lf 1107989974220062870) (lf 10939727968) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571222) (lf 8855301941074556616748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 134153237332024) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335435) (lf 8657969217) (lf 882782497342259212) (lf 1335435)) (node (lf 1564827) (lf 138551552344088) (lf 9003074065242245660740) (lf 1564827)) (node (lf 11806492703664705568800) (lf 837764092583575576) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258181) (lf 119859250413626) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3244331) (lf 9002956945263654748180) (lf 11476770955)) (node (lf 57727112224777) (lf 981879287706239020) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712269) (lf 6715389547731715719196) (lf 1712269) (lf 1712269)) (node (lf 68727060930661) (lf 1135024762163822678) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 114908697043081) (lf 3391829) (lf 118758396592166) (lf 114908697043081)) (node (lf 11142328850567594852366) (lf 105564055994432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 8855274917277769089064) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986913395) (lf 12818251812) (lf 7986913395) (lf 7986913395))) (node (node (lf 48929945329673) (lf 3359103) (lf 129755526299716) (lf 48929945329673)) (node (lf 33539064487979) (lf 6346382602065745772560) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564376788) (lf 1080958476085887020) (lf 14564376788) (lf 14564376788)) (node (lf 16980598971) (lf 1044942872669577284) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 118756651761676) (lf 9463472261)) (node (lf 10805813393) (lf 963877533110681628) (lf 10805813393) (lf 10805813393)) (node (lf 1459221260487139394) (lf 95665565057048) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449944167) (lf 117660629778496) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887652997285959254020) (lf 3506487) (lf 13153894436) (lf 9887652997285959254020)) (node (lf 32438747488267) (lf 13087653934) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858267791) (lf 819740902141902876) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823917) (lf 882810539452432392) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 3408225) (lf 103365502009386) (lf 10134659219)) (node (lf 12550824083) (lf 1597560) (lf 12550824083) (lf 12550824083)) (node (lf 14295916741) (lf 954855486422417448) (lf 14295916741) (lf 14295916741)) (node (lf 16309182643) (lf 882810541734133802) (lf 16309182643) (lf 16309182643))) (node (node (lf 12550643867) (lf 734172510832263184) (lf 118761349382226) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 774698308798349328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14698586269) (lf 8043645202929371578414) (lf 14698586269) (lf 14698586269)) (node (lf 14020102025498824900668) (lf 972891875097378896) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 9932406804) (lf 13355786375)) (node (lf 10773348923200854310916) (lf 11274616867) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575865442498) (lf 981890277923356696) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642343) (lf 13825212494) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11610988677) (lf 3522881) (lf 972880879511109668) (lf 11610988677)) (node (lf 8633913991695816810658) (lf 927848737836482614) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1513271052884099088) (lf 116558702215196) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194343) (lf 882810539720867852) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182728842672787832836) (lf 3342697) (lf 9002956957358282653738) (lf 10182728842672787832836)) (node (lf 134153036513428) (lf 116561319559252) (lf 134153036513428) (lf 134153036513428)) (node (lf 9002984002601856041108) (lf 100067101294636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513980628) (lf 13959422032) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 86322065875085) (lf 981874338628845584) (lf 936857579513495608) (lf 86322065875085)) (node (lf 106115557187757) (lf 116557896908816) (lf 106115557187757) (lf 106115557187757)) (node (lf 12987084341976450662480) (lf 95665565466670) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 1056891) (lf 7231790284410349322248) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 155659) (lf 1958111) (lf 127552476479496) (lf 155659)) (node (lf 221199) (lf 1335320) (lf 9002902928456405270596) (lf 221199)) (node (lf 516155) (lf 85769960259608) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 9298140897932261146678) (lf 1892547) (lf 1892547))) (node (node (lf 756683911430455428) (lf 3195173) (lf 129752305074196) (lf 756683911430455428)) (node (lf 8486285992611741450374) (lf 819749694678155308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906513099) (lf 131949449314328) (lf 15906513099) (lf 15906513099)) (node (lf 7181262891) (lf 16912449632) (lf 7181262891) (lf 7181262891))) (node (node (lf 9346855575561) (lf 3457359) (lf 1098997064119549988) (lf 9346855575561)) (node (lf 103365704237196) (lf 1080966176089964602) (lf 103365704237196) (lf 103365704237196)) (node (lf 133605092925651) (lf 774711501327269928) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192074449) (lf 882810540257738772) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546404981246148614) (lf 3424633) (lf 114361826410556) (lf 84023517546404981246148614)) (node (lf 66524816023607) (lf 131954482544752) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348821) (lf 116559775957036) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950812216) (lf 936852082962071612) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 7158066364012550996100) (lf 17248952513) (lf 747674507715854348) (lf 7158066364012550996100)) (node (lf 8191210140627507527822) (lf 878296495806578716) (lf 7969930299621600002122) (lf 8191210140627507527822)) (node (lf 1153027620231151776) (lf 963864884028997656) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315693605) (lf 138550948364346) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476885643) (lf 3457325) (lf 909818389160312868) (lf 11476885643)) (node (lf 11342758024) (lf 1080971124496269356) (lf 11342758024) (lf 11342758024)) (node (lf 15906414733) (lf 8855211860285916020764) (lf 15906414733) (lf 15906414733)) (node (lf 13429734148749317144620) (lf 1135039055815180400) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7674566190327676371080) (lf 3408215) (lf 936839987327336486) (lf 7674566190327676371080)) (node (lf 131403384971407) (lf 13826023502) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 7822284270745919422504) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896979) (lf 108858027065380) (lf 7986896979) (lf 7986896979))) (node (node (lf 84628054252200188107210772) (lf 3506559) (lf 129755660517446) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665754) (lf 7084306408210998558736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777878) (lf 1135001672419835948) (lf 1777878) (lf 1777878)) (node (lf 16846250171) (lf 909835982755938374) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 882782497342423052) (lf 13221601413)) (node (lf 1335331) (lf 107212853477404) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 927841584031383576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 12885884992) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731940491) (lf 3359035) (lf 14093533220) (lf 9731940491)) (node (lf 90068884532267569981440010) (lf 981891932828155950) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297862) (lf 7600896313666168111132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484325) (lf 936853734980976648) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013723795) (lf 3514795) (lf 114360618450986) (lf 12013723795)) (node (lf 133603213631667) (lf 16913031292) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112149942421) (lf 1134999473396383784) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867109) (lf 1044928579018416170) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12550627467) (lf 878296495001272336) (lf 127557845188696) (lf 12550627467)) (node (lf 1548349) (lf 7084369458605781860368) (lf 1548349) (lf 1548349)) (node (lf 2072789) (lf 113261375242286) (lf 2072789) (lf 2072789)) (node (lf 139105067180221) (lf 1062964968028889170) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13355901063) (lf 3424537) (lf 909808493555646484) (lf 13355901063)) (node (lf 56628540153895) (lf 927848736896958504) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 14227767320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 117661971955796) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1140973579) (lf 3227973) (lf 1044942872669356068) (lf 1140973579)) (node (lf 1417261) (lf 107214598307894) (lf 1417261) (lf 1417261)) (node (lf 132505178595473) (lf 10469965852) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040943791) (lf 909832137485139980) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981046451145187332) (lf 3309933) (lf 114361155321906) (lf 10182981046451145187332)) (node (lf 30239992635415) (lf 117660831187030) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 819749698234925100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 15570821224) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223348365) (lf 107212048367632) (lf 972888576092618808) (lf 88521223348365)) (node (lf 12685107357) (lf 131951059927056) (lf 12685107357) (lf 12685107357)) (node (lf 106390194929471083827036192) (lf 7084387493895012302902) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007711) (lf 882780298319003656) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1204357) (lf 8658067577) (lf 8560226073697495678984) (lf 1204357)) (node (lf 778255) (lf 117660831105048) (lf 8707800059272789360708) (lf 778255)) (node (lf 1564859) (lf 864783491727163416) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 105565599039546) (lf 1925283) (lf 1925283))) (node (node (lf 1138699) (lf 3326245) (lf 7305793440084505690132) (lf 1138699)) (node (lf 31338833174565) (lf 864785697394393132) (lf 31338833174565) (lf 31338833174565)) (node (lf 13624713357) (lf 6862945485923151052828) (lf 13624713357) (lf 13624713357)) (node (lf 15906726059) (lf 954876377143345230) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389073414974177288) (lf 3211601) (lf 93469628776486) (lf 10035389073414974177288)) (node (lf 1062952877763674252) (lf 1135009371618508858) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605092909203) (lf 6863008542915004121128) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303419314385) (lf 936830092729516052) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429642887) (lf 3187075) (lf 129754989428796) (lf 14429642887)) (node (lf 35737953443865) (lf 756683904919994384) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287348761) (lf 131952938975276) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 909834889686761540) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 8707628891700623392780) (lf 2483101701)) (node (lf 4362346525) (lf 837759151358033948) (lf 9003074071839315427408) (lf 4362346525)) (node (lf 581699) (lf 1135001672419213336) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1080966172667281466) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3506479) (lf 11408850980) (lf 1155085)) (node (lf 127554691580040) (lf 107213927415852) (lf 127554691580040) (lf 127554691580040)) (node (lf 44535523139655) (lf 7600842270470639566876) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091627) (lf 860268901815189512) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 936836693155217544) (lf 3211609) (lf 8707709970787567370278) (lf 936836693155217544)) (node (lf 1071961176664227982) (lf 14631329882) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 113260972589096) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 115455096930340) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946378259) (lf 94568939282476) (lf 127556905664586) (lf 1946378259)) (node (lf 103916399648923) (lf 6420241635954756255760) (lf 103916399648923) (lf 103916399648923)) (node (lf 50033349713947) (lf 9297978763947629002798) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084845) (lf 1062958370959122502) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1006706695) (lf 3326221) (lf 972854491232010252) (lf 1006706695)) (node (lf 417827) (lf 1134996726765027356) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 12482723864) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 963875879816708160) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720901) (lf 3506491) (lf 16375513124) (lf 86321394720901)) (node (lf 102815948431499) (lf 1080971124630487086) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 9297996768450533867548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 1062954524547579912) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161436819) (lf 3260771) (lf 134151828045866) (lf 14161436819)) (node (lf 12685041813) (lf 113260637192270) (lf 12685041813) (lf 12685041813)) (node (lf 14564368533) (lf 6862972516317008347180) (lf 14564368533) (lf 14564368533)) (node (lf 13724918087124272316500) (lf 12819333180) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1286173) (lf 878304191582781456) (lf 134155988795496) (lf 1286173)) (node (lf 33539064438813) (lf 102264245534736) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 131953073193006) (lf 1826911) (lf 1826911)) (node (lf 17249050861) (lf 1062977062656868447) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 22541129293831) (lf 3391773) (lf 1098959680723779604) (lf 22541129293831)) (node (lf 88859811120682653817520134) (lf 92369916264488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328519692063694914) (lf 16107044888) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132506789404841) (lf 14228062292) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301985295) (lf 3162439) (lf 936857579513495588) (lf 5301985295)) (node (lf 33538124898317) (lf 1135007172595253302) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618231379) (lf 1080949679992864796) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 945832893937762316) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537312389) (lf 3408241) (lf 13153894456) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 1135024766928781398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 7600896322462261133356) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 16376127604) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805813389) (lf 107212852920344) (lf 1062963868517138488) (lf 10805813389)) (node (lf 12953559213) (lf 963849493148254224) (lf 12953559213) (lf 12953559213)) (node (lf 827459) (lf 837769594302578742) (lf 827459) (lf 827459)) (node (lf 909375) (lf 6936723444023752441864) (lf 909375) (lf 909375))))) (node (node (node (node (lf 1204359) (lf 8658034801) (lf 7674512144379207122956) (lf 1204359)) (node (lf 1319055) (lf 131954482479128) (lf 8560262135479863541828) (lf 1319055)) (node (lf 11806208975238779568160) (lf 1080956277062172696) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8929278100447367282850) (lf 8855301948771138011194) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033385995) (lf 3309863) (lf 9002902902068126203924) (lf 5033385995)) (node (lf 57728185999399) (lf 13087637548) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712325) (lf 756690505747988508) (lf 1712325) (lf 1712325)) (node (lf 9224444023324234301610) (lf 963886874932985940) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 3227987) (lf 11140530214) (lf 79724190736521)) (node (lf 61026049810471) (lf 927847087293972544) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206032956583854226) (lf 8855256902879259574312) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837136) (lf 1098983322371915796) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 48929945346069) (lf 3416479) (lf 114362363281476) (lf 48929945346069)) (node (lf 11511056563710617518104) (lf 9663873040) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 66526426865689) (lf 963864884700430380) (lf 66526426865689) (lf 66526426865689)) (node (lf 8255135803) (lf 945863686705791044) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 108861046964236) (lf 4630618117)) (node (lf 6509830169) (lf 13087506460) (lf 6509830169) (lf 6509830169)) (node (lf 1630403) (lf 11677319192) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 9298239979323086733370) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 3309875) (lf 1062942977795899428) (lf 24740957921293)) (node (lf 25841543503883) (lf 878304193596047406) (lf 25841543503883) (lf 25841543503883)) (node (lf 100949364644900102929465358) (lf 7084369465202851627036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 860280996443275272) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3422724115) (lf 3490139) (lf 8560226090190170095654) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 16107462768) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14564368595) (lf 11275075624) (lf 14564368595) (lf 14564368595)) (node (lf 16577880275) (lf 134153237332004) (lf 16577880275) (lf 16577880275))) (node (node (lf 3959644171) (lf 117660831105059) (lf 118761215164496) (lf 3959644171)) (node (lf 138001394393243) (lf 94567664025616) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846119123) (lf 837765196256067630) (lf 16846119123) (lf 16846119123)) (node (lf 114852675792889672658419772) (lf 972888576562495562) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4765048839) (lf 3457297) (lf 8560172032700990390284) (lf 4765048839)) (node (lf 10773096719422698307588) (lf 837761900606865448) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12027736550504384708614) (lf 102262634922008) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 1135012667536113728) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537279629) (lf 3408193) (lf 118753161838628) (lf 10537279629)) (node (lf 129205167055019) (lf 878304194132918326) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434513) (lf 8855301932278463594524) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449960495) (lf 860280996711710732) (lf 7449960495) (lf 7449960495))) (node (node (lf 46730922074131) (lf 3178857) (lf 8707709972986590625834) (lf 46730922074131)) (node (lf 12617924756) (lf 1135020366734786638) (lf 12617924756) (lf 12617924756)) (node (lf 16443416773) (lf 783720901215895596) (lf 16443416773) (lf 16443416773)) (node (lf 16443662549) (lf 13289119814) (lf 16443662549) (lf 16443662549))) (node (node (lf 10478020867438799962132) (lf 927831143100301328) (lf 945863679390810168) (lf 10478020867438799962132)) (node (lf 68723839311917) (lf 864770299735310352) (lf 68723839311917) (lf 68723839311917)) (node (lf 778319) (lf 954858786567913518) (lf 778319) (lf 778319)) (node (lf 139104664527037) (lf 76974940848136) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9740061023700435124228) (lf 3522845) (lf 103364025614356) (lf 9740061023700435124228)) (node (lf 127005338443943) (lf 92369916461096) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698537163) (lf 116556286296088) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461608) (lf 14362280022) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13892722831) (lf 3293511) (lf 945870276460675108) (lf 13892722831)) (node (lf 59927477723173) (lf 13087752250) (lf 59927477723173) (lf 59927477723173)) (node (lf 63228026216531) (lf 9298239962830412316700) (lf 63228026216531) (lf 63228026216531)) (node (lf 111225898279995991999184976) (lf 1098983321835044876) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 954848892909928580) (lf 3539313) (lf 14093533240) (lf 954848892909928580)) (node (lf 135801968320663) (lf 119859854639194) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 9297996777246626889772) (lf 135804116164759) (lf 135804116164759)) (node (lf 1112522164304265398) (lf 1062947375842844722) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12684861589) (lf 107213926793240) (lf 1098993765584617528) (lf 12684861589)) (node (lf 139101174472877) (lf 774704900767711256) (lf 139101174472877) (lf 139101174472877)) (node (lf 106994141370981130044981282) (lf 8043645207327418089526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 7231889363602151653384) (lf 2105583) (lf 2105583)))))) (node (node (node (node (node (lf 548869) (lf 2056383) (lf 111059801817096) (lf 548869)) (node (lf 270351) (lf 107214866432024) (lf 9002902924058358759484) (lf 270351)) (node (lf 139100905906333) (lf 10469212184) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876131) (lf 12214796342) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454789) (lf 3490079) (lf 115458653700116) (lf 92918464454789)) (node (lf 127005875298439) (lf 878297596391964716) (lf 127005875298439) (lf 127005875298439)) (node (lf 8634058124478159274122) (lf 131948912312344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255283307) (lf 138553095848026) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892968591) (lf 3293515) (lf 1098993765584617508) (lf 13892968591)) (node (lf 130304812884139) (lf 981891933633462330) (lf 130304812884139) (lf 130304812884139)) (node (lf 102158438002440724053245970) (lf 94569274638376) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132188991568) (lf 860285395295158292) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5838675991) (lf 3342709) (lf 107764756545596) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 13087211616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 864785694508711980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 882810542942093372) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1597579) (lf 8657838145) (lf 936825693676011532) (lf 1597579)) (node (lf 1237135) (lf 756694358065217564) (lf 7969930297422576746566) (lf 1237135)) (node (lf 141300197728417) (lf 864785690750451736) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047258149) (lf 12483035194) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3309867) (lf 11140382756) (lf 13624254603)) (node (lf 57728185999369) (lf 981891932693938220) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906513037) (lf 94568469331996) (lf 15906513037) (lf 15906513037)) (node (lf 68727060930605) (lf 131949449314400) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114909770817677) (lf 3424597) (lf 127554489745446) (lf 114909770817677)) (node (lf 11142328850567594819598) (lf 107215269593152) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369429) (lf 837761897721184296) (lf 48933972369429) (lf 48933972369429)) (node (lf 8255348851) (lf 107764957872164) (lf 8255348851) (lf 8255348851))) (node (node (lf 48932092846101) (lf 3383707) (lf 134153572876356) (lf 48932092846101)) (node (lf 32439015923739) (lf 7084252365015470014480) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564376788) (lf 94566053838892) (lf 14564376788) (lf 14564376788)) (node (lf 16846315739) (lf 1062957277017636932) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 127552744914956) (lf 10000343173)) (node (lf 12953329821) (lf 981874339434151964) (lf 12953329821) (lf 12953329821)) (node (lf 1459212463387459588) (lf 1135002771930857496) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047274567) (lf 119859653066816) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887652997286160605188) (lf 3522871) (lf 13288128548) (lf 9887652997286160605188)) (node (lf 58827831894059) (lf 927848737299611694) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 9297978754052024352796) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517101) (lf 891817738707189768) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403094675) (lf 3440993) (lf 107763548586026) (lf 10403094675)) (node (lf 16308986035) (lf 16912449571) (lf 16308986035) (lf 16308986035)) (node (lf 16443416787) (lf 954855488033030184) (lf 16443416787) (lf 16443416787)) (node (lf 9224480056519836713138) (lf 909820589593149482) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14698127515) (lf 878287698908119056) (lf 127557442535506) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 9297933711458680799248) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2072795) (lf 8855301942174068244526) (lf 2072795) (lf 2072795)) (node (lf 139105067245805) (lf 1044949469739343952) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11208351879) (lf 3293461) (lf 81367618846740) (lf 11208351879)) (node (lf 1368103) (lf 11275624488) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 105559559241752) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642341) (lf 131955220676686) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11611119757) (lf 3547567) (lf 1062952873400696868) (lf 11611119757)) (node (lf 8633859947400709554314) (lf 954870335600754742) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513271053890756624) (lf 117658213859356) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194319) (lf 882782499154460684) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182981046451145187346) (lf 3178861) (lf 11945836594) (lf 10182981046451145187346)) (node (lf 16376103060) (lf 1080980471888609364) (lf 16376103060) (lf 16376103060)) (node (lf 1761367) (lf 7600878308063751618604) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 14094426194) (lf 2023543) (lf 2023543))) (node (node (lf 10537361557) (lf 981891930814890000) (lf 1062958370958917688) (lf 10537361557)) (node (lf 106115557187741) (lf 117657408552976) (lf 106115557187741) (lf 106115557187741)) (node (lf 12986944728738332016672) (lf 1080959576134516782) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1056879) (lf 9127100424) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1958079) (lf 129751499767816) (lf 77978150488493595035746308)) (node (lf 778267) (lf 1597464) (lf 7969903274725300846660) (lf 778267)) (node (lf 516151) (lf 1134992876326060056) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1080963973644025910) (lf 1892515) (lf 1892515))) (node (node (lf 92368171745412) (lf 3227941) (lf 134150351650836) (lf 92368171745412)) (node (lf 8486322021408760414342) (lf 878301994438541356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027415693) (lf 1135039055815114776) (lf 14027415693) (lf 14027415693)) (node (lf 16040960235) (lf 16107110512) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898509) (lf 3490127) (lf 1062977062656868388) (lf 44531361898509)) (node (lf 129754989961386) (lf 1080971125435793466) (lf 129754989961386) (lf 129754989961386)) (node (lf 118211795902611) (lf 774711502937882664) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303419347177) (lf 882786897200971796) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12282159251) (lf 3449251) (lf 115461338054716) (lf 12282159251)) (node (lf 31339772715033) (lf 1135039058432458864) (lf 31339772715033) (lf 31339772715033)) (node (lf 66526426882133) (lf 117659287601196) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445145505848) (lf 1044938474623066172) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1089541) (lf 141304157569216) (lf 93467883945996) (lf 1089541)) (node (lf 1318945) (lf 878297595318222876) (lf 9002956974950468698186) (lf 1318945)) (node (lf 140750441922720) (lf 94564442800152) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852564549) (lf 963872581281824826) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624369291) (lf 3359023) (lf 936839987327189028) (lf 13624369291)) (node (lf 15570641062) (lf 94566053412899) (lf 15570641062) (lf 15570641062)) (node (lf 1941645) (lf 774704905868115996) (lf 1941645) (lf 1941645)) (node (lf 13429788193594314407980) (lf 127556167467103) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 936828446616682632) (lf 3424599) (lf 1062940778772758566) (lf 936828446616682632)) (node (lf 855780147877691534) (lf 14228414548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 864783493874843688) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896947) (lf 111057050353700) (lf 7986896947) (lf 7986896947))) (node (node (lf 84628054252200188107210760) (lf 3539327) (lf 114362765934666) (lf 84628054252200188107210760)) (node (lf 94905178124558541550600218) (lf 92368640737296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777876) (lf 7084369475098456277038) (lf 1777876) (lf 1777876)) (node (lf 16846119099) (lf 936857580520210502) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221666949) (lf 3178765) (lf 891789696731381772) (lf 13221666949)) (node (lf 303139) (lf 1080953531236483100) (lf 303139) (lf 303139)) (node (lf 15369674949) (lf 981884780365135896) (lf 15369674949) (lf 15369674949)) (node (lf 108203214782563847118569510) (lf 138551351017536) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 95118293049483) (lf 3391803) (lf 14496235556) (lf 95118293049483)) (node (lf 102816082665643) (lf 107214061436974) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 837755299040804892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590573) (lf 945860934235734024) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 3539297) (lf 118758665027626) (lf 14161207443)) (node (lf 133602945163411) (lf 954876383787122766) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319253) (lf 1080956277599633448) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 1062942977796333610) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698111115) (lf 878297594512916496) (lf 129756868477016) (lf 14698111115)) (node (lf 35738222026797) (lf 100065222246416) (lf 35738222026797) (lf 35738222026797)) (node (lf 1745053) (lf 116559910174766) (lf 1745053) (lf 1745053)) (node (lf 16980598973) (lf 1098993765584617535) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13356032135) (lf 3490073) (lf 936830091722522644) (lf 13356032135)) (node (lf 56628540203047) (lf 954870334661230632) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 14362001432) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004648) (lf 119860995244116) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1140973575) (lf 3260741) (lf 1062957271447273508) (lf 1140973575)) (node (lf 33538124898341) (lf 1080971125167358006) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174948497) (lf 138548935098396) (lf 16174948497) (lf 16174948497)) (node (lf 16040911055) (lf 909804096918732812) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312403) (lf 3342701) (lf 115460666966066) (lf 10537312403)) (node (lf 65424633258023) (lf 1080981571400237142) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 9297978762848117375020) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896951) (lf 15570108511) (lf 7986896951) (lf 7986896951))) (node (node (lf 103914654638229) (lf 1134996725959720976) (lf 1098989367538040888) (lf 103914654638229)) (node (lf 16980091067) (lf 9664659472) (lf 16980091067) (lf 16980091067)) (node (lf 843877) (lf 102266795671606) (lf 843877) (lf 843877)) (node (lf 974959) (lf 936823494652755976) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1335429) (lf 8658067569) (lf 666609713080860684) (lf 1335429)) (node (lf 86441664369572614215221262) (lf 119859854393368) (lf 9002947964452679057476) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 11274616856) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 7600923351756606799930) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3162407) (lf 7748515297854340235284) (lf 2885787659)) (node (lf 22542605918217) (lf 11543085091) (lf 22542605918217) (lf 22542605918217)) (node (lf 1941707) (lf 7084306414808068325404) (lf 1941707) (lf 1941707)) (node (lf 16040943787) (lf 113257751511118) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389081661512728588) (lf 3244369) (lf 6936741474914936373286) (lf 10035389081661512728588)) (node (lf 129754989961356) (lf 1135014320964337722) (lf 129754989961356) (lf 129754989961356)) (node (lf 8929206034056162730178) (lf 7084369471799921393704) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445818464107210014928) (lf 972882532805312532) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429905047) (lf 3219847) (lf 134153036005436) (lf 14429905047)) (node (lf 66524816023593) (lf 774698303697911824) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426882073) (lf 11543707692) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255332443) (lf 909834883244310596) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 4630585349) (lf 3227907) (lf 9395699724) (lf 4630585349)) (node (lf 6509830173) (lf 878304192388087836) (lf 9002984000946279481426) (lf 6509830173)) (node (lf 614467) (lf 819750793317302296) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 102262635233338) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 3522863) (lf 846770192460890148) (lf 15944059559947)) (node (lf 15570641032) (lf 1135001675037114412) (lf 15570641032) (lf 15570641032)) (node (lf 61028331806795) (lf 8855220867485170778140) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175177963) (lf 666607518017028104) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 3277145) (lf 8707745999584586399782) (lf 1204243)) (node (lf 1466419) (lf 1335392) (lf 1466419) (lf 1466419)) (node (lf 12544182333624451366932) (lf 116559507521576) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16846332147) (lf 118753631862820) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959660571) (lf 107214061027363) (lf 129755928952906) (lf 3959660571)) (node (lf 138001394393267) (lf 6715389541134645952528) (lf 138001394393267) (lf 138001394393267)) (node (lf 12765696389844703002650) (lf 7084387489496965791790) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 68727732019261) (lf 1098987168514752575) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1543577607) (lf 3375377) (lf 1098955282677432332) (lf 1543577607)) (node (lf 1368227) (lf 1135014318951071772) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 981886979388424216) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 1080969471202164800) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 3522875) (lf 846774590507466788) (lf 95117487743109)) (node (lf 129205167038635) (lf 107214061633582) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 105563585773596) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1062924286098661384) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 972870983906426922) (lf 7748434236364146507923)) (node (lf 16443220147) (lf 113262784675918) (lf 16443220147) (lf 16443220147)) (node (lf 134704738771141) (lf 7084333445201925619756) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724936101522781798484) (lf 12617244732) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 33537050976269) (lf 864780748316999696) (lf 134156257230956) (lf 33537050976269)) (node (lf 68723570860077) (lf 9297996761853464100880) (lf 68723570860077) (lf 68723570860077)) (node (lf 794719) (lf 11677925422) (lf 794719) (lf 794719)) (node (lf 141304224653501) (lf 5460866824533992112136) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13745036271621) (lf 3440925) (lf 93468420816916) (lf 13745036271621)) (node (lf 88859811120685952352403462) (lf 107213658783784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 983064) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132506789388457) (lf 138552693194836) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956875) (lf 3211591) (lf 945866977925742628) (lf 9731956875)) (node (lf 59927477723179) (lf 1135014320695902262) (lf 59927477723179) (lf 59927477723179)) (node (lf 63227757764691) (lf 85769960816668) (lf 63227757764691) (lf 63227757764691)) (node (lf 1974385) (lf 1044912086343999500) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670533) (lf 3457393) (lf 13288128568) (lf 117108525670533)) (node (lf 93696104730988573316399126) (lf 119857706958938) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 837764095133827116) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 16375513183) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684894365) (lf 92369915805720) (lf 1098992666072973368) (lf 12684894365)) (node (lf 12953559197) (lf 1080943082923098128) (lf 12953559197) (lf 12953559197)) (node (lf 876647) (lf 9297996782744185028662) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 7674593206973476683784) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1335431) (lf 8658034785) (lf 9395535884) (lf 1335431)) (node (lf 1564833) (lf 10939727896) (lf 8707836088069808390212) (lf 1564833)) (node (lf 11806492703664705601592) (lf 1134999473395925016) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 864793391090106426) (lf 1876069) (lf 1876069))) (node (node (lf 5033517067) (lf 3326247) (lf 7969930269934786052116) (lf 5033517067)) (node (lf 57727112241161) (lf 927836092177694764) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906513093) (lf 8855193845887406506012) (lf 15906513093) (lf 15906513093)) (node (lf 1941613) (lf 981902372954128470) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 3277139) (lf 103365233573926) (lf 114908697059469)) (node (lf 61026049777679) (lf 981890282822516800) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929206034056095482002) (lf 7084387486198430908456) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731804368) (lf 1564708) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 31337759301641) (lf 3441021) (lf 115461874925636) (lf 31337759301641)) (node (lf 11511308765289750265880) (lf 963849490866044944) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769369) (lf 963864886311043116) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599027) (lf 945863680263340100) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 111060070252556) (lf 2483200005)) (node (lf 4362346513) (lf 927831143905607708) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 954858784151683096) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1135009369001230394) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887580933094851559428) (lf 3326259) (lf 11945787428) (lf 9887580933094851559428)) (node (lf 58827026571307) (lf 864786790262095907) (lf 58827026571307) (lf 58827026571307)) (node (lf 100949364644900102929432590) (lf 100066027552796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726061) (lf 12818907144) (lf 15906726061) (lf 15906726061))) (node (node (lf 5570207763) (lf 3539291) (lf 8560262118987189125158) (lf 5570207763)) (node (lf 12550856883) (lf 16107044931) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 131952670539816) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880243) (lf 12819152934) (lf 16577880243) (lf 16577880243))) (node (node (lf 6107389979) (lf 119859854393379) (lf 127557308317776) (lf 6107389979)) (node (lf 102816351084699) (lf 7895981161854204739600) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698569883) (lf 105564793733166) (lf 14698569883) (lf 14698569883)) (node (lf 14020102025499227619388) (lf 1044946171204460618) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 9597689991) (lf 3490065) (lf 7748569336651822268428) (lf 9597689991)) (node (lf 10773348923201055662114) (lf 878304193193394216) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 98531217821735768159698950) (lf 1135009369000722456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 116562057658446) (lf 16577781927) (lf 16577781927))) (node (node (lf 11611021453) (lf 3440961) (lf 129749620293668) (lf 11611021453)) (node (lf 129204361715851) (lf 864791194952532022) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192721) (lf 864776898415689756) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449927727) (lf 12818939916) (lf 7449927727) (lf 7449927727))) (node (node (lf 46731190509587) (lf 3211625) (lf 9002893906963499352106) (lf 46731190509587)) (node (lf 16376103090) (lf 1135020368882270286) (lf 16376103090) (lf 16376103090)) (node (lf 14295802005) (lf 9297942734051098345516) (lf 14295802005) (lf 14295802005)) (node (lf 16980549861) (lf 13556768842) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478020867438799962124) (lf 927848735286345744) (lf 972885277557686328) (lf 10478020867438799962124)) (node (lf 68723839311901) (lf 864770301345923088) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827035) (lf 963865984212058158) (lf 1827035) (lf 1827035)) (node (lf 16980549821) (lf 6936606350433440595976) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 9740061028098481635332) (lf 3359007) (lf 107762072190996) (lf 9740061028098481635332)) (node (lf 100616656707719) (lf 107213658980392) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772278987) (lf 117654187327512) (lf 15772278987) (lf 15772278987)) (node (lf 128108541542568) (lf 138552827412566) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11745222795) (lf 3342663) (lf 972891874627551268) (lf 11745222795)) (node (lf 59926403915789) (lf 927843788759089210) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618214931) (lf 1134992876326813724) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242088) (lf 105013292859412) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1237015) (lf 3178869) (lf 14496235576) (lf 1237015)) (node (lf 855784546461073558) (lf 1135026963804553306) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804116066455) (lf 105564659515436) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 107764957872184) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12684861581) (lf 107214061027352) (lf 1062968266563715128) (lf 12684861581)) (node (lf 139101174472861) (lf 783712100156669976) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892581) (lf 113261912113206) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 97865662087176) (lf 2105567) (lf 2105567)))))))
set_option maxRecDepth 524288 in
private def p37626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x112e219844aa6cf1834010828ca433175c41385e8a133209c2cd816314c64b949b05097a1321494299852f212d428e1e89346a133428c29685292131428e851853524314cae9b3932b26d3305c1c58d18a6570e54995536798c237e41c78d2a8a37110428d536587b64d1a9b1c41901f61aca9b0c23507a24d7e0db81dca6bb207c2ed935509ea24e449d89a7133a250c496876f040a15b29adc6350cfd4d6640f859914c64d5e11b894f03ba21f6473887ca68f090c9a35355837e1e7427a85b6a6a71e941e245ed8bae17b2229c04908a54d4632b867e98ff16742cc858f18fd4d3e37286e30c394d364a3898d931e2632531c5d7046e17a24fcd34d13f20e64531534d87360e5c505534b8cae19ea99ac433008205a4452844a8a371d1428d4cd3a66a337c66983cf195d472e8d3908f0a56472a28dc1550a354d2663b807917dd29fe53f8b27072a28829a3c5d7104e17a49698422a68b10fc34d861ca66b4cd46c383d11af54d0e3068021051d0f1e20a83c6a683052c28e533f80320084044533da66e4ce299dc04702fa0074044533980c60a3a99bc65f0cb6204219dc25506754cd61ea83db1c3d4cce180901ea66311040a5851aa65f1e941e352cb90524b2a996c4410a354cae625838918c14ca64b1884b9282212a93bc047011d485e1c28193011d484621e865508d148369069211096a485a457c2570cae0a2a421d277115d1cbe07883268c97192c397836f0bfa09d44218958879310541e45327882a1e941e453258d3602c41745323848a036c098433588320cd2990c413048e10a298fd02f20720bdc824531d8c4a19ba98dc33126331bc4376861c888f10cc223531784a6025c16553158b2e16547455313a002044481b5311a0f640040d2917ea61f205c3df483f886e1a3441f930aa61b00f4226530b84a6027c165444d8c561132478c94111e14c2609f803f0a5a4a2c92bd28502d1219e4a0886692a70e6c3aa48a591e621a646c88689137182430587b090bb198492b476f8b3217a20c4c4df0482208c2eb86db082203c41d189431292269c4bc887f115e269442e8977260e0c9c08b81190e061c1415c864900b2025c018868b0c420b2c45388a51282262441e89531136003c2fe827503121dbc10b87f703661e441e453078db610440788324a60b266c4ce8974a60703ec098530187fe4bfe415842ca5fb1b6c3538702a5f7206c21052f98bae208c26f85eaa5ef092421652f5886618ac224491f8c52247a979c8a3111522e64318135932a22e2097c135043a04ba978d2f10c6218b491252f1a1de18a48785215a5e248543179234a5e318a43159216a5df055428f4373881e0dca423c84711d54b4620592d0a5db00dc224434f805a49741a78382a5d7236c974c9a7115d4b9e2eb85eb03b64b964a28875933a21d2971c7a10f3e1872970c24925bf03ec09952dda196448c14b9008851b095c146525784ae495a217c413085d4b6e0dc85b8a5b31b6c38244d18bc6041c26852d781f604ba96ac5d704864b442f592d391c6252e4a6894aa5a3090c21252cf8096051401652cd882a1eb4965c6e310214b262ef84150f5e2042963c0fb049204aa956c5fd255a1ac2962c535027a05aa961c62704c54b06326805d08b94afe056860f0c1a182417581c900594af692392bb80fa4ae64468847932e211a95bc6e90e394ad617e8264a56725ac44752b18062044406052af906623a2956c967132a254294dc24f00764a6a955c6fb25531a2435652a7849e0bbc13252a581d207940f6822ca547018402f8011253a0ee411652a188921ac494fc8ed12d726244b5529d83e6048c074529b85fe099294cc77b032e0e0a480c901132a23a294bc901132a222a130c03d04a60bc43198260a52b006c0099293824a022a948c62f008214d4226528f8e1e1c24408528d8a5a04fc0b5528b8c620992944c77b032e1612943c237042e17a443f89a712854a16448886592e22192941c1870ed606bc3c7899190de25344c8528189d2262e373871c8e43087410d833510120e12359c6e906691abe46089a71315024e05280e88123024c00880908be31acc2f886ae8e371c6c3fe8720a4ff1a243584145828e0514116527d99c632cc268c6f309a149ee20c8332a4e3178c37984d4800f001c0019270913f178c26848439086227a93cc89d11fb250447e5277934e25ca47ac995120120ce41988f491472654451527591ee240a48fc7b90d6120ee41d891ea4e7001c000864708b5257e3378835906a257a3a8c66f0bf21d4245dc83b117523de41a88f6a4e31a2423c526f920a262448e483f88f220fc453526d8d6249ae480899512cd241e40b87049133265c44c432f88320cba41fc83f120d49a640e878ca4cf15649324897932a225a932c43b08a5498e4a4926192f2217292fc191032a00b292ec193031e00b2216c4130859496e0788118a4b31c7431a871ea4af01bc14752558bbe13a423e84d0a4a723344d389988847102c2115251810a021c016524f817a044a926d02f05fe454a925d01f21a60be485a524985fe412a640c59b0b3216346405247849e0982922d1950df6464a921c06700d608b2920c4330a62111a7ebd2411fae00c401a90169faf49047f0803b1fad49060198039007e3f6291fc30105ee40ba91ec2f705fa42d291dc2430841) (ReplayFast.packedGroup 6 0x1e4c2dc53eb8c5a4fa617f929b25661ac29e8c23727a14f9e23e84d0a7cb1e544fc86db05764ed64b992e9119a4ed419253e381ba04c29f0c97b0e091f9e0b181dc8e0f037c09847018e0e1f9c38053df846e17aa9eec23527b14f6e4a2894912e225dc3e087eb0e054f664128422a7af217c47153d581f649ea9e9c82708454f4697c93cfa5ca077a9e6c94b11694f2e07d93aaa793209c21192d30bd54f1e07984bca78b03cc9c853c38c6e19fa9e0c9770e094efe0db81dea77b4dcc3ac53bb8fca108a4bec8e512f94ee61ca841ca76f4ebc2f6486f90de238a9dac20d075d4ece0dc879309ea16da9d8c5eb275f252c4bd53ad81f60b3c9d5c6e924f54ea6379927aa74f1b8419353a58c72195433f53a3a12e472a808d00b200a14bc808530982324c2438253a1a4c221e29cfc83b11dd4e763c985b6a60b4c143e0539b92e225629ccc5e9272f1f049cac97112894e4e97c9391a4c604629c7c29f21a14e364b887c0a71723c4442538992a2250a9c3c84112854dd6123842ea6bb017c030822ca6ab20f4442533d8c6a19ea999c21712ad4c6e08b8703261321844be52fd8dce134a97dc62f26e94bb63738716932b1e4c4ca52e781e6046296dd0c50c5e435296ac8190bd14b2e294907ea58b1ba419852c3875e4a9e46b894ea54b403c3159004a54702d409752a18f7e18a43e04189882a062294ec04b25490d3e20b834ea50f175c943528b80364a8a941c43325411d4631187508667095c199525b8ed64d7290bc417242d192e128864aa49f106498d524184ae4cf291dc23725cd29fe2cb92828edf207c3b749f9902e4bf24d7c40b25a926b6119924e935717649aa47a18f424b2a41fc09f107d26a64fc8a7e934f0bf4999472f88221cba4d2c40b25f526761279308889b10cc226499b88664bb24cbc82d0e3926562ec92da8e43087c390498f807e4a2a4c4c631254d260e12792c292f3011494e494d80824b1219cc25506710976127825c884b102c212432588220c92165c25305950b3612982cc8593094c1644941847e496a2f5c5d70bd5115e21a845688bb10d422e4375881e0dd213ac25104e909ce128827284ef094413b432788220c9a190c411064111e621b847886ef103c1bb432388220c8a131c24f04c5097e127825e84cb093c132433d84aa0cf249ec40b247510862058420883f102c20f441d88161072224c4330891239e0209240888b10cc22245078872141a22cc43508b1116e21a845a88bf10d422f45038872140a284c4390a11141621c85048b7317642dc44bd8bba12f243fc8e710fd239647388e491af239c46b48c791ce231a45bc8e7116d21c6473887090c3239c4304217929a085a43dc94d10f5243e4a6890e91b3253449e485f929a217a437c94d10dd063646c818c801f2364007489591b2225242ac8d910a9213646c884c917f236445f483d928220f2429c94110a524864a0892092ef25e44bb490d92f22432459c979116522b64bc88ac924f263c493492f931e24ba4b8c99d133524ee4ce893a924b267449248cf933a233a455c99d115525464d389509083269c4204939934e24e2495c9a71255242e4d3890a919b269c46648c1934e23024adc971130524de4b88936919725c446549179312245a482c989120921464c48850926b265c49a4915932e2452464c997119122264ca888890632654418491b932a246a3fbc9af0fed25664d487f692af26b43fb495593561fda4a8c9a50fed193e4ad864e8bfb25542fe488992a217f2443c9590bf922164ab85fc842f221c10b4883910a085a43fc889042d21ae4418216908321fc10b418d90d60632007c841001d20f641e800e907320e40074837906e003a418c831001d4ad6127862925690ec620683b0875710341d543ad881a0eb21d7c40d075d16de2ec85b68adb176c2b6456f8bb615ba25fc5dd097d11de21b847688f710dc23d4475886e11d22f4c5d70bd117962eb85e48bcf175c2f35219848648629a9c41526a5114e21d8452a673095c99c534584b24d12997c415265d4d062209340a5f3090497c52d1904e4b42985c68d26154e161249302a5df1d14977529188664a4294dc62d25354b0621a92c08d67106435952678c72499a198c419066113562f184d485c7096417142e784b20b9a172c25905c9121e21f8486899f178c26744cd8bc61332269c5e309a50e0620b8380870b105c1c24387882e0e1a28bc4410a2d0f2e20a83ca878b10541e243c3882a0f0a147c257051d0a2e12b828a8523095c14842e984b20ba228fc4410a3d146622085188513095c144446b887a11aa2c4c5e10b11161e2f085868b0b17842c2437f882e0dfa1c1c41707050d4e12d835285d709641754469887a11a2232c43d08c9119e21e84668a3b110428e45818bc216022c1c5e10b0510ae209842a8853104c21452558dce49522e0c5df0b8111b621e846ca64b096499253438c364d0a980c24726014a262f09288a533105c94c538381ba4c0a9c0c1ad26ff251c436c98f10d94df615d90b486670a24147865b066522064408216914b05ac452844a9143263c4504933929a24ca461c98f11854dee3748718a6f301e4800537780f2400a9bac75508964dce4788984a6e3091c216536f90ce2612360c6b50d821872236c06f0cc211b29b6c10301fe00b29b5d2e514c5)) (q (ReplayFast.packedGroup 6 0x16fc9968197045938c60a98063011e004c17481d30c121844116828f032e147a673d38509d64b1ca9580fb049254746734e25a64a09642e080ad03960ba4309802c9a4b38946928d91194e35cc3c981b9075d38967148e312a6633aa692c6a72a2a1f043ca8e249a131a9c9fa4ce7905a1a043fe833500c61ffc3fd88132a4a0ae403884d7082654d40478013002a011c6a88429079a0f8c1fa82e90c121a5414784692a7e16b46738d091a4a4f6c73e839b18dd34969ed8d389a13175c2f28943119a363c6928d091a17433c8e782ff208934266878d111a063424685876b081a1e5436c89509b1f433c15191cc99cf54fc736837906c61d248bf8ce727b6363a736d53f045a0e0c0e983570b8647e464093db1cd947e68ff905521ba47e48ef920105fe14a46c6553f832e1622a1ac23d286954f63c993f4835f08f40d75249a1aa49248eb4ce799ce4fc69ed8e7d0b3e31ba9edc5930b2a31da673c5e5128e21b44c68ce72a7631dc11e93f099cf39ec6738e7f0d4e0f849ed553b8ed61e32a9ccd9718523594a9bc1852a4d35461fb932082a7054c0a7822c9a4b34946a8944b193d54d6024808eaa6706dc1d7553182f20802a97c59b1ce954b62cc8c6caa57092421755298026006c0475527903e08f42cf94349c631e543c98e30aa4b49eca91c7fd085d5486124951f905a10baa8ec3f925fd546e20a81c5045954664169280aa2f1fe43d487ad24b21872a8ac8230d4e539aa49c2e70dd6524aa89c4d91cd14f4e12188db27a55446379810709a554265f795091d1d543e1788f1eaa1b430c81c82f12289542e15d9402aa13137c7455507875e5404211550585760f3c3ce81bf27a6540e1d79501919e2372a7fc0a529fb1a5417348ad8db60f3c15d8303115222b497488e1064a081c9ec54fba5d60c92a7cc24327a553de7458bef09b639a2a7ac0bd203d530e0db879d075e51fea6181de8d072544a3f46818d0217fc34154f3a8a653c69318116a9df040c1418334a903520408b54ed8482175c08c885724c221044a4819d0bd94e1e2eb8595030e4e1c2f654eb80b209d2a68c6f329a153a634c82e8a9cf1e4c3e054e5a9860772a71c047011553860c7837ea9bf12f44868948a9bb061c10b54d9847a5362a6dc1970b0d53662cd94d78bd24e543df54d584f650ca9fac81927e9534e9b68334a9a3041c19a54cf84220462a66c4d1264a4ea298dc81704661a9c05e931aa997072c1164e338f2a1e4c71954c9885e531e3fd87fd295d5316a0281dea98721ec46a54c1919e22c2a03c1b70f2a501c0ef54bf8096024aa5ed4050f7d52ee02580e8a97301e49c854b785a249eaa59c3af296616e2a5ac40d119a21041d6817f066e0e0aa59c8d911a952c60dc85b6a95b09e4198832f101252b2a57c279066a52b61138384a9571984037846a92570f9449553a9820e4ea2a54c0c1294f215447954a585960164a51c83d114d528641a88eaa93f01c413386630569527605882e6a8eb1054a3a549ba72a17a2a4cc2230265525e1ed9488a92b21b446f8424a9271a6c44f54918cba11aa364c6c90e39523e43a81dea7934ba419151598ac6499280ac24327913fde17991589fdf40547f782991fed52360b181daa91724ec4a254898846077ca43c87b11c5513e0798116a81b50a422552f7a3820bf4865492ba81a0b3c2168219043a513a45dc92b128617b20e1c82d25ed07060e081c324a120e60c18181067622ec41c5449836e5122a42c1c1038600b2a41c1c9045951261ec9448a5ff092497f5481a4c2220aa3fc9730e0506c62f6937f036151b636d80f11222242c43088b712e651b2a3ec6db01e2250c4a492e924c225dca36d30728da045aa3dc6b112df21544b754798ee62042a3bc6e1097951d63d483c70e7f1cfc4085473848e51c6416842ca8df1b84192546d85f21c0aa35c66f28d320d4446546791c651964a585eca8c700f4062546180ca022aa2fc69905d551763d683c8a8b720c44458264a8b30f7c40d8422a8af08cca29877187b21dc2a2ac0f1022d514e40c85eaa81b0b3c3fc87fd0792088ca065451929225dc930894325d203c436d92d90e5e0a7c08c544fa81a513640283c8a89706dca24c795075d511e34a82e4a88b18fc9325443903650faa20c82d0e3d50fe21187c1287b25c446e543b91b216daa1cc279070a089c359543785760eba9dbd3b70e0550d62f6937f035d4e5e411939725f1509605e9424a8172094a055433865e0cd437682e8a86318cca17c043285b1114a15c263285322544795427a4c617b2a12c0f10576045c9839423a5d2215a06bc08701ae04baa10c42110df21bc0d7541fa4ba0e12a0ec0f5097d506e3d785c0a833058c0d653d1846e137c05e92f927a225241069261022d505e362861ca82b035c065802ca5431b2c38d47718f2a06dc2068819046e175c4a18945119a21d44b883af075a07740ef87c10f7e4a8404b868b0e5604f43568967114604d444482c906761dc436f8950a827137c9e453c78db24f1aa08c0f127af108c9eb8116a81f1b6ca05540d859e49eaa05d3dd12fa1c0aa04c8751101501e3e0940590fa268aa01c1bf0f3a0ebaa00c29702254ffe1a5837ea7fb0bac18853fb85720c429fcc06305194fde1799114a7eb4e5c2f553f38cae0a329f8c187035d4fbe32a84cca7db) (q (ReplayFast.packedGroup 6 0x548407d8ca5014a33043ff8259115210bc21487fb1a922e0c1f183f505d21824300869525864d2c60948a9994a037c4548c1f102e1bf4124952101f632940528cc10ffe096405a842f08521fec1fb83e31d160ba430486010c264b0c9a58c59193a348c1188df298b30e6c6f74c1f91521bf43ff8ca5014a0924a8e84291d5635341f1839b1bed22a637e951d19161bf415c8ca5016a09242148c2f079a0fdc1f183031812316473e88a897fb0cdc3a483648dfb0924646952101f632940528cc10ffe0ae412c951d085e10a43fd83cd07ee0f8c1fa82e90c12184c96192e109ae1bf464d8bfd183e1a9c60e4c9b8dfa329412c80a50ffe092407d8cc1085e1fec21483f507c60ba4304861325864b8426b95210c024d2c1fb83cd191a0ae4a8e8def17fa38343538c9b181538366488c8f0cd2403464fc2a121a1326e11b94530d4e250c73e8c5a8dfb329412c80a50ffe092407d8cc1085e1fec21483f507c60ba4304861325865484300934b0d2a1bf4609ce0d1bdd1bf637e8237049210a41f1842f102632343ff8ca5016a547460f8df3182525d6319844a8dfb329412c80a50ffe092407d8cc1085e1fec21483f507c60ba4304861325865484300934b0d2a0fdc1e688130bae547471d91831c1a328c64a8c9f081a1e54743897524fa1bf464d87810db22562961c04500c6330c99c46fd849210a41fb87ff2a42327c217881325c2135c93e86fd0db2326a93ec4eb25c13a1e3ca938c9c77328471bce0d2305323665280df191937ce1ec9406991b37cc65280a5191a32fc6fbc2e90d2a460a65fc2491c61323665280dd2a4232fc646823d0492329415c80b51bee38c61f184289bef37dc71886a707c233ea718cd7b07b232ba6fbce310d4e35ec7128cae9be732fc646823d049203ec65280a519820cac3ff82b904b202d421784290ff620b41e683f707c60fd417486010c261a549a58df3071e38346fb8e3199f638ec712d44b036e51fa706d0d30546474a6fbc6a701b235b4a778cc29be720646878d271942353c3539406997f323412480fb194a0294660832b0ffe0ae412c8df7085e10a43fd83e307ea0ba43048613197e53bc6f94defa002460415290c0997f092421483cd0b3e206411e826726724b8426b85ed128e250c46188cd262a32fca258dee9bef03746524c8d9bee3232463c8c7129d37de1248813085d323612480fb194a0294660832b04ce096464694ef085e10a43fd83e307ea0ba43098df381b2330e92e802d06820e0a660c3350ffa10b41f183f5286532363ff8ca5014a096407d8249198210b43fc87fd066a4d0c64692e1008a018c99c802d0c12330c17481c919cf0d141e34cc381be3292646d51d191933063ff8ca5014a547407d83e307ea50cc174860926724b84646c4d7047a3a4c2cf85ed128e230c98a8e0898af029412c92ce8fff32943ff84a525c11ffe65280a5049210a41fa83e305d2184c07d842f0ffa0cd413d827d07ee0f3441687ff0ff21fec40984130572096405a951d024a011492894cd02a611a47128c571b2632346618cc1194d32366bd8caf19ce368a62bc249085e1fe407d87fd066a09ec652804508520fd41f184130ffe0294174861304b249440a98e2504fa0494a66846929920fdc1e6882d0ff6204c05a951d0632315c6468d259d1633dea898e8e98af01c499282b918ae389c746879519d206dca2588d5119a21ec4cc87c103be1a9c1188c8698af315c6618cc124fa331e26c8cea9987162c2cf85930b0231ba660c237190a3a1c2f48943128a23344b88d24990b08dc0dc8c5fa79e17a262bcc57047a167c68485ed12862514466887512e2317c6428e0d19ce37da642d44b03be06e46f94c5f998e3304a8a8cc298af317c603823728a6250c4a288cd10ea512c0ef81b918ad317e6428c0f18be339e11b94c2994b547407d824908264e1496384d700e2549467394c9085e10a440987fb0ffa1ffc41683cd07ee0f8c1fa8335055632946468cf71d1a31e46848e0899ef135c67b8ce900e2301c26b8d09197d33de0388cf71c4e37bc62a8d09872654da67bc2b90f2a512c46689990f821efc9ed87852a59323615c8c8d1c6e3a9c7558cf70f2a512c35388cd13321f02646ce3118ba30346468c910f2a08dc6844e3185723a4c676823d28a6250c466944b1c55329615c84d7194a369c6198dad1af632bc11e94530f2a06dc9614ca581f60ae403884d71c621a546524e3181f64c9415c807109ae38c4652c2e9015a08b40bf8d9317fa167c6524bfd984a2ff461a81b7046e514c3ca92c2994b08f4a1a85ed0726250c6b08ca51ade39f6466944a9c6303ec19a827d010e021412c807109ae184c16f925102a638c42d6925f0b1213ac2344e319c621354235925f0b0938c623485811cfa38c46145315872647e60c2876d06e938c6a9c83931ac9339e12480fb258e54949c2952b0ff61ff4416833500c61a04673842907c60fd42758e31011e004c17486090d2a0a3c234953f1b2616b4685931523f2322298acd0b262a4f6c3c4952da08e0bfc86853dba06e0bfc8605315a3a61e248c14e7d8b5a39f4900cc7323f34c5473c4e7d9a16364a673d2c72a5603ec3fe8335049254946738e31085139b6a968c769c63104c12487ff07ee0f8c1fa8e3102a6018c047801305d21824308828f0b86) (ReplayFast.packedGroup 6 0x17fc44688351dbe3c5c77f8f58800f3c7c01a803b008617d479f958d1d8a3ac47638ed50942125476680071d913c9e25a845a9e47069c0b44f1daabe491a003c4b5000e49d49394f179eb212b47b84eff8c4219bc7a987890f0a3da479e8f749da7191c3364ecf818a25bc93f4eb980c6538a75ad27508f1229e45388532aa521269958f528beb3db479f8417083222bc32b82ab05260a44008805322b217d475c8f251dfe51940d18f2300fe2124426886511e605a475a8f2725223caa75ac5212a9d17d68ac8f3f082e106432b829100a60044457829305563b4c76786330c6218b4760825d112617d44258f0d1d6a3c2478e95db2afe3c5a760cf3f05da561c7ac8f711e8212b41788ede8beb3cfc8ac8417083222bc76786311ea618b431985f505563b4c12786570522007402982931116224cad58ec11d8a3b5441884ad09263ac404c8ec8ab57212cad54ed9a5723a1a767c4171e7e106445782ab22b23b4c1498ecf04c53b4e01f94651d693b3eaea91591e7e105c20c86570522007400888af05565634114880b1126219c47895d71d863ad476c803f08923b1476095db0b0e3b4c0d381690a42149c76795dd8e724cb2aedc6371e7b155c9324ec1827a04fc79e8ec0abaf3cfc8ac8f53082e106432b829100a656bc78155d5a2b2105c79f8419115e0a4caea946504c6575444988f113363d4caeb95d522b23cfc20b84190cae0a4402995af1e19575e79f8657101e200431c849d09521c7433c55d5a2b23cfc20b84190cae0a4400888af05260aac75a803f04c6224c47892911d8a18e4aeb92678aa249928acc4171e7e106445782930556456478f863124ce576c76295d52855576e78f803524ce45643188f3f082e1064457829304c6224c478899b1eb1499e8ac8f1f0c623cfc20b84190cae0a440298011115e0a4c93395d7006a098c449884b00fe3d4c0d48f68abaf105c79f8419115e0aac7698ec30f0e563424e880f0456087c269813329ee3b328acc4171e7e106432b82910022575c31c91591ee957667c283591ef1575e7ac8f1f0c66105c79f8419115e0aacaea8293285750ac22455d5808600dc75c55d39bf20e4c72655998c220baa7e8c13f1e7b105420b956706a61cec7e84f3386ba0d8c31b87df2ad13cae20b8419115e0aac149958d1e563ae477f8f3d006e068c31b95b11092219479181690a4214ac79995670e725662791c13d027e3c8cab38f32aba3211c22555cf806e112c423807cab9b0c5c186869505d5572eab79246ab931c4433c55c791fa2212ae2c3930732358aac3c415082e1064172958705c524c642595b090d7230c435490d921a24c2ae1c1fd02f919ae41a866aab83105420b95bf82920d4aadec12529c556ee4c881acab7307ec0be55b78c7656d63ed8764ab6716ec28b55b180b601faad7c03f03460a8466055ad80b656ae0d1807eab53029417555a7812e0302321d58d082e106432186470522018c76355a5900e1054407841708320bb4ad286090d3a0a4400d82e2ab4b105420c82ed05e60b947a055a38c120a42ad0c8f3112a260aacfc69b01620baaacec035130551ae31382a328d5566e3468478a8cb00d40198efe918b5194462559986ba1f7c3b255978a0e565641d88faab27189ca35d46b13052fe695c807e97e7165c2cf8bf297eb2fd45d1859517f1564695c9246ab1f177407a821697332e641c68b9aaa9704f4aa5558d882e1064ac5c66100de0a42ac4c1a319e9561e304801b052156164458893111e23d4429896b08f2030426e86acab0718cc0219570ab03521c0ee557f835201faabed40d04c955ee3238456aaf31bec35655778ae255d6032846aaae7027c346847aa5270194949557184ca55be44988f1089155b642980c4aad736bc1c98c3aaad31ce43b25567882a105cab2c1550e8a0d4a9fdc0b527f5558e0279266aac30974aafd5510181557645b87f6aab7105420c954caab3361c1c58d6caaaf105420c944692a7254c0b4536f82d24dbc3aa555589de04c2aa9c09701895546428888eaa67013ca99554f8c724992aa6c0a505c5552e0b492851305552635685f70cd5551e323845d80b61172aa2c03f02d24a1413155438ae24cc2aa0c5710caa11aaa9cc7330286141aa9bc63f0aae114aa99c63f22b1549613295138eaa537e4ad8890a9af013c93254c38c7e114aa5bc72b0ea951fe31c8452a8ef1ce49a0544f882e10640318288a8971b6c38152fd89da4bf23ffc5970ffd501e206879512a1230646088daa7af20949e7c23f27ad2f8e9e78be31cca13745f54be389be13645f153cf97da399c26d8e88a71b010c2229429248d4d0e305846925c10cc612c825706614b8628a85888e7f1d0c39f52cf8f2a1f02963c34902ae4b0e39c8362a4fb00b49b694b69d0f00fc12e4e7da4f60cd4169827d0c3938ee10e889e9c6b218c0b44e2584421702706c0f528ed37de3fd88090e3102ae05580a10961352612080f329be17b267ac035054218c4660c07f194b4ae41314c9b9032535a646c0f701f200b2645c1b70f2a0eb260fc24109b6513a454c3e10576512a37ec24901f61bf4a9247ff830e1dac2b646fd994a037c124951d194a548437e87ff01ba307c4544c59849210a260fce8d0d4e364a454c0b51d5233d46438e31046236941f082b91c4a38d23ffc6fd0492)))) (q (q (ReplayFast.packedGroup 6 0x189ca15c0432855579641992c0910f050c3998886abc723cc42a95a6abc3050c19e55df896a55faaecc44b294e0312aebc8f51e7957560ea87b30ba5572634a82e8ab83090c413842525a64862adcc01524c9509e26d80f30482509c08c55b5809e56ae31e9264ab5300f4062885511e61122ad2c6950da9563e313803b04c956361518982ab0b3a0c26c8e6292ab1e2c4c68954aaff0174326845a906f20dc4828f3caafb08f440f85e9269a1e3aabbc187047a165440c93810bd129fe1cd8a7eaae30164418556f994a56c2ab3c53f08a553ee058869b090d3b760208edd2521528600d80e8a9130e0c1c2834328df0a0430e48e791ce3b7676e88f2a8d303d4a375465846e4f042f54935926a23aaa1fc0f50dc253ea98bd317084950b641184df25f24f069d7870490a3214441b5317a7822382977d43d0f7d4a4eac88082a4eb018c047527388824bba936c06508cd495e40c87c4a2b31ebc0e883c89fa3206c3c9943e9f571a24778c62b1de13e9e12b82ae9f43175c3a7876f269a1e327cec3ef265d331e6638ce29f33152c2294bf5827a1cac0b488b9067919b6a50866c97e72fcc5fa4f9580ba09ca7c9c2ff131d3e1e94d8f8381321a24ac24f8187664c9245ec92111793dfe44a929a8e2f202438b4f798c423b1ca3492469eeb12cc2724f6786220c5c1f582ea9ea3026406041c7838e170279ec0991e793cfe323805b08b53cf634484788beb191c2fa4f338d160be498b4f078f4a1f8a781c64929d53ba6323866e913322649234edd90d205a2766d257253537c640187fb1b731d7c3f14db1815e02c41e44d698ef654fa68ec0990d1249b423c4d1785aa07341e14899913222324c4c5bb268125d6021897484d73d641358f1f0c66010c290940d0c663b32135c26b1eb10b0e318872b04c60cec09a888a84d73b7478f898904d63b7a160d4591082236a135cf5104d60b041618f030a563db47998f6685873c0c09e853503fe001c14c86330086098c4458135082a104c16184090fbe3dd2452c23529110b0e33183cd101e200418587191ea6001c133841708260dac15783391a2e324c68e83a7046a2094a44426b84d60b067a0826d860a556a135cf511e0609ac4528f7484d704f431980430866001c128841508321caca06898f04c60bb46b4826b04da09a46dc82c105864d5243bc1df0f1e263443b48a5914a3c1c31980431e7a001c6b4836b1e1122963198043000e10542098f3f1dd204f47bc8d6906d63e0c3ee88a49ad3105420b84191be236c415d8d689ef30c2c7b84ee98c66010c0038ee91ef13d76319804304c93cfe1798ef98c66010cabe4edd9dba3d52772d58f12ad3b7678f8f3f1dca010c319957105da0bbc17e8edd2aae3be279fcf1f1e7e3d627a5c1a500fd3cfe02186331e7e3d1644988f11e8718cc02184489e7f099417682ef2ab63d0279ec2ed2af93cae34586b0932723944c9496392c623c422248bf808a4a4a443c33d117e221a6bec3df1af93c9e34f830e914b10240ea88a49e2f04d419d4f0d8c023bfe30887649dfb1954abb4ee38bf20cea4c4c9891e3d3b2644b82729313559c00389890be6187c31986310c5a3b947ce8fab1f4e0d5c1ac873b1d923dfc7c38f0d1e8a0a5401f8ee305de3a1c44588931236219c77e85212b693bf628381690ace069c7d08ef38aa616aa766c04304c63b340034ef188964a7c3564cc180b20a5c6604eed81160ab24c4c9891e063d4c7ac95671dda14ac7b34eed800e010c7744ee3826e3f4276ac6352b9126267ac8007008626244c3889504c63b3614a8f529313010c1ac9567000e26247798efd1dc614a4774498986aa5704308814906b2012c76a8ecd1dda3dd44c48f430f0e3bc47a5498993123d5261bc38d073230da4c4c043281a2622778c5552b713bb620a84192b513b360a48ed50086001c7668ee9852a50b276ac521009656e2766d5c10e460cdcaec8ecd0ea93b0e0038295052e3b0a766d567066e57642948f809d93105420c86952b513b0617f92469d7f182c148496592ca225412f4eb184be190e95986ac8beb016c79340079e7e56342fa80071eb917d62fa8f1f1e7e0a4c1528ebe800f17d47608643000e3c7c3139247111a20d47638eb1093a3d8a763c6471d8b1bec3364ec19ee212a475846438c863ac275ec07d265219b2321c4431e3e3cfc76286431d813ac67588ebd1dbe3b1679f82ed2b0e3c7c1788f409d7b001c78f85f50c4e09940038f1f0bea189c44988f108923d62758cf591d62001c75e4ebfa89e3afa75ecf1f0bea189cab78f1f0bea189c1324eb1800e3cfc7ac8eb1289e0a4c78f85f50c4e56842244eb1800e3d6479f82ed2b0e3c7c2fa86272b1a112447488f51d623b1c75e82f31daa126c2538ec91d9a027c34684b508f13ac64798895000e3c7c2fa82a51305001e78f80430076001c7608eb11eb13b0679f82ed2b0e3c7c76e82f31d813ac678f80431e7e190e25684952b4a3b02003cf1f006a00ec02185f50c4e3cfc003864311fe225412f82930546513c77184ad1d89190e79f85f51e3e00d4321803b00860004ac68eb11f263b9424d84a71f2a3c9c7cc4eb19e7e17d478f80350c8600ec000958d095a127c2498ee91de23c9c77640079e7e17d478f80350c8600ec021802f0c4e105c20c8007289e018c149829104be) (q (ReplayFast.packedGroup 6 0x11a2ae2c441087a1602aacd5c52ab15c0e257812ea993096c22087450c39527ea648ab584f21c82462cd9309b2362a063c8c51a12527c06349fd87f210aa4fdc9fb13fa1872558cab1156a1872b80c34307055bfe022808eadfb14342d756fb84b2095cb2c4dcba4be161a6e0cdc11b955be636196f4ac0358042f356f781520b9ab7ac4ef0e355bce2e082210b115016a0281dc9b8337243a78dc0ade3061ca10549ba9364b3ab75c5ad2dd616bab77c53f0b115bb61ef8caaadd7142c6b441e182c60782428c851018956eeadd878cadd30ecc17256e78b3e5b9640f85eca7034e042f356e3867e4a62b70c197070d51ce1fb9472adbf08c440a859f24af526c92b56dd831615b2b6dcda7072635aab6cc07105614d5e9ab85ea976308f411c8bb0ac034b94b0056d787c65b561a98362ada7019426753e3848a4f8ab68c33f06c95b3e747859d1ce55b361ef966aad9709e415756c9830a50d2b63c221070d58a60c29628a77f08dc1ea93bead8b207c46256c38ed615ba462c23d11895b0641185ec994b06140d648c5a62a167c462407b994a01eaac9c6472b254ca602d93291da55afe1b1834508115af67028e4b071a3a3ab5dc0d924b95ae62cf8e4cad6f1db41c9878ea52700d494956b582a208b23dac7b512a15ace2d7850b0b595ac62a18588913322647ca56af832e0e12b56c04304c53b26764888aad57007404555cb8086572a7fec03500863ff27cac64d1f2959eeb3d8d9e934b08d41ef89a4ad5324ec46e56a780765544ad340c38076030caa8d551248d4a5e0dc94c529cd078e94b847a83c3078410181e2ad4b14d477c56a388d2040c197564bad1201bcb25531d87c60ba24b1c96326395a86326805d11fa09cab4fc3b308115a762d785ad0a7a1622b4dc1c924a15a661d98362ad2f2084a10569587060a42b49c06b051d5a460be8362a84308eca105679814659e2b47c04901155a360308588ad1707441e5568980de0a32423c84701055a1e63a96859d1e167c74448c1904208ec46049938842264c3c7568380b2597ab40c06d0aee11aa736d52f1cd959fe3b68185266559f640f823d0b3e17b2a50c011294130b66178593185959ee2cf85971b39367e6198da70b2a367ab3cc1e901d1519e1219466aca7004cb29567786aa4a62b3acd97073235fa460d31511821082b39c38d18453fb60198fec91fb227447e92c0ace30ee4174566f87260e6c680566d844e04aab35d21925a624f2a33c82728ce24f2994d32900f959a60db9286accf1e749c4566584f20e12b31c5530b5d031e3b6878e8187031c00180c2acbf00dcb2f566180ca48426cdc4db1b35597e03e965d908e266ab2dc0fb048a0374095565981f60cbab2bc32b0de9595607d82450265594e00d808aaca30864111812aac9f0914100564d80ca11a2b25c6f32c3d19b63368448ac93130cb0f56478d124a0ab22c24502552e965d28bb907b22f1a6dcc8050ffa36e2443c439110d3ac63168eb09d9b00ec766527d866249f273ed3191cf906c611e81b0aa2f2014a8b5387847a4e1a1a7c617069d4a2e182928aa50718ac9414e6389de398aaf9c03b2be5590e312942e9d8b18847625579807a11227d0c8151f41552e3109578a71b18cc9c6552d807e552a6a4c4db1a915366a9691d2a89f2064a6c540f904a503a9f2c3d727c9504611f9410a4b7164c92d5241a89e4902b11c52f2c6131fe32896228b2331fc2c856118482584245dc59311753b0601d8ec0ac8300fc1314f93849e3e4ab1fc03d08953b1e3108ec6a4ff18ac93f52ab8c424aaaa97c59f2a5d4f461f093d0a8270904a0953b984724ee23b7c5d70edd58ce17c9632ac37064cb0d4a158ef62852b1ec3db27b93c0e14f8f029f3318fc7cc52e18ee64b82645c3d91915550e2a19542a8b308d4a2c563b846e514a986c4332619263e127898e927b209c49e54ff861253faa3bc54f28ed4bf607e92fcac7308641118130ac6f58dcb1c8b1507a22952b1cc3d307be28d2b1bcaf916520f6451c56358c4a266ab19c0970d160b22b18c62f089558bea1982e2a9b71deca6d562d8ca2194c408562b849e20c4445825c9f4316647d056298eda0dcab13c0a5014249ea731c71b095a04ba5f4ce8117d2136c731562580da119a9a1c01d03224d0ab11c68f0c6a1872b10c5cf0b921472b0fc65908d15876034822cac3709fc1c24c9f854e327ab0cd1bd2a7f402c0889044aa77192413945e38bc603f41164ea3847606b250ad53f032e15042c34a139426285430e4b858b2654ea5b8cb710b2a2e12640c5d70bb63a8a2c8cc81191232042c88ea2ac2f0ff497f56158dd61872b09c805113d584607884df29e24be2a4bc237104e525a4d7c827135d583e35388170e0512fe07984dd0db212fab06c73b0ec9532e05282e88bbf177ca65560b8f4a0cfc1f783c704420dfa383c4eb01fa092438356098db250b2b03c1b92c0116362c689ab2916179ab02c23703b9580e12084db28a5580611b81deabff0e341c58c88aa77207ca9d55fd929e239496855fb8e560cea45dc81f047a22ec3ff55f99236141aafbc5692a7157d60fc80a5060a52eaaf9c2ff1ef157c640f8c84ab5b00ccad655ef83f252eaaf3c2a32bcd3c8e09f85271e4557b62968754abd749ec14846ab92d61aaaacec2a52b3957a605282e6abcf) (ReplayFast.packedGroup 6 0x5bbc2d655bb872656ea600cc012f914ede411823d276d457646988b328d1439ebbd9768a0b7416c8ae82f121cd35e60a98518995b35e465683cf19a130061cc8c0099a7384441393472432253c4728cd3084a59d41cc83db180d5bf615d9468abff202432c97052ed93846121823b18e53146aff8e1107323142b3ad675185150ce11d8235180d425e251909694430fbca194a0b94162882b02c1b92c09425e3639761212d535672497eb1c95425eb9286f30de25c0cb2680872df62024a6a84410876009c0158b27095e4c0cb9482450fb61734b4e817d23a2425c59854d5ae061b4cb9286f30de25934b7d86cd0d8e202498c875b29aa5ca4b7e92010b5a46f4bf88d24a9ab021c07d96fb101e20144068809019a048c92894d502a61d1abaac5cd0b5d5c9636387fd0d1e203c402880d2eaa13acb9997252f1e1bd463f9337055d5d563639761095e5ca434786c72f0e1b3440494892ea95ffe5a19793141954be313932e95c320144048ae09cdb39b4a978c72affb209421257fba3422f4486757f98b0e4802bced0470f0a412a505d79d0732282abfbc8250e055fd670284d91bfd4b2e9659086a75f4ebc38057f3847606aabf8d17f239a1e148e857ef829205f2bf6c2bb06455fae26c8e40afd313649db57e790464edabf2c59f1c915236118948c94030e641c68a00afc7090c41385ed25a653e2bf0cd9526ca33aab96c9770dfd333eb968ccf079e32aabefc47d099d5f7641286ff2fb725f49ec4d7987b60f446bc572d87b60f446bb56bbaf161d1ab53c0cd2d755226b8d9488a8df5c6c0cb96af2e0251ba997c2f12d4d36ae9a9972d265d04b610d82270259334e6048dab2fb65d4c66994f927b23a9abedd7c91c2253e41ed9559186536ae20e8425104a36aabecc35500a15f5e2aa85aeafab33a42cf8c06afa7364c2cf8c289b5733ec1ed8daa81970b44065831098135dec11d823518115f46be883d307be333abe8ce3907a233e2be7c0df09615f362d7850f0b595f2e0aa8564a80b1e540db9404a9631e4ca585405a80a1f02be4ccc507163032be3c23b046a3032be2c2cf07d60c3abe1c75b26315f06b1d92a728913846aff8e109beb31741c58df4af7f037c18b4b278b165eb2510cb2714415b56b6a8366af7b170472357bb8e9e166464d57b989b63902bdbc403062d5ed63659764af67096418657b180ba09d2a5ad4b512855ebe40a859f0bd15eb66e59200974f08ec1188ba6af570fac1e44e198f263862bd4c2430bd91b3e367861caeab0adc15780632ea95e9e4b887baad6b5ad401657a582aa1472bd1c3f508555b561f596d4aea30cfcba883c6af430d1c1ae49938eda0e344c952c3a9924b0aae5c4031b712f4631995ca979b01140454b9997a22e641cc839317992f465ef8ba307162f42bcfc7092ec15646ac8807eaa5f39b4a97859d1ce137862ca8de0ade7167c2cb8ddeac030d0c3a355e18e565782100c40102de0802602c80510125bca600cc05071a3002629c1b72c013126629838d18915e76505838d14052c9e593838b15e55e6e27784b0ae835d046394d1787d60cfc68b57998eb60d0c1af56b5901e20340a696b4af2f100418b569b839a5a6abcac5af22fd5e4e2cf8b36af23096c0a89250af1f183c30a86f4af0f10f4bc3578d99b6386c1ec8e5aaf17052c0be578987a6332abc3c43f2e4a5e1607e84ceaf07207c4108e56932720844c957818c565a0a95ec03525795dfe0359754aefb392c747839918e95dee1218237047a3012bbcd61b19855dde34b82eaaeeb536c90057738c6e5c3abb8c6392e1d5dbe12280db02555db632c8464acdb086cb36576b98e60e6474553f1873239a2900d3f124010d3eb0d834e9b9757146e5572b84365caabb4cc670462336abb3ce6d24015d9612c83109ba3164c6e8576381be04babb0c6352e1d5d7e4078805101a1ff4b16970f0c021bd2b2fc62b2cbd5c963069724aeab203c402880d0ffa5d52baec0a3014208b2badc06908d15d6634b82e6aeaf02b41165755a66e0a42a4cc21929315d4e19f8f9d2ea308841c156b1ad6216b2a97d52f1d155d3e14882aeae9b008c0be574b896a3902ba1c3932e855a2e12c825b163e5a2c57c572984365ca2ba4c79507ae513a9c0c59b27015d1e0bf8386a98353041d556678bae599c531574583724a1aa4ec69729395d0e40a82310b3a058c3a795baa7371e4c9cd574189b231aab7ed6fd0b11535630c861706920d1ca6a802cae7f1d6cb9ec8050ffa12bc3f14ae18eb61d1a063c393018d282e505839315c15ceea648588ae732a7454c861cae6f095c15657358482136c2f657338c16184437a55bb830a1db4add573184361612b97c3830702064c146572d839a0b9ab95c22702655ca61138130adfb5bf42c356e789de04ba063c23d2dce4d342cf881f018d5c9e2868584ae4b184c37a488784aa221ab91c4691ad13e8611e8fa0ae431a3c36a571f838a0fb4b8ec33f078d5c6e12b825b07015c6634b95e8ae2f20143fe84050fc55c56a03879507b226643df53b38bb64ecc3c9893b12b15c4e328867aae23322c1ec81b729c95c3e3288678ae1b1ff4a9556158dde5852b85c347078d4dfe0b185e726fe06aab84c80f101a05140be4aa39b2e30a42ce8d8c951f110421e8aa31ad22a3ab83c04b02f95c162c28581032a))) (q (ReplayFast.packedGroup 6 0x30446848d0ea70308dc0b19380a16f0be418090b69c37386c9dbc5cd1cd9386eb8484d71e8a5cfcbaa869f0dae4734805917f054e34f469f8c17293a4eda667cccf1c355e1ea4e97e8ae8334ac68383db193125f64be93d89a63090cba04c1d9a9e34c41cc8c1caf0334bc11a8c9cae8308dc64b573dae8231d2b92c4a3025d566e72583971d1d25f64be97f6a2b7027cacd50e5995a361282cd05921ca0bc48ad4fdb85de3f6ab84c519025d4ef69de8448a6ab01749aa568384b20c3a95cd2b904b9444631791109ac70e5c1c88d62acb30a847f955ff86ce5fbc1af55f18c62475aae5c29b214d443e3158625221d4b6e313862d0c6648828fec65b0519478696d86310c66469a8eed1dd0a6a14ac8fe51dda3c214b48ee51078a56441aac2c2972f01502e8a782f3239d4e3e8e8853521114d968d391a10a6641fa922c04b0a925e2a890d245201a44847f35245a48a4e3c8535245854a0a5c8934c9f9bde327c80682a31fcd485647488f508f544f68e5852d0a6a467a890c2a505323fca874c7290ead3ff64808478915b43a4834852d21e1146628c8f450ca222b433f4fefa01e3f9c1798ff8915b3d14ac285191fde3ff438686e92e325cac37b88090c061d7c31c8499115a17342e385af0b0e145c73691a1201646cc8e8914f239e433c8e2803705e614a47d548ad9fde180c37385cd11593ff632895cb0cfd3fbe28c8f450d01334e7398e5f09b239c2597cc731852318462a8c3d2a0a31c2570d11d20020a5c8604a219fe63f9c14a90008de34704179914c8a335614b7a84a50a31186e3348e8a8a3312acac285cd01ba547457080df2df6186c1f793650dda532c1e686f11442146406c80cd2e5602d43d998030c3a1d6c2e3849919a6502c8a6868b165d186e40497c30c362c6a570c51914425cac3fe880f101a201405a958501be0374b8c8ae1266e042c89094992e4a17346694ae1aa3a2014a4c97252ec22b842e6972b0f661bd434287df165e334ea8e97611e8a2024736969d19a634948e686692fc12cbe8e09009219646fc90a82a51ff92b8691e918d248a3652510c519019a037cac28f45087a1964b25975b2c3e007c5708a212f852b862e69733115b171c2d795fe8a33146424c97848a33561437997872a3a173406f80dd165e5e3cb8c85c701b2033405a87df098e1bbc7a2964b2a3a2cbc40294992e4a1bccbc386eb0216600c4568fef0a322b82597ca99227a2cbc59b859b14192b86570861c8a330074231817d0b4e14649d197c90df639ca570c46b005a0d2428a8ae09fdf3fbcb4155858d8e5612890d009219646fc7f791212e1156167a2973f0fc25cf2a05d51d1e8a1b5ca0588ad2cb254747a286d710123494c0d97e93032331caf89584915b5cac40486f30dde5e14b2588ad070a4cac6f748ad9a2634ac69f8d07115a3482a05d009219646fc1528d2b1a7e502c64c573f8ca24cf2b9ec68f1e8a1a7ca8e86d70da61b3406e84a72e7a5cfc3b0981f30415f8674497e11c9560862d78e6d30425fa2c0fc6f30dde5e1c736981eb04b45448c982ef21a1608e8d18ef921a1596632c964b2cb104ceb9594990266178cbad5659acb21bd2c10d00b219e0a948e6581fae7244f430e50978ebe425a669cd411a5632646698d20b03b20143fe87e31b72425e3ad934e9a73350469e85931a713fbe84b8feeb0375ffc59358199c923a2c744981919d15fa66a08d2b1a7e34d469e882104865fa2c0cc2350cd25f72a4ecd411a7a167c60b536595fa283c59c8b311636426451e513d966e2c649b28a3aa203350469b85991a79425e84b829f054a42ba84bd101052e44f27a2d0972eaa17347368f45239e4114a4e87b3091612748d991a10d1218ac9f490cea93b425cc0897550b9a39b47a28293021646f482291cf1a16433c316803b253655847c1914f23660964992843f293a0fbcbe14c4d871a3132bc0c05925754876310862b24395c2631392ba9e8b425cbaa85cd0526037406c9781023a048c73697092112173473691cf0956468486780411e8a6032bc0d09730220334bc098172eaa173414987b30956126473691b3239e468486786890c563ff2c0bc32b2eb15e0684b84ab2eaa1734149810b1cda402c8e791252f024682c0ac6892295604e83981a321b94aee01a92bb04c5211e4cd8037108d5ad612d96b4abff587caff801d0a39604606f97b6b01f450ca3d9036a243016c02c91209ffb603cc06825f05e63ff2c07c893111e23c44b58f430d620bcc8a357a58e8a5e92ab0c09705e255827f2c03f1fc960363168262b01718cc997580986ba1f7c1b1547b8d160be404b947b0181601e31592f09c37386c66d5805a1960bfc82058019a165feaac4d00b23564744867917f2112016cac457c3900a1ff43f18db92f855f268e69801154548f691e97c8b0071d7c3205801a1a2454417991d2afd7451c17990c4a293431c1799148aec35d8466b8d7f07aa385291ed23d22a60bbc86950e785ea48fc8a94c099812439abe4d145232a0bcc861578f900a1ff43f18db92f1d5566aac8c26af1f1d6cb0a5683a33a402490a968322455da641193c09c37386c1ea8d82aec35d841ed83d11ae55d8665383cf1995334e41081b71149186e00c843d0c36009c5938cd3167137ee1c98dfaace75564b398c32ae4b0fbc1e456ef8b5e) (q (ReplayFast.packedGroup 6 0x20ac2155861806201f2c2fc3df2825617641185eaa82f1ae4a0b4a7f847201e453f585b80de616a921d2430521616e3308468b0b34bcc13258578eee161aa74c3bb29d1615630486010cfd54963189524b0a7326403c8c06a9cb06dca729448b0a3006c07f828f0d65613e3a0873d102161363b988110e821622c25cf4311da1382c24d2110caa5d6c03786b2b08f195c1475253902a1e54a2492530f7d139e27388ed922e23b2c22c7370e6a2042c21c23307c202f40ef58418f261eeac1fc23f307b0f74211583b847e0f3c21153a781ea4e9ac1cc3df2c0960de1cc95c08d9f18d433c46bd8d7a1b3ac1ac6d909ba1c0ac19c22709a51ffe0c3876b1042109446f886d125e263475187ff0a5a1e32b61c1870b2e5b0ac18c4d70e3d60b6411982cb05f207426f982d128e25244c689770f161fbc382582d8482137c2f6408387324b42040c08300020202893c04d2a9d4426884912705460a74853582b8cba2042c14d62d0cf1609ebe88680b043195c1564dcd8db21b6c6e6576da9560cd4379976ca6db0cc4016936d00c60cd2c0fc017003e0232c0ec23f12f9603e11f8422aabb1b6c3818843064d4a162ee84110dc255741934165807e098c9428164a58f185c30c92c700593bfe31d8eff0da9601e03484ccafa30ab432b8678ab13182c33c538f8caa19e29b2d589271e4d9254cca99153a00b2bc6c60b2eb55e1e3ca8202af070d9c1ae873b06a55da62ff86090da95c9e046805f00ca134a884d18122124302034c46b00d2227ab8bc23307c202f494b4201843a088c06d964f040205d46465507900a1fe438c53d9900a1fe438e4203879e0aec41286db04060c94103820d2a0d080e45892e9119e236c1d7820327b15c0648788b482db19d433b92e282cf05b40028166ad5f547c10e86b2a8cb208ca324c9587a63252673c0b12b3e339c016568d992e34cc1ec8d1ead135f44bc656578656472ab25d04705e24542b15c62b2af154161219504ac531a5cb2b510f8c66443a922c1fb2489588e34f9806974f08e45d355e58ee65c9aa3dc81d2f0527f641589fca83b1dd4b805369872658a29a1c6e128394b863b99342a43b00dcb114ec18c5a3b027a2c77b2d5d36e633096889b1f064497049a9807e58aa41cc18510712036bb3917e8a331464201880d2f7d21be032968c901b1b4c28cc8091e8a14644d486810e1a1ba48e5978710de194433f8db907de18e4b25951d0f66042ca94880d26564da24d4d7552a3a14647a288092a524ef44d48049011e018c032921726562c9c8bf49a99e8a1464a9489a92eaa21bca8e87b3021620242e68e6d239e45fc8d09045243a4cac01e947b2ea657948a749a9aeaa146409280452a3a3d14404880d011e1d840318e6d2f0e363c4d4567b8aa251fab25c75f0cfd579634b82e8a7d35da4b605369a3c2460c8609175206e010c9f4980f0d0a0ba2406c8050ffa21bc3f183ef2e2e3d1428c8b712a52203c40680450246023c2e395e4a24f449c14a90d09b3f196cb254d8f9b3e4da2437c86f1e8a1464a8e981d0e165cfc34f88091352363c9959217008e59eac0ec51910de3d14a8e869f2e7e20244d4932b2f0e196c9fc86e91b1d5e1e90b8385008a5ca26c7d32b0dae196cb2593f929b61bcc9008d8f2f0d26a6402880d0ffa45fc86091812402527414c911d2482196cb2594da90df3d14b9f886f0a3254743478809277a4cac4d485ad2d5e4a641a1865b0d9a1872b9fc7092e7d21be28c8f45101221bc31e804908a6023c29f806500c244fe2c485ac90df3d1428c952910de44fab3dc7e10fb60d9a89fd0c1230240dc8ba86270076607485b88f3302e22548a182f104c921be2c58f450a3254744048045218221bc8c0510985324472437c071011e018c90b911d0532350460b8d2b1a32208411d8425030a21ba6cfcd9f05460a748584d9fa2120a5489f4c7d872a0e5c63e4c2d9b3e59ec6165429a30645d481b90c10c566074a14929ab03b11247a1803d2041606640f85e8abc700f4af18448a16f4604860911d216e45d28ead7f10f0e1e248ea57f79e861a3404f84b51ff94936092871a96e3005400e808e96d72dac5b88a1e96d7493450c859716d549362cf85931425416e811905aa497492cbc7924d05e24122bf4c065011d57960e9935cab134d942978531211d50ae2558316a16f0a64883503196de2dec27a8b66a04748fc85b902305e640c285bc2ff216d4ef600b801f011d4b2e032961ea397018c8fe513dabca23a2883c633285541d689e910720e944f6294853520e1425e31780410a6a4ef270dd13d2596472a372d0cb237e0a6489145199e8a202428c8e1b2fd25fdcbaa98032cda1b941c2932b22fe4604800911d053e5272372c8090dd21b9412b964b27624d9cc0e94db2e5e425c90083552b11600e1fc81c2afef1c3409757e98e1604ba644c39719114ec632d828aa06b208c9d887029c3740d420185191c360c5a9b4d3691a555f0e69597c31a815f8619f9352acaf196cb2b57c9a002460414f911ca06b40d47a28681193d40d67a28d071e8a146409784d72a3a386c36b8d2b1a7e350469e8243206a4f6cbe1c399182d40d6869904905f625f2462c8c51b29343e17d90349a0b189c02d92ba9a033414687838d1a0130466828c110732343abc7d24b05e64932b84cd011a1a) (ReplayFast.packedGroup 6 0xe2ed85d70006245c7bb85111d2a3a743a78c809c4b088411396130b81000e48b800309ae3abc76b8809100a131c71285849daf135c48b8ed7044e3b4276bc4d700063abc48b858510063b2c768c47d113d3b2e11184c90b813abe2c18581044e301640484d28843521c21040038bb2175c0018e809143133426788090f57089c2c440038006175c2e38e8c8a23176c2eb85c71d49000e2ed85d71cf2228428884d70006619c2eb87ab087a3abc59b8c049d5f135c45098670a221eac2ba843d1d663abc00182090bae20140e38b3719d2389cb0a874718e60cdc0b197108a23135c00188a130ce175c2208ebb0ae214442668b372c293aee2ed85d71cf13ade32a85889d670744a0d4eaf8bb2175c74b8e808d5f5adc35793689d2f170c2eb8e709d2b176c2eb85d90b863a7a602c4cd113e15c423082230f4e17023d5cc0509991e9e3d387ab0c392626373889e929b5da4367493781fa134a49ad70f0cf2195426948a19142245e2ec85d71d01244e07e932291433ddc2ee85d70b8e11f42e18e951d321d3c74b4877802e00a40be486980265d323f9c6530ee618722d1c8290e3911de37d84768b43013c2a692648a07011ca3044e1807a02e4480844888ef17742eb847509c209de48a89028007000c13b86390c7a140c26b871b0df611da281c63d1ee511de2eb8e88855300740be4277800609dc31c8f390c7a187c15444598bb2175c2e48e8085533bdc01d8fd505fe12447c38fbe84ef12ac001c0031eb501d62ee85d730d9000e03a8f770c06187c1548003007a1164c25844911d220cc47a957b01723cd47968f2f1e6e16ec2b8853d0a2d000e7bb861f000614a4281883b11de1112001c2a91db612bc7bb807505523b6c30f85dd0bb6175c001957b08b209dc29a929111d6245427086fb1f9a3f4c7da85710a7a3a7222cc5db0bae14bc3c18445126a168213bc6030c3e17742eb8277088a23ac48a84588007187c2ee85d90bae23e44198917120a23a427084490df6000c23b987c84ef180c2ee85d704ee116627086fb1f9a3c6c7e995431f6909de301861f0bba1764489891511ea23ac224800308ee116413b84991f76550c7d642a980ea198c32082a909c712bc77042a98c3e010c22488e911ea02e410ac4971ebd02e62ee85d930e101d67bb860301723dbc31a821511d223cc47a889500ea3b5c75d847500863c447658ed10b76126442d8eb31f263ada03ac8eb122a23a447a85dd0bae3dcc23a84e309c2044403a8edb09323cba03ac2a900ea441a22cc4991e250aa601b88f3112a4ad4477893710d2187c3f8820f04121fa42ed85d708b214d44c795af220e1a9c03c90970552168c43b445991d2042c47a84750c3e00dcc2588f3112a180c4a68cf508b23c2c7ae82ed11421fcc05380a51e8d253603c910691433bd41308eee8fe707eca5d445991e622544a642a98a6a059a10ac61f13363b5c75d804325e902e67bb80b90c06187c2ee85db0552014c03287f3088a23a441988f51236116423a85031f623eb4130821490b715249a047f38552019402980b90bba176c29a85290fe623a441984591e5a3bac7d847f39e864bd47808f35007a491476d42a981723abc15488e925ea00bc04542a99d5e538c10a42778a4214bc7e589891f7909862a48988842b3c8405c98650596010c7a188f3112a4ad4477895b10d2225c038861f0fe6083c104821504c2044c42d885710b2228446192e910ea25341928efb0d4e441c7828535212e1d5c0ef85f90e5605ac0b3936900160e6c13b82a89df73d0c4798895131e3c124a6c2f31eb909867c98f0481733abc038861f0fe617742ec8209042a1fa479d8043309661947a182cb11d223cc47a8869112a20cc78c86351f9a3d341308f1b131e0bb437f897b10be044c4d680b905e20bec4a684771e9e3e447be8f811f81098630386050bba1764023814b005a025423b8fc1014e02c477d8f4f04c20a4c0444f4d8bba176c029806508b23ed278ccf3b1e8623a441988f3112a21a447a80710bba176c7a68f191f1e014c03284591f653e3e02380891ef70a4c8834f4d8fe617742ec8209042a1fa44c782ed0dfe25ec42f8113135a0bc405c82fb129a3d3423b8f8f1ef60ecc9928fbeb09714a4c3f4f3b9e763ce2757c10b1d5e014c03285dd0bb6175cc3284e3122620cc22c8f2c9d5f042c30185dd0bb6175cc3d852f0a6a14a4757986509c6244c48a883311d64bd400084591e5a3c0479a95431e6d3abe085861f0bba175c757984b089161ee085861f30f561fe225939f0a0561f677d84991f81140e2ec85db0e52140a757c0431d5e3cee31a8f3ab0f717742eb84e311da1112757c041007a00bc30386050baa3abc77b8f19024604740a280cd005961e6053802cb0ef5d740918bccb0eb02940164f118bb2176c294872930ea1132775c0430c06187cc3b8eeb05fe3d7477c8f830a4214d47d689891e2161dec3b844d11d223d423a84991f5961de29a92451e2161d69cf850292330284053889e88eb17742ec868908e901f603e884d123155ee2ee85db2af561ce1519640b0e3026423b586f8c5a5902282c5d90bb604fc282586d8df61382c35c14b005961a64199546b0cf175c2ee8e64b0cb17742eb8f43309723b427142cb8bba175cc25409b9146026c16581bb10611cce399833ab0c7))))) (q (q (q (ReplayFast.packedGroup 6 0x5b8631d8da491db23b427256738e3a1c7c32a935aac1b58341c25659867e0e1ab09c4ed0e35583632e877b2ae9573e26c8d34ab8b484c9198535213d4d5e11b9356aab303f42768130a54f4a9c64553f5846e4fd2aaac69907760baa965c6e72595540e1f58316a98b1a3c3488810a97b167c0c28393035d4dce3749372a9531b4435f861ca9070ca4a4195c89b4b4c6430e869524f5366e3fc874681935214122822d0262032492e4bc38d1e1a549ea46ed9786366c6d242df85be1bb49ea549582aa4a22a45c2d3061d4b6e298943099cf567c1f58ce6a21f1ce428e50efa5b6443c877862121d9521e1fd93209e0f20ac783547984b2019421e804530e9509600482c8a8374c3401e94a8a63f1a5498f5405860e53f28e5c61123954ff6b06835ca7cf0104224433d8e560cf29e0c03d275f1894324866ca6e720a438f536f8ff65cc268dcd2f071a346a9aac317014a0c3a473c041027a14c40d388e6a6471fec404871ea63f572417280a906694bb634a83090da94ad607d8334a4df03f437384ed113d495e34a83092995243612096e4897b1dac2cb818709ba1b6407984bd121a15b2873c3cd21ce4c7a4d3c9a721a60bec82452539a0e2ef403c8c28a4731decb7048a7914e3cca8edd1d720960be48aa51cb85a6493a280c1a92b6110e602d8439106620c42809546a127151c84951678982616a888c60b0c0619e2874c28f115e019c93d49319262224a84bc8331e7d424e39c90918b7614727fec279066921ae0c2886b26d13f560db83d903bd3f4e373846309a53f36009804527f93f2e2dd947684e304d4128872b027a222441882712bf53f062f094789f7f182c301867e9f7b039cbcb4fbb81f63ed612280dd2aa93ece1f1842a9f631cfc1a94fad87d60c321d5c1b70755071e12381c69f4b1ca409f936e876b0ed41a94fa3a286459c1d291729f3f0aacbcf83348237011cc354115822a081c08d4f91881e061443f4f8f8e9a1a943dd492584420f1a29dc5e90a7624944a24f87903606e445245b98bd6522c2dc4f8187a24f740db95029efb0a6c14f878e9edf20b42154f4f89b658ea7a6c7a92e153d1e1fe98629e775da499e4f398c4a573a79bc4df275e4be279ac2e301525d5a796c295052e400278cd65922393c4636d8f0b904660b426f93c09e0b208cc1684df28f93c0611994249d9318b47644efbaf4a35a2399c23b2929050e0a187329def189c12f4ef5a3960e12777c803078d3bae2248ee7a94e02fa76dc60f0c0e19e274ece9d2ab13b5e31586250c5e48e2768c62522213b2e0a585849d9300ec17f8f868cf71824300867a9d77183c303867a9d5f182430086789d4b536c6dc8f449d430d041bf4719a69e1c6274fc62d0c863b0274ec41b2ce53a5e1c482692239395612893549c5f12d42b48e609c4b3ff47a14dfd8a5258fc9b990e89be7206492b4ddf9bbe424c29490909bbf14d429591da9b3b3b249234cf3905a1c62632cdb9020e616a627c2371935268ec1692d32ff924ee10d842e925b24ec496499f846e317a3c5c3572531073e32a84648397073c0e54475808a61e20e3c3fb28e101d6a6287be8007619c00184d70f1618ec31b871b122e11f44cf878b09ae071c2eb8e89000618ec31f89170e921fb410782090fd21f4c23a80751d1a17242588fd30f763ea467480b5134214c443d81da8f17071c48b878b00061f4c2e18764933f245c0e387fd0ff2000c26b847d0aa613342ea85710b511fc615586808f571eac1cc838d189d1eae63283931bf91e2e48b80030e72071c3fe87f909ae11f42eac4cd1d96227a284c7ab09a5071e48b81c71d2d11d62e18e70838f071c2ed85d71d3a3a942ec8e9f0baa148400187490fe21fb410487e913461a7cadb87bb0e461cdc39c899f13322634466850919e611f425484af0b823acc1118e2f24aa0f646f9940519163a8423a85310a561e2c7dd866709c114262ec85d70bb614224d1c1c70bb6175c74e8ea50bb23a7c29080030e921fb4107820909ae268c31f863725da3a8423e85c9096233cc05a8d9d079a0f6471781d11d66146c7124d9da98a4c3a4d1c5d50a42000c74e81c70bb6175c75285d91d3e1d243f684d70eca1cdc39c847d27ce17242e08eb31bbe33cc1118e2f24aa0f647509253261e0aec4d18d9d11ca5164bd18e549d3b17642eb85db038e171c74f4e9583a238963d783c69903268c3f3c8e5084517560e38c808a13172474f44c78caa55d20e3c1c7122d01d600186370c7e1bec03a8fa4838f131c23e81c70b8e08ac2ea8003308a148473687650b5e18fc31d86371f4601d47e944c79012071c11384cb0b125acc2c341c7922e135c0e38ed0859714842d741c7922e201416587e70ae2131c75981c70b8e175c3f48209041e1fb400187491d1a31cc67485091c4d1f9e26b97de8dd7181c30c87648a130f64a5e87e688ef18dc3b244758bb2176c7cb8f9f1dce050c284926f01710b2e48b84d71da211d423e82ca88eb000c26b8e250e722024ae286eb0dde3a5430e42cb800618fc31b8e9d00ea3e5c23b8fa480eb01d423a8fbf1e5e1bec165407591ea23a4481891500ea3d0c79c4e9d800618ec7b94e2590123abc2c284c71c493a562eb8b368397072c01640038bba175c73289171eee175c0018ebb0a1639c42e38e8d0e9e3a2a288c6e72e1d) (ReplayFast.packedGroup 6 0x6b43c68255027a188c14f864900b200cc9468863112e04d444485e92a760cf44a186dd280d0c7e2e78a3284e71cb43a5878c82d7230ca2d823d02d606b40c28ae282d7516c11e88190bae148401985e91286253c139813b02d6218c09a831f166a06fc571833d8eda4da419e878c863f10c421f84411d66171451b89b1146606f4ab8931484e724e4019852128b610fc220939d166a3acc2e28a371fb628cca03878f26d23e4498a831f0c8a04f402a829f04e605ac433889c94af10f42208187030a281a4f8c5cf1fbe2e4c40f8a25047a1d24a2d8605004e184c52b85530bd22af44a382ed131a2e141cc818b16360b9cbd386d513e2297a5c2c81f28b610f4220878d170a5e3e3b68a069fbf173c7ef5059887a110455d8d6915953f6e21e84410ed61db47ed4ee58dc23b927efc74928b6154c55e978f28b62af417680270c26062c58d82e72f4e12bc7ef85c3193641641f1956eaf4f516c6298abcaf1f0f749a356ad96d235a4575565daf4e251264dd45b189e326c11e89f4ac0f4c0458d5581a1822f448ba556f8f2a1e4c583550185ce492aa5cc31706220f9417554b5904a1c12567c6d90db62d5cc358acea8b7283c59c859f168950d6c358ac8a6ef5604c07536796de070c4f14b598db62d6299fc79310361efa984c2a1286142eea808c8aa06702f44524fdf957a3f7c17d82ef20653f7e55e902905ea42ea7d9cabd1e2f2e448674c53a816433a5c8d14f05e241125c3c6332d592dce365867c9617240479e4b01838a0f0a56ec24f00760264a2d4ad98312137ca284abd957a560c8674abd88764682535c81918bd249619f838106fe200c49244f9b0d223a227bd0cf201610ec21e8a6b0526468401b91ab00b611048e2863322fe0ab4ad79089157a0da46b48b3309ee4744294943089ef10ec8d0863308824714a18826306b213dc27c888b1e2e45c255ec0210c1a2b8c148818b071655ba535ca6b22fe0a6c892936703160e545074ab98c56266a549c633248d29feb2e807e94f71934bd847e390061f8a536cd6916e5281e57b8d6916e927c626b8a07105a54ac4fe89f109b62d7a52fc82d085608c42f3894924c2106c0c5882d14be2b64a9583f513e229b455c4a5f905a3ecc52f4a778d3e5e3a52fc2310bce2524930841b031620b452f8abd2a560fd44ea8a9314db02f4a2a4a5f90320f3411885e7128a25c44a188cd0dee10c462992cf2892094c17c8770945313a4503c43d087e61924ddc4eb2f09137606f830c8317062c37e8b1a83172c6c0c589bb09ba51cc51e44dd93fa276cc358a071aa2290452b8a51102e137452f8a2889bb61ac52084dd149a031c5294a079aa227d24ddc18b1636276c5038a6d10560fe44dd949f30d629dc56e842c94db61ac21e8441143a35a4a4f8a7714da294453d8b6f26ea01e40c38b8d1026165c1cd8b831fbe50d2536d86b16022c2c5a88a6d14fe2d6a585cb0114be35445144a5f89ba03cc11c80790232297c93089490bd52c06409881726ea295a52fca5f170d2b7611c8247148228a45268a5101e601e47ef939294ef009c30986e91ede5d5ca8f83e3043a61f252fc0f309ba1b643349308943b35445194a07831627d46a88b1a93774c04519418b9636276cc479607031626ec495986b087a11045038b5f162e2bdc5c580f3081a06dc6b4975709b62dd45c88823270d281e1fa986b140e0f6450e8ae5293e4cfc9bb8a6c943b281c0db840d07ea08cc2ee80f3143a2bb4c45949f2eae210453b8b8310ae01e426e8118943b0f643ca823309b64fd4b1d97c10d3e251415c88750626286e05a8fd4940f24ac119986b16022b7458580f3293e136c52f94b92c7526ee0c596071256276c119986b087e1104207818507ea281c4dd8b011616177407984db2c76250c42081b303722c1c2e087f92f4526ee0c2840f05da08ccc358431036e0f6450d89bb16ae206450e92870bd2317c3b8810f0dee13c48c64a1d8b3e2d6a50dc1b7030a103c11985dd01e6210410b887311aa3f54a2480b505720c32503c3f504662d7c58b8b8b0bba03cc0db8f91129e4be47b78b908317276cc35818b01e628420c5d86b1e9e581c49589db0466062c5128a03140e1e541ec81b707ea5d5c2158a1b143a1feca5a92f8831761ac7a7892b031606dc5034f4f8bba28420c5d86b0316253c5088a251e9e286a0c5c40f046621fc0bf818b0c2e1814309860d087a110450985890ff65e8ab03ca9d13b661ac59c8b2d04662d341f080bd09b658ec4a288751faa581c57e5891942e3acc5034afd887e110457e8eb31669623e4fe8b1ab11b01e47ee53a1a742581ac45c43d088206140c3988995da35a45b658878d4e4b3ac42c9570eda1dac4e8c9d11ad2278ac41c21908596206c408b8710462e32c40c81d103e2e0ac3fd24b15313f7e26d84df16b13f6e5198d6914893f667ef8fdb1fb129fe3348a7eb0fb0ba493d587b8db25f9ac3cc7712c7561d6422807eb0e30cfc1af586d87b24b3ac35c6f3087a10fc08384d4b0cf0aec60f58658dce133260fcc1f284651a2c25c43d088206140c397a4a4e3041c9384dfd8c5e37f2bd2cae71ad22d82463c23d2f5e231c9b4575787ea3dbab4cd69906cd5ae6b5c8c6098cb319493d574d87a65eeab98c4e90e35587ea68961f06695c2e3ea87cb10215b962758497113d)) (q (ReplayFast.packedGroup 6 0x11040be8e1a89f7171c27d499f87321da611d97fc8e072d140b5843d08821c0a27dcb4528b613ec3b48b79133e270c55e49cf901216224e1c16b0b5d26fe21d843f01be5e6a4cfc81f28b610ec21f86c714522d4c4df89e72f36174405a8a49036e0f544cf49bfa8b65cd44a1894f25d22394c1d818b2dfa2b324dec94924c251523b4c4fb0ed22ce23cdc16b16611da60b58b310ba228f4a2d87692146062a3b4d45b168a496c51486c70746009c30982eb2f4e1da48518b1a8ed308dc5a2881f037e1e742ec840d0f36600c3b4479ba8b62d144e3894f046e06fc2ec879b158e41640798f9113fd1e6e5a2881f081a05aca2d843d088203c4ba2817f0f3613fc37096670ece16242d4479ba8b6271c4a78237103e06fc2ec840d0eda3e44b3386e114211da64ef89cf09fa03d4370967f138513ee5a098810f6610345a2945b086213ec4df8b7913da175c3b48b5330d606ac56689e70db6090426f982d13623c444a197e70cca199c4a887990f364ab23b4c5d713da1034a2d843d08821b6426c876912a21e643cd89bd149208dc0db8a63129e276c0c58acd01ea285c9c38f912d59276ea2d90a2937b136436c89bf0f66581ca2d97a9129e23944a48977048610c421197e70e0a0f3c332866725591da626c945b1286298cbd49607149113ee27d8b388b1b13d4b6e44fbb1022d140b5945b09f6276c0d5858d0db21b6c5a78ac724b6062c27f838d2b8116360b5858d16611c0e3b5876d2f491636c4084fb13b6163426c879d0bb210345a2945b087a110492d85e5128625443b68ae31ad22cca2c6c1ab081a2d140b5945b169e496c27f876d2cce174452044fb837e1e742ec840d168a05aca2d824109be60b44a184fb0ed6163438144fba8b660b44a185d9168a05ac21e844109f62d846b48ae70eda1c0e4a886d90db650d45a744fba8b660b44a1893909be09042ec87b30b7216dc27d8a0b137a1c0c3b689510db21b6c5a8986b15951c0ea2d982d129225dc4a184df048210c450e89510e0650b43b486890cce1e0495689a31362062c82c4a0ba8b660b44a78943048210f42208a0b143a25443b3858902fe21fc07880f3141d287636c86db141f13fcc3590589417516cc16894304821db44a886db158a062c1c689a293eb1b643708ad493e30e3496849ed887a11043b5876d2d5927ae26f870293a312d44e849d590320f7490c939529cd274621d843d213a14a484a49cdabfa5ea24e3c81f14c513de04584f682d717340b549c1887a11043b5978e93770f9c58049b7a286430417991829363090478248858c2e1814309860d087a11043b5876d142635a450147c1a286430417890368e9709049c84707903260fc96997348bb70fac19f835c8b8b10f4220876b0eda622218fc267274d0b162ed85d916d105ae0b58b38835710f421f89ba831310fc220989082d7283c5a6816b13e206240d5818b1636516c40c82370bd2250c46681d50bae10c42e18b7d137e2b34208831f02b205842e2956f160e0f646459449036e22a464d872b058a2a9c41c83f51082316407889e68b8b0f8c2e28aeb118e191619b83608b8b0f8cb68431fa8b6206411b85e9128a21d44a3886d087a11041398b07063e06b4abb81852d590c7e1f1839330e22baa139c3d926bd06aea2d96cd0732170c5be4189a8b6206411b85e9129e23940c49459163506260dc945b103208dc2f4894510ea106c0c581ab079a0f8c1fa818930860c7a0c4c81928b608dc2f4894512e21e4c3e0869f0372317c05a841b0316252c2eb843b087e171413989cd03125e6c55645c59032516c11b85e9128a25c43c987c10d3e06e462f80b51286233421d843f2a2a0be4a2489d52f362c3a0d5c1ab02b20d9a27fc43d08822b946b48b5089fb10f422089d0867b31644ed42738836062c30b86050c26183456b8ab1082209cc07a80f116b61c1c4f64273a8b608dc2f4894f0bae10f422092871f22061c5368af28357516c40c82370bd2251443a86170c0a184c218860d307258140c58b1b079a0f841ec81ab13822b5c5588b1318b227b456c9757171906aea2d8819046e17a44a3886d03562b8c0c28393035906ae40c81b928b608dc2f4894510ea60e40c5960507c21e4c58d83cd04e60c7c0ed80bb128624e44ca809907b216dc4b88947125e21b4218843d08820da46b49757067a061cb6184fd09fe06ac0888073021a4a1c20887f5136e2b54a169035107a3e3c323868911090cf621889bd160a2dbc56c9058863f516c11b85e9129e175c543841101e24a1c7c88187151d09ce1398c591ede27aa139d45b103217a44a585d7087a110462c89cf08221b6cc424189950e104436d89570ed61db4547416b82d6173c4fa416b82d6173c529416b847a2d3440c945b02d621b44a385e882d72d3421e844102d635a40c485cf28b629140c381af00e216b427b4189887a11046b4823d169a1814013861307320e6c0c58b1b1aa228bc0c489c72a5620b462c8a5107c60fd451b82eb145a1b5415d86a722a506265178fdb28b6009c3098019021606241f183f505d603a42d68fb2831326c440c85d728b610c47b78a510db63c14c1681891286501c51b416b82d60e4c50e8a0a82d708f440c945b0bd2251c4c6816b297a0c7a0b5c23d1032175ca2d8431118605ac139831f030a1db49b496b7262a) (q (ReplayFast.packedGroup 6 0x53a2162c6cb061d0b06155867c84e31354278418b8db6062a109c0bd057640ba102cf2d1e3107ee326813f1ca906ae464888c8317099c193416b881606e4160402b848a4e0a013c0f12812610a010c03714fd00660108019005628f40b58b410d8e009a0b5d45b168a2ce44e3894f11ca00ac0b5843d0882062c55e8a9d0b4a585c6b48b1b13e22b8a0c5d45b168a2ce44e3894f11ca00acb1e988e804f05ac013861309de26fc0c586e90b5e0b9cbd3418b8b4600aa010c5d1005500660b5945b004200642d784f680571e6c5a28271167200ac0c58b4528b6207c5a681ab040a25144b8984115f906ae0c58afd28b62d140158205128a25c440f86170c0a05ac3b287930f7e270ca2d8abd05fa44320c4c4f50ada082c9ce402b82d62cc426b86170c0a05ac3b2818b168a0b142188189067a06ac01584b5042500ae295816b0056006421e817d213906ae5a28b4d102a10f419e86170c0a05ac3b2844124520b1425a8fcf0312135c0c5843f09722bf45968a3d166613343b586d7276506262188b4503121d3c2948535171628944e0945b087a110411e8a570ede251c436892f035a15b41c98a068313185c302816b0eca06240ac84410876386a0c4c43d0c2e18140b58765088206ac9148fcf28b648dc2e484d7087610fc85281fb09621a7c0c441ab8b9210c416286170c0a05ac3b28b450a5606ac26b843b087a10fc25a8fb7213a07ec0fe84b1240e1a7c25b8b8116f2136c26c89e716f6070c3658b1b07ba2a9a25bc4b70b6613d45a6800328b610f42208815308226844cc894b12a21db42e284db09b2486427e8b1b03864d9c6b48aee886310c42e48b4504e2185c302816b0eca10ec220921b087e135c21e920d035713ec27a81ab14522cb20d5c16b165a135c21e843f088206ac45089e309762db227dc4d702d610f421f844116a606ac51488a116f2279c25dc4df206110c630b860502d61d945a2843b088210c4138921a886310ec30b860502d61d94218843f09ae10f4906818b168a084e10984b9887a10fc2208567114213fc5af8a412e862842218c2c509ae185c302816b0eca062c5a2802b003210f421f84410e9e14b458b8eb3170213d45ba88a116be05f44e842c58c2e18140b58765087e0cf48dc41898006135c5a2816b087a10fc22085a91ad222842188815031217145bc84b916ad06265a288150312280c575823d30824e543b74189968a2054001818b0eda0b145088189097312e49cd9840858b1db41624431a8b62e2c5128af7103e08f4add433d968a09c63a78b4c84272ccc27a8afc840b207c2f241df8a321c720c5c20503be2d141388a4d02d6290c109818b004e0e8c30982eb0e9e185c30284fb0eca00ac21d801908820cf48b2915f0a5605f483c433d83be2d141388a4d02d6290c109818b145e1d3c3ca86170c0a13ec3b283a328b600ac21d8019087a110415d8abd02fa16a464d8d69074a0d4c6ef91d8858b0e4c7d0420582d62cc42e4820509762d1413888150f2a1034a2d843d08821d3c59c85d70426062c58d82c50ece1db44f68589157606fc0bf8885047a513c2f483cd12862104078833c858b084c0c585c908620b1456686e10db62d4c5148b7a8863084c58d85d70e9e20543ca840d28b610ec21e843f0882255c4a88955129626642f287bf0f76135c1e683d70d3e1bec4509371096220b406e80e70dd90b161098b1b03161d3c40a879528b610f421f84410dae0b1421888a109aa135c11385e50b1225143fd89710f7e0f349b8443193ea2d6456342c5837e084c58d82470f2a28a416283cd28e10b16416874f102a516cbdd87bf048226844a588d90bca4fb425b952b13bd084e3ca82432e99081625d8b4528b608141098b6d0b8a2de4576858d125a26aa109c271168a12ec102874f0c2e1814309860d08621d34ba48a12840b0b145a28271102a1e54206816b28b61c0c5b28b6316c22b9c3f381bf169e081447189570dc22b240c583d3042512ee5a28271102a1e54206816b28b610f42208d69058a12ec3818b6516c62d840df87e7169e081446a88e312ae1b84564818b07a624f41cb83af14de0ae4a564205929624cc46c85e90bca4fb410284b50add1f9ea2d986b035628a456489e116ce60b436d9388897710f42208d69058a2d1413888150f2a185c302816b09f61d94206843f0e9e1f9c5b685c516f226ac27a88d9245e48a44ab84bb159e2d5c5148b828fcf09c45a2874f087a11046b48369102a1e542188b69037e1d341eb97bb0f7e090c4cc818b119a50dc82c474d82d6516c2d28abc88632d1492d8271168a1d3c0b5945b0b52285cba48abc84e313ec5a64213871a24f20efc4fb169a276c0b581df046e2d920efc9ff03be3d3c4ed816b169e1c0c5a2881504e22b240c5843102d6276c5a2881528b6253c109443187b21f9a138c795081a516c37089571296084e2f48b6483bf27fc4ed870307b22d1440a8795036e10340b5843130d606ac5148ac913c22d9c11980f10db6283c10987f72e2a21f445b88d70e9a077c1399307064e322c04b803902720b1c1388e3493ff276c38183d9168a20543ca81b7081a05ac118984b13fe2b245058b4f141e06ac07889e0941f516c9438b649417177477249ff82d62d14a2d818b073259ac5b249db83aa185c302816b09f61d94015843b0032) (ReplayFast.packedGroup 6 0x5a0c15ec2c504b609640e29353125a095c15e8a9114562aa40db823709ee137488f83a9063a0c6c3768a8b057e26ec54a46ed925a0c6c18e85d708220db4413874c89ef096c12c81c526a624f454a81c504b60d7c376835c857f175c496841104b6095c41394f911c6236c10b84f712a10af6162825b04b207149a9892d05762c2412d8259038a4d4c49682bb146a0af415f8025002e1f9c1ed82ef05ea2be4a8e80e9203d1f9e12c923d04b607149a987e72186126c25686c7094e462c8c38b0d231a1364712474d93fa2a52162c1c5004a005c162884325fe1d340748a2b038a00a412c8017228a40bc0eb90770b9a05f2421c2c504b609640e293530e9a24cc54a474d8e9a0712162c25b04b207149a982c5108624ec57c484385da096c12c81c526a6009400b884301d2278481742c584b20b141ea914490874bfc0e242c59086071416283cf2a3a28e2421c2ed04b207144968025002e03a48118955149627144218a4f13921b1c12c8d0f217927260e282590d8e416a421c6db10464c1c42189ea92ab0f543f3493b85da096c12c81c526a624ce49e91448f8b0aec57d42c584b245120e2c2c5095e276c0e242c5858a1f9c0e242c59692071417682c504b609641ee83e112762c0451c464b8f221e4c3ca968a8b53206cc07945913890f161c5838d143d0eb61d6864b075d071646b81c5078a5eca26ec25b22d10f1612b82ad01be16a21d2c0031f190716162825b04b207141e28a61152a2be426e87c512aa0e9449990b492ab096c12c90bf12670a547d147c584b6095c12c9115074a446a26ed7b3058a298406f8932878b272426e83c5038a0b1430c86070c2a095c3078ab71522255440d911f1eae430c14a841f11c6236c3e2823b13f527261e281c5058a272455b8a911396255440d823f301e3d5c4ef49c9858a5ecc49980e72c6d24ce00f8257002e447c4e890c2878b0714496841104b6095c12c8a8114b229741e2881b09ba272488f8f57228a45a4078823f12660c741d388e311b6085ca03817f06e21d9c1c38a5a93c724148ad495592aa2a524efc8e311b61f16496841104b6095c12c911f228a45a4134831d06360e9c5459407042e13de3b39746878b2a041e98a5c878753c42f541c5838a2a044f18af5125a0b1459482571d2d071612d8259078607144f182c5125a095c1e284f70f8a277c74b8a3893bf24b4162825b04b20f0c0e283c509ee278c3e2826907be2a544ef830d095e0e8c12b82592166446424c91392616228c44584ab1eba44da4efc2c507be2a5412c8f268f8b2b7c1ef8a3089ef29841ef8a26878b0b1449683c509ee09a43e28a58878b096c12c83c3038a0f143c889e309722b7c5458ae9146208d44ef47c584b609641e181c5097229845398a27103608d43e249df9f0e277ca2144f784ae42ac12c9117074613dc89a8497095244cc898930b25e63d724f3c235288513de12b82c5074612e412d8259078a1e441e181c5222e42ac7938a9514b22a945158389046a3e1c27b8fd1007618c4c2c8f3293c7096c12b8259078a0f0c40196c6858b316416249db84b248f2162c2c51387007c12b80171dd926ee12d825707020dfc3fd842d843610b2162c9bb303e276c16289c293b726ec16289db125a09644e48a7904821b6c26f9611206a277e34f80b5062926ee4ed892d0c0e185412c89bb0daa48f452c8ab713962aac40c824109be5144b1d9321145526ee4dd89d914ce01e450649bb9692005c00f808d04b6009412c88d713be26ec0748fd913c20f0c10c947093c328d405e89d29377096c12c89bb002e007c0468afb13bf24b412c83d705763fea325c2c70c95276e5c489db13be2aa416289e093bf096c12c83e107ae277a4f0ca75003e005c04489c39d76270a4efcb091376292a4edc9e9003e095c00b89df13b602247fa49db93d2277c00f801713b602247f549df94ea01e450c49db94ea007c00b89d1852a0a5c0449012858b096416247c3816a1f0a4e6c6690e09271e12d82572472186430386150c1e2daa4e1c2572241270636a924a86df0874a91436d87520db41b79332937f166496a49aba826405426c89dc92ab0f4c548493d927a28ac1e88a90927b0f3c1ed8a3492772a5459483d715f124ce1e9980e925b2b0c464c25704b25bec962801f04ae005c04588c90c0e095c30782ad0cf9235e30c86070c2a183cb9c48c9a2420ac45334885a0820bc486547f7834a54b23f3c2592a191f1612c830f061a1a7c05a92968f871a7cbb247bb84b609641f893528f37100c3a6476f816a5d923a6c2590da60c3a381c38106fe1fec49d46ed8ec24c0443b44dd84b2137230bc817310d12e60e884b88c27096c12c83ef26a5183600c80fd082e065c3bd83830bc65e4405181308c0b1f143f287c28bd30aec36d93b50dfd17161188c8b11aa5c444a581a725a916ce40187fb07c6620c1e345a9802e007c04545a588020d9a0d6c76d030a21b4461898d035a4da43c685a382b22ff22c6c6332b0915be32b82ab267115b62b894aa89ff0f1c1e186992bd113f6ade8125252a018402f929c89f718cc31290d089ef206c977841e89eb193472a44bb846e08d41198bdc8973096c12c87af079512de11a823313ad11060cb877b2d3a536a21fc1a3034e402a21ec825262d10ee470841c8863209c4e6433d860a)))) (q (q (ReplayFast.packedGroup 6 0x1b5446b924b016a4f5c58c440787e6172c1f88407038a0f9c1fd85cb003e005c04586f7125a181c30787c30cfa0f145408a5927ca29723e1c60704ae183c33c82b0880f07141fa86f70c0e009430a8259002e03a44e08a2a87e70fc40e283f307fe28ea1f9c9e907e228ec3d9892d01e2172c36d81c5079a00a400f802504b2005c20383f3303a4f5c34f80b530fd1eee0e2892d07f60f9c58289ca87e327a42e583f10f7608cc49680f10f86045c42b92e9260e24b43e288d68f8700a400f8025002e02f454c47bb838a0fd458c81c50b960f3449680f10db660743e193d68edf06140c388fc87e31dbc1f887bb16910fc6014801f004a005c54c85cb0ede0fc449680f1038a0f3405e93d70c260f8c59443f183aa07141e6892d004a096400b89ef07e20fa407489cb13ae29dca07476f8972172c0e287e507d61dba3f2c92d0b961b6c078931b0fca235a3b7c817038a0f3449689e513961e4c353930513f1172e0e2876f0b9621641f58b0890b3071458783f5038a0fac57c45cb8b961dbc58989b910b228ec12081c5079a24b445889dd017a5154930894911c258eca7c8b2915f21e94b4548b1838a0f344588b2c90b324b40e283cd15522c2452580bd097208cca2a8b7710b206e4a4749b98b961dbc58981c5125a26e45548b09149602f425c83e9046651545bb8b8910b206e4523c875308526e60128b13002e03a42e5876f038a0f3412c8241137228ac51a84b907d2291c52a8a772a7926e612081c5125a26e44ee80bd28aa49844a4963b154a0fe458a4aa5838a12e41f48b7e93bb2a4425c8aa49373071445883e3152122c612081c5079a24b405e93a128a9172e3b781c513d2274c1f181c5079a172a3f2c3eb03891dbe0e283cd0fca1dbc4f488b10b951dbe3f281c507ea2cdc3f282ed16262cf44ee89b90d961dba4dcc24d147226e4a2b8b2893bb1e6c3f2476f925a07141e688270ede5042458c41b14991f960128b13002e03a449687e515fa2c6c4588aa914960aec8ae88a8916324b412688b1057628ac4da9456916324b4a348b1711691f9658981c5079a24b44e289dd13d2272c11b81b7057651a445a88b11296233ca1b87e50bd52bf6589892d15fa2d545548a4b057608cc05e94692846515257ec92d01e20094589801701d207141e68b0d163e28fc58e8a9f104e2bf258fc1c5079a2c7c596d01515292c7e0e283cd125a0aec60f9469017a4ba49e98a38961b071449683f9163629545868ab6963724b412c8a3f04262a7a589c1c507ee2c4a58bc94b2c05172e80a89d687e707141e6892d163a2ca41f9840715f22a5415d94691162172c467950b163d2c4e59b8b19161f07141e69014961b02f4c334b0785622962582d3e513a52c0631a86d48f5f01b4b0e41d183a21ebc1f5971c95fb02f49e74afb81621a6c1734af7820a00b257ac3db20291af61f786bd05ae37c430e49a583724e74b5489a495e736e4268985a8b7306e411b85b895e3137c120939280030004005816895df010c1508bf9170d116eae3845a95db183c303867e924324844b64aeb9f5643e2574c4991d6523f647e8a7a8ce71ce42a5932c8583195c16046718ce617bc3384ae780663d2a32cc6593055006600c8ce695cb00646d240c980320322571c0192dc12b5e00c94a88d7b006435e4ad58032534a567c0192395046e00c811a88eb006423a47a780321e9a3f9c0190fe51c6600c8718839700640e54acd80324db2565c0192909080600c820082db00640b64ac98032507a563c019282d2b1600c96b495870064b534abd8032522255dc01928dd2ac600c969a838300640e04aad80325de2553c0192c292a7600c8c7e9527006493e4a8f80323232543c0191cf929fe00c8cc294f3006462b4a7380324c62537c0192a2d29b600c94148d8300643604a6b80324d3a52fc019249d296e00c92e294af006492e4a538032497a528c01924a100b600c802c8c3b006430e4741a87a181228fc7410b7a147a4a9c95b10ca254a526c1c507ea275a511c3f9156d27ee0e286190806288a30cc6190c0e185430789fa948b24b418c825b04ae183c12c8a44949307141fb83f90c32096c0148607002e1d94b484a4586fe5cbc11088030795290e99587c09483201438f49d1846e274251ec23714d520e62cd8838946f0f7c99f461787ae185a519c6db296928c607e96e4945f00f42234a2d87be3e1a4d1c24313450d3e30c834e92ab14344aa4a2980862a4a513c8272f5128967618f1e943f04147e94a1d8dd23ff21dac151076928663198ed0942f20b495b4a138c4e61ca508c18f1d41283e1f797e0867b029419e4a0b80063c52503c0031ec9280e0018f9a9403000c7e349ff80063d224fac0031e6127c60018fc893db000c7dc49eb80063f0a4efc0031f5d276e0018fc493a32064a4d483984624dfa12ac2551071272601d95609377106c600434f8eea0d3a4aac60b2e4524f61cc969684db09b4945493b8da66042499c2a51a09230611897ae910b0e2c460484384b21d3214dc205214e430414d8fe68fcf0964378c6f121951d36442914c8ddb0fdc54a44f7a16a445414b808d1ff1137607e889e857b40bc177901e838b0af42e881c4878b095c88443a98b3e59f41c981ad128d0c7650083c515e10b16a7c92eb064d0afe57c81b714710af615e81c50da6) (q (ReplayFast.packedGroup 6 0xf16bc48cd6874f16ccba883830ff210b2163c6b70d86187215fc2bf187e167c6ee42bf8b32166c622424daa424caa109ce610b2a31aa0b5c2af0121044e09f852b0a0d02263c18445004b23bc475895b106a1d4200fc3fd125a101415f81c504ae044c00f83f507d62c5457c881b042607141e6825b04ae48e45818a051622061c2cb8079072a508200fc2c702d60ff420282bf0526093400f86070c2a096400b8025016a0bc492586d509d2210c0888406804b02240b5811307fa0714012825704b2005c50283ed01d2407c81582950f81084e74b8ada81130ff42028293003e095c00b8079011105ae089892d080a03c415f824d096607141e6825b04b226d455b8a9113ba0fb41f185d9145612fc54a8a2d0372206c2d4816b016e02ec9bb88e311ba23644b88995273a28dc41f852d0e52450412a8bf482270ff44968405004a096400b8113074e07540748213078a01e430c43c587fa005c149801f04ae02260448a20874f044c1fe892d04ae09641d383c50576445485a829522850f161ff8a2a874f0ff42028113074e24b412c807100f20f1414b937d0c310f1612b8f19214d0e9e1fe8293003e095c00b83a701123fca1d3c3fd0526007c00b840707fa24b4202823f02260a4c0e283cd04b6007c12c8017052a107447180891ff23ffc15d83a70cf9044e1fe892d080a03c415f81c5079a0fd420084bf0872295451c85a911c6217c21d8113016a5d9434f86cb149e1b6cbee8663078910ee03c89f2887310140e283f5080212fc1fe892d01e210ec21c8471016a3f5443c9261022601e4504447188765d9434f81c507ea10e43258405079a1b2c5919397164110ee1fe82930c0e183c21d976516e60f1221dc1b7080a071415f824d079a02d4185843b08e22e3c9408813114910ee05a81b7038a0f3440d88a4880b0afc0e283cd13de101452683eb0802206c2d489d3138a238c46e823510f625c4c36869f14365d92202c2c7057e27bc0e283cd125a009412c801713960aec4e984b907da0f8c4f289c501d2275c3c98a7713cd0b1e1fe8293003e095c12c801709ed0afe3cd82bf07fa0a4c0e2892d003e095c12c80170c261014515847314690afe1fe81c5079a009412b801703aa100c1fc861301d212dc16381b7057e274c54889e10b6e53d48159261052a10ea163c3fd05260714496801f04ae096400b84030c260b1c4e589d308e70aec27b42c78f66071420183f90c2611cc42f802503aa005c07483fd052624b400f825704b203c42db82130b960b1c30c8079080f02247f342c7838a100c3d9840711b64ba449680f104ae19f4190872f058e1b6c9f58aab0d8e44a233ec92d01e2217c208825b04ae09a414b86191516046491c800329ba2a822e5d01f280240aa2dbc92d01e200940ea801701d20ff412b8a9113c253d44d68297205511ce01281d5002e03a41fe81c5079a24b412b88e30b6e03c420394f5017a11cc8158af9052a1072203c1c5079a101c9dc89fa8b6f238c46a81c5079a24b44e589d713a64eeca1b44bf847e08cc51c4473925a0aec0e283cd116a235419287eb286d11c60e283cd28262e2221cc1c507ea100c5944407838a288c54a43ff838a100437681c487fb270c53343f38f220f2a1f8c0bd29e50db64279552858b165cb7842b18482045a126cb2b13b2093426d8b36849b07141e6892d0822172c36d83f10bae208c15883f301e209041fe824d303a4f5ca7c82c511c6236c470885f25d225dc4a09307146600c402c868b05f21884324829f0d62259c4b689691146225c4258853106a3ccc781807f2aa619bc0db836d10d50ff612080f11046175c36d8911121651b445b886112e64c1c1938119022e512c382805900621a2c310829f0d62259c4b688a3112e212c4298f331e0601fcaa981b71f2109362e582b107e60ff41f88241125a1b6c9e384bf07fe101c81a892d0cfa11c4239843701e2093497c8af12c2258244a1803100b6188432389390d624ab44b38797013610e42db467d88e6090407888230db64c1c60f88b525d2252c42f897327be0464a25870500621884767440787e20fcc12085cb104619f449643ff87e6172c15883fd278e0fc4120892d10461b6c20388b512f64c1ca2587050c420ffc33ed47d0bd50ffe795926b2ae50ff60e2892d16ba2c741fe83ff07d22a7c51f8f0115fd101e1208823129617aa1f9c2b1038a27bc1f983f913ad0eb628585828563172c1f881c5079a0ac44d5892d13ae1eec4e2963b129225dc4fc8a4d13950ac61f882410b9624b41f982b10db640d2158c2b10d4e1a7c4969611016a03c457880710db650b43318241104658eca2882572eca2c1a158c6a7125a1b6c41184070cfa4f8449680f10db6090433e88b5064e4c1c35086a50d4e208c2eb82570cc61f1448888610232045c038829f00b20eb415889b28f8b24b407886db0cfa22d419393070d421a9435388230bae4f1c25f843700ba1f141d696108f8b24b43e1c0f115e10eb646a81c5079a24b4208824d00620a7c45395530f2a213c4ab809b075919f6120894b28a5101e0e28a3f163a0fec54f43f38b960fc40e283cd13550fc620383f3125a27a407885cb07e21b6c0e283cd0cfa28e452a981d27ae1a7c35380b52eca28aa33ec1c50802101c1f9892d13d203c42e586f7038a0f34303861504b2) (ReplayFast.packedGroup 6 0xe44c78631133a1ca4445889112a6069c20e8897244e178489d44f589522c0c109947f0c7201242a68a810a8a170c24e855109ea024418b83f507d65e5cbb2831102b2598433a8aa52ca6022c1258563003a01847b481d304592a96111822700be02a49638109159e1872540c54d09520c5c1f5831116060124acf86b326c6193602f808a8a9b1244a3f85450c9a127427ac10b09520bb40028b0304260564a3f85212cc25ca42ae85510b062a941498b0d0a9a2a0488190f509ea43f22a6c03f04ba224c43388530a9a2c52586d061034e2c3258ad22b1e4648b2326c0490c722c0c58884a904260564045801d062e0fac32683632b120d4a589d56506c52c46481806101152c3e33c92010c1e28dcc2b97292ca52c368139063133a417a584c0490a7e16b42c4886f160f5ca40454aff9376335a555ce510716382a52ec3f518b1240e1c286530cf123de81f9041208a410c717903c887310e46c5445fa29246b2002d47f0aa20014149849d2cc254d40308a5d28fe45fc248854508bd19362ae947e88bf2aac8bd445b8b121fec401880910161c744b6443989b6364a002c491000907ee3189640800b2bfc581821328fe1484b3084a90a8a12ac24e855103f600148f190d9209e3b248f34005800a436c89591ed087247aa002c435096a0014344862911ee40848169053049e0174326872908b5001686f91fb23fe44bc31887290ad20174326800508bd23de25a8f3d1212240c44a88f730de577c85441fba25a47a482891e523ea07ec8f8479b81321a24314879a95ff124457f4b0380c60aaca9a4affa8fe2bfc5814b05a7b6460a581c55d093a47da57fc21328fe157425484ab21c2480c82b91ef007e18b417f8f831d8123fe0668a50887315a447f843895fb5ca42c14af9807655442a64ae394a6160a56ec69b1ece2bea2a6c03b1ea1084e10982932cc251fc24e854d0952157c2558491211a419480c8ec9210523fe3188729000923ee1c68c60800b23fc47d8895107600124bfc2ff15211bb617f86ec8ac7022c90080610b05153629090cb22f646a484285590ac615348de91c323761e1c31885690e521d544bf898712362254002c507000a098a56dcadb1ece540256dcf671d39078e34481e2956f31447244aaba2ee45f471791789553146420445b38dc616ca109d53528fe59840308a5d1552157c84085ad2112084c73c85690a8a421a109c213096a12448414a5da8fe18e452e867f0a7e194c2c44aa9893a42142af947e954b5984a9a806114ba127490091bc95032a2c5404a79a142418c882923514f248c2550cbaf09b634d254fcbcf09b637fa54cd7b917b12a565f88e6b09b63a320fdc43503f52a4604c86ec89eb04fc21b8689152238bc882902709ea42ba548c689027e10dc8589029221a13d604c80390e5218a427a41fb8e5218a404c80390d1207ea545d0f921ee43ec85690f30ad204fc394959708712a06837906d20e641c4717906a94f304fc7664485839612140594a77882620b44884a67a24a474486791ab208a46cc3188b91147710d402e8adc839b07340e4802c820b037cb94408d8c72298c0248a3b091213ac26a81050119298e373971294bb615c5114a558b9a51fa527c8350ce115fe2bf9490949b13b44c54a4b893649ba51fc6db2fd9020eb3e92d3010528ee49b9726947334fc5d78d3d126e573a51bc7f31b950e9e19f83e3074d28d616d81cd289a49ea515c63d15c9288e31c867e944301ac033822c82271ca40894a058a6a50c24fdcd9f18ca36e24f9c1e5045919f620c84170cfa001a4f7ce03072631ca4f4c6e709d2227c26896f693cf1d7457149e58cae15bc3878a6f0c3a1dd4408459d8b3a50624c8c59f103e5adc4c894bc93c302b411649dd8f2a0f6462749d986565dda4ebc8090cba137423449d393a6275c0d481a520cd275e7f481a71fc1274ec098ff08e6f1d944e587350e6e1c3438a8810939756243b247af8c5a097a2d4c5a90f5d19662d4865889fb16a427e49c58b52520a4e1c5a9298927062d4970a819316a406449b98b523cd24dac5a91f6126ce2d49876935716a46bc49818b5261324b6c5a93051259e2d4975c928316a4c27493d8b52611248fc5a9248524462d4962c8e7f16a439f48fd8b52546a46cc5a914f1054e2d4815291af16a4a3a48b78b524d72458c5a925391e862d487a0914f16a499b48a58b524902430c5a9251d09b62d4826c90b316a496641458b520512408c5a9102108b62d4822c884308d41e8842126c101f625a805b00fa139242bc5a90f5e11a2421c5a904ae1f1c3e886bb266e18722dbc6230b6e1d523f2c3b3067e57aa3e2cf9d0ec91eee02292748f371ca40fd4797a94e4a422f0c39314f516a62d485e10b5a3daa3abc06305564fca3a8d55f2b1d1bb694d86c98076557a33ece0304d2374a325c5931ba209a4700461983724d5a2e5c035198116de4af89808b671adc38e45a98bc248022cac2ff17a113de2ae94c2885b18ec21644bf806a016414b807e89732e845cf8593174512de0d18edc88e7069c99a44718ad210e4aca953888771484a1844398ad24b02216c6950fba0c1c36a441d80765492203c2fd04be2244447895b12d61d5c2fd891e878b0f146774243848625f2202c59914c50ffe11d88851326061413386632db224f21fec8290d91))) (q (ReplayFast.packedGroup 6 0x341600284b099cf0cac1564cdd8aa60d8a661c77b155933062e185ae9937525494c48598caa615a3f2c415102221643f24c8dadc6267263fc69d0fe5287606c8a1d039131960b9802c970b00b49638173170922f6af088bd2a71317e06e94ff14461b1c4ce87a90795315ebe6815698a30014bcd4c3fa9fa2da4aab80f704591b0603288290d82204260fc80b04525fe47b44c01a73e044a5fec9c30da90eee34c83ba97f303345294bf59562294c1164bf38b9e16ba566c6cd0d762dd20e4c0cd01ba00b420481c91599185630a86070da9066600d81988d83196423587730d812f7694c94aa87770eec1724bd3879610225e7c481113d29063fc8a40974316a423547ab8b5a1eaa5cfc33d07721f625c9d69d164e314a3ecc8a7123d1f3e3e787d8823f049c08f822c9723189c0b24b8f96ea20425c6c26711092e2e2c597749713229c1474ae9858e50741474acd868a0f2a50ec6910fcb1ea430e434f9f821ddc30e414f81f628749b1827d010e02143748293063224b42778fb52df21c6c2048b6915ca0ecc16d8acd029e279c3f2414f8dd213bc38f87f90ff6204c07d8fb508125be41e692650b5e39b45c292c72e52053c05a8ae9069e437488391de970b0d6cb5d434f869e27bc7454b839bf239348fc8c60970348042d68d0a8afb15f41164b7fae1a4f525bec7ad0c392dee2dd94fa8fb31f644084b799282055a5bbc65908d12dd63bc87750c3912e65f984b896e718441a94b6f903a207c7444b6d8a5250ba5b5c6950c391f969ea80fb04f609f418c892d05b61f94528817306c5066601181989627046c5894b67863224b420c82e914a62d9a5b4c3b9015a57225b3c3b904592d963e687d710212d8e2ba881096c34a642d6457f8a325c82036c06d0afd0426054810896bf3d142d64b5d84422ac44dc4b5b88ce59342bb92bf04592d665288a8f01652d5e66e83d51c392d566d9838b18892d4e0e28ab107912d46414896181ba2c72355c6ab12c12d3ebe6913e969b05bc5474b4997a60f5c5f04b45aca2593a5a0c0a301d12cf613380070e7e0dec4e1861c96731dec0cb896714fd2cde0668aac93370a3c5658a57045923b631588ed13352c7659b8b1d19ad2cde1ee83db19dd235e0e280fb15ca1ba49e5949911ae495a458c0a5116252ea4e2c6e92c4e01145668419038a495c4e281c914ae05342b783c70ff21c7a59acceb07b6392a599c06530b6587a1b2c93d0e7e0d92598c04706cd2cb629594309163029445881ed00d62362595c19904592ca631a86950e220aac4f2952905d12c964f4985a96471d741b34b218fa224f2012c7830a5e009490e4b1f8c8e19b2537c1c514dd2c761f08e4e8cdb18943364b038e1253f434a931f015a2c0a58dc24902612c6602c86491d792c5e3848b02962b3dbc33c4b11808a018c1a5d5e9014a18241a582e29497292cc2d4b0f9b7e30f41cc8dd694df29bc1e44b0d94965982584c8a705212c0e0e286750c6a1c3c46b861c86970714016829103920d2c27f4a67814a0b8c0e28045010a2ac427f8345005929560a4802c933b548420447aba402314a03ac1b90f2601d2326c05f2da510767b7951f2ca625e2002c4ab00090d3e1098c8515fd084e3d58e84800b18e410981591606001427a84a914ce295400f834f105a1074535849d0e3910765338005069e084c0ac8b0309ea12a452a96532d5e51fcb30861105ce492c21c841c869f084c0ac8b03000a13d42548a6714aa01241a7864d0d650d3e10981591606001427a899d0952299c52a801f0cea5984a3f863900922b7c24487150e1a594c0458061069e3a7456d924b0c220b8c42c877d2d32576c2a58582869f0184b0d837f069e200c30e869d067e0b8a56fc21302b22c0c00284f50952299c52a9661003e51fc31c80492ca61e6c56d8e9d0b661fec5848b271a15295627795212e5229542f0838494ab51fc74e924b0b9e157452a83672d3e0d8a533c4a909ea0014581821302b251fc31c97710cf2182453384ab15be4ad424e972912063a7492582e5160e15741b34b07882a0fbc1dd882f12212b7e2558ade959f18b417f9545027e410a540d8052381299e31c86790ca6183c27a966128fe0124533932118b213c45f1965301d22a02533c49d2ee22c0c58392b5082618e433c8acf1222109c329860f0c1213d4b30947f009212ac0988b09151e5bdc5878137092215745334b07882618e433c8acf1222109c27a804915be59e445b808a95bf2f8c27886390cf2194c307947f2cc22a02057c0af04592b3e31c86790ca6183c27a966128fe01243fc952b085e13c45f19653164e25e458491bc954b1f344884a8ba196410417d918c95030124b298b09164e46f210fc21f045604c253cc31d164a28241c98ade944719d4163499d800a02444a98b030092288c32992172655254ea908680883b12ac248841c91ef492c21cc4391779218e0308105011513d627a84d72cc251fc0248545095615444318583032a2c1a431d47f095213d42a284ab0aa21244b30920109ae23dc8d990cf1d92473a27ac4ab09e91e6e00f8a57070a2c442f0c7fb10121c722b4c30506cd158e00e8bcc8a9b04fc79185692bf2218a20ec5210aba151424e8551161a00e42a6841d1516440c85790f521fa10dc3cd441d883a46ea2a6c1592466069c53c441d827e) (q (ReplayFast.packedGroup 6 0xd418e810b0dee1254937918b30b601f48c448fba39e0bf486742f5adce084e10984ef05ea1c6c2568a41023a048c0438085023e070c0e282ed055e099c003899d16a623ec064849b24de616cbb0918d2186461c8a2918b2fee462247dd3cb04ce001c52081c311f62d44584499d938a2c4247dd1730f4331c463b88fb18950d96861831da20e461a17ac2f504260aac9b194ff09de047c149831d06ca1d0e7a082ef1e3d0d96384870f024607140668a231b660d92360d0c105de450a18ec4ad231a430c88f9187170e222c419831d2cc2126c8c495df23150c7658692fc85eb0aac9b18213023e0bb4533923c8427047c27782ed02da0af417a82130d2a5ca40e287e5055e09e41409447069a0b1a17ac2ab26c62c0a15ed50d057a0bec17a90b4842713bc10f811f02da071410987f9100a1a4452092590cea187449e874306bd084e08f81df09de58e40b681c505da084c07d93cb26c61ba413e93031f3e1c7c12287fb063a49bca668db1078e1a761a28a50863b070cb949639038a0bb4b2682c71e9a4c945ae969d1376161c1ed92012321084e08f81c309de1a74a86831d0d82084c2e78b1c863b13bc08f9729043e05b40e181c50cee0aac430831d25fa49bc26386930fe51a7608f81c309de5ca4b1c816d010a0bb434a8afb288e49bc58b8adf055d120e1769557141107060948125038a0704a9841dfa2e640dc17d90c082db269c861903905fe465208fc9c7056e271c0b6811f27960bb4b9b82ad04ce001c277949903be1c3c3848c5f0e7e288a0efc16d01ba271c2779499055a5cdca9086750cee02d408f82ed27b226dc3d0827f03be26741e5834714d6187434e848318e20ee23d0c9c7055a19d408f93cb052213bcb958267000e5cdc0b682ed27b21eac33a86770ef64a643d08a1d067e267250ec24501aa2ce23d0c8290f4229345bb973a938f05b408f82ed138e0494520871b010e02147d395210d8e07224e3cb8502da12b4a90811f27961d5c33a8677010a0a4c17680dd0d8e267450e8c5114f23d144e385ad191b433c88391a098a343045fad10722e92e1608f93cb0eae05b40928087010a26dc9ec952105da1eac7a28a790392077e41481de82db05b4b7346c19052146438f42139cda16bc78b416d82da0abc176811f27962e1450484ef14823e9c360985b0f825484b9480850d3e0f343638bf50b5a16bc2e78cc1133a5b8c1098c5118e3574c1c583991c0d31466048c611fa231e25facf1724022e2c5cfd85705211b06043808525fa1b9c07e94ab2b161b040648c8c94133d04a878ede82db2e1408f93cb05da19d476a8757043e5ca4a9087c1063a548433a8ed52e52087c384870f0cee4bf49379559098e5834349824514f205b430e431d8f821c2438786772cc22e7c35b831d0b5a260453c8a22863b3c5c90085870fe62d0c18e979314112e7e7a28b8b0b5a3c5a5c2c11f2495053e8a1918305f240da08fc14f095e047a45ec04120c90df629085af26c90cf62b391a1234e45ac2b888bd233d053eb73833d2a420bb41be84ef26e6053a1bec085067a047c1be82ae96db319cbf28e5896bb5a742c39201235646ccba591bc86fb1a541768afb24de5ba4a90825906fa5ca43f28adf8e260a423f2c3831d521fec40492588e27616c32f969d0b0e48048d591b3237a45fc25a974b0e174fc4635437d8776555c389870b02522c24408837d187d0cf6a90811f0d2a0bb4aab8259052619dc33a8ed50e1e1c2430e812f127a250415592b507762bec7e0926f240216b456f90cf23a247148f08b6d2341047eb7a811f26c60bb433b87e516ba0cf4052827b04fa096427792b729325954b9587fb1052267416e83b30c3a03645c24b5d855649323f2d6e7023e4d8c15596f4823f548408f47c58c5a57c2236d0bf219a22f486a43b998f231846038a2d18e1047eb7a811f07720bb457d926f18a2047cb7383b985da2bec12c955b014a57a402584ef0b665f5c1dc843b824636ca1dcd26f052611b4766411f823e0ee41768afb24de0014bcd808704b2556c052954d024604745fa85ac87730bb457d926f023e001433b979b010e0bb412c82932ab60294af4954d024604745ae861107662fd41b192010f8a433c21d91a0823f19d433b82ed05260ab41dc96e7055a19d433b97192a9a047c1f6871519ba16ba1dcc2ed15f649bcc2d8ecd2dce047eac382592e3255341dc871d0fca049c08f837d173d3b3608586f70ff61c54b958587240246cc8de900b2356433c01a807c9d870fbcae44ebd92ce57ba75dc693113d3aceb828227113d3aa65ba83829d431cfc49e83629d2f24449ad416d82da3f025bcc73f16f139f634887b09cab02b4b384e51ad66162271ac5351db9337638e882908120ecc66e4e2f8d3a18720b6c6770cea200c0b687e5081138966bc82ac9c3b09142044e0b815a0ba2700c5c9113537fe2878582954b2a9479d4df98c6a2ff2552caa52679310662096f31bc937c607d86352e7e4d4419a4ddfa6c6195c9e580a501b213bc93a92b72e561fec4149351081218dc1d9836307060934147885d003a2c9c0be96b122fd1e3e40e878e9bbb207c40a8ea89b6704740a28a5096fb18bc319962322251ea61e587a916f9369631b83629af3195c48f4d0f8c6a1b3cbb487d70f9a25b2236c2ad00de11b4ac58c9b0059) (ReplayFast.packedGroup 6 0x1f437b810b2796609414f831d89de19b44b0812d0386071452094992e560c7214fd0c32006047c31380351b720a7c88f49618cda04b40e189610cda04cc48a84ad025a011403e86f7230e49d48618b81304924563368125024604b409982ed29fe26749b142778936462413b918a8cdb5b9c5a884ef0cda04b40e197292c722dda336c133025a0af424181c500fa0bb4277866d0e122ca4581466d825a04cc37b9193122a462450b8647218640e401d866d0546077a48ac12d026613bc37b810b232646348618915142f12a48c349159e86285c475911f122a3dd4c2d4b81942e447a5bbc1c5163a084c122964f11fa2d360ba8b4c965734c4bc04ac3844202cc52b4a45807a3b9c51747658a364e8a389c19904591a3607a9284876f20649cc424d828a05f20e4c8b7165504b6389824d02661b0c35b86c709de105c03e82ed2a4204b45ba876515863aa41c28285050e1a341db812f01b207221dbc3b711361724204412d84ae096c522837f081203740964ac38c3a50743b2cac302590ef649e8764849b01f41268713077a398c6f78c5096bb010480b4ae980925fa2521c1911bfd1c4e38984af0265279682590d505e24552389c4ef2e520ef4991807d13ca1c4c3748ef48e27279403e93bd09de5ca41de9323070a1c4c97e866114851c4e4f283bd00fa13bcb94932328820e149de81330e26290e031813300fa2ba24f2c07d2a520bb412689e50dd25d643e049e580fa54a4277972902660ef4176944114862794a7e93630cc24bf4389c4970e252796099807d05da290c99c936329f910568659123052a45ea1dec13316ba279406e8b5113ca04cc1768409077a126c20a81330e225cac384870f0c6a01f49ad93512ce6194cb2c8b76882b04cc4f2807d1be253fa1dec2ed081204cc387807d008a048c20a808f26b622dc1de891096ef04cc388807d049a450c8bd911d22f2027c8bb49e5826627945aec70f2a5527965a881330e225ca4097807d13ca4f2c3ab8b5d10060e145214b5d82661c4403e870f043e3a5a5a9d03b218a0bc48a349e582661c44b9489e502660bb41228fbb187d279609986350d2a096403e8711025e087c38482ed08122794581d36316052d46363813389de04cc38d407b806a01ea593cca119260e3464b47bb83f21eea1e5c35507951c5e3fd8716963305140a985649623102419f83ca95db4fdc85344e789ce55e250bc0430c920a6433648ed888216b214fc29f16311eee1aa8bd28d1b0ecc70e89b889cb073420443658bfe182c3b242efa2c60bbc9044277896a139413b915a869742e417b90e285e7167cabe4133962212ac4768132852f0e6c1ca8e4c82670a5c09990d2813f1a3404f413396220a5c78f87bb069613bc9ec90b5214e1a2c1798997049229dc37384992192027c22f96610265027e04f84b51d6a577a179c07d069613bc2f082f32e560e141b24297852e23b61a593cb00fa4fcc035801b002236e457684ef0bc22e4a14bc8ed052e0d2c08589bb0b1a44a2476c34b279623b43ab8fee91db0d2c7f784ef05e6265c9658b1109de17841a5807d008a2bb4a9496ff00c22e4a179cb11008a0d2c03e84ef136e2d44995871d1012485a14bc7bb06964f2c03e98550dee0bcc50b8b27052e22bc6dc93f325fa006c6dc810b1376117c47687ab096a536c8a58cc1090d0a5e37b834b27961eec50b8b2702160bcc88a89bb00b20a5cb2f4b2786963fba50bc2f302161d5c88a89bb00864bd447488eb1066245427284b32cc2117c96085670f551eee1a584ef0de10d2e03e8aed30aa0bb458895e9069613bc95b8829142e01f458893630f76595458e82ed1bbe46521a5c07d15da2c44c2a82ed2bd24d8c9a8863916a613bc95b8829142e1eecb2a8b1d0dee042c1a58b27309212cc4768ddf230d2c9e03e8aed1622615417695e926c613bc05287bb256e5cac3fd80d9164e5a7403e8aed1622615417695e926c613bc95b8829142e1eecb2a8b1d1bbe46421a5c07d15da2c44c2a82ed2bd24d8c27787bb2caa285c6ef834a96a713bc95b8829142e01f458893630f76595458e82ed1bbe463259ccb3900092d46588807d27961d5c02287fb242e0d921a5cfe7201e0bf480142f585ea0d2c66483d719c12ce69d2808c962f32246334b1196220bb4277812f249601f4c2a8b812a525b8c1744b1185da13bc097924b0ade4d8c57d926f1a092c0e097985515bf54a41734a799a5610c469e4a6fa2e6430417e918294cf3534bf18d32949b3b7c7b882ff1e3d28769008b8b30b648e2504d19320060a7c88f49c7a06e460c1809172938b439c82d49bbafd6469208fd0c32326400c152811e934f16b48c847e59e823dc41798f1e8a3f147c2b2477d8ca61df21b2d32b136d0d2e1e783dd19a90c7610980d5078d0bd61ed83e107aa3882109c2131c9e0f5c70a421387ba0f3c716411fa186464c80191890c4e00d499440d5963a0d1412280d5151e23f203ec2f50426047c0e181c505260adc15686770cea01f4388870f0e12235ca4c972b29fe29bc1a5831d167a1adc3f2431d85da0c74bb0434b895a0d9203ec213056e0ab417a811f03860a4c176923d014a605c277871d105201f44d3827f04f20d2c06a8b1c934f01f4176923d014a605c38e882903862c7418ed49904ce001c12296551af101f68c690c32006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49dc1b3882f0b5a16bc4f38db91429367e8619583230d351e81d907f218a00e43a842c590420b12698cb4d0d0212a40488d31265645fc6a38d83a21252726bed1072181351e42e93390cbe358c25197289a67441c8674d319a6234cc8bf4285850a1872699d1a1239a579c8674d319a6244247a28d389a6302445c5985b1b3e28c2697c4eb09b934b624991789a532dd427a4ce1a2ea3286ac190c093cf18ec0e284172cae279c1de4c97a2c227248304c95a19e411417d919098cf14645b24b4d803202423b2c5210ec922c6ac388b09457232451548438d9a210a162c39905892b964648ae48fff08ec3ff4ad58ff62d322bfc0190afd288e6338a2286630cc456a4abb8ef62aea543c8c9150d297e4648a5e991334a47a94c83903a377263fc23725a902360468004946b03fc51a418f831e4ffa202c81f08090b1e63382c696d30c1c5b44c679912007a0e1c2670385009e1198026936714b47d2486b881e21aa129c01b1365026e129809a8fff163c3ff4c5f87b640ca628c2ff1d3d30562cb983698230f64a724a7fae3629fa5efd06520ee0bc480c49e786ce0ca414289e6962f0d0c1ae4ac987362f7a489d299050a532247dc8fb23211d5e4ce8d8686a30d441e345c5a18a469417f903a89df419484682ff203113b6867958323410c7618e8c1087fb006400f8ca0876b4d9458143878962170c243437da862484a096c363076a0d9a03ecb171591006609680df09de31fcb94807d003217841c142978622306c175407d98fe0e1c00c812d0eae13b497e96130bc231446dc93ad025a037c2e2812d0eae0e1c97e80190dce31fcb0984ed0bc2265c6288db927520b44037891307fa4e9432a80fd04b601f40978a7f0cfe52ac18b80470c6e0f341be8c5f162e495414b858b251213ccb5c8397072a53e46488c831c66303447181b928750a5e9a3829718c1171609680df025a1d5c2768913070e31fc373899707fa325497e80192c2617846288db927520b4403793a50caa0cdc12d807d025e29fc33f949d008e18dc1be8c5f15924d1c60a8d1f192e17146994c5fa2ea3be48604c518caa0e147a2819308d51d5e09680df09de1d5a60dc31107660c5a3abcc7f04b60e1c00c812d00fa5ca409785e10e360e1459c96610eae018c32b93cb1a620b441a18a7f0c3a011c31b8b8b2f9e121cb7585bb27462c0a60ccd471a5a0e6460c4b17962e0e541cd8e58959334bc6a58399183525562d685af09fe285432047478b5a25542d74387825a1b2c1c3451586fe0e1412d8b7489eb5c6c5644387825a037c00c96f518a20e1a22dce9318f20e647274019825a037c6338ce118be19dc33a812d18fe5d9418880190b5a13d4b26851509de5ca422d45158b5a16bcbe6850d14a20b6430e44f58b5a16bc0968311062e5d9415593630cee19d493792fd09da4d14acf80b10aee15d42b893d92c720ecc52887470ab6315a00cc12d19c20c44bb282ab26c6021c042851509ea13bc09683112eca4f64b1c80188a2b021c04286770cea49bc97e84ed268a02c423585e114a2145466e4d79928216126b1c58b2ff135360a8822c99c3338406f812c99c333846334d31825a0b4c9e54ce1825a338463f831680330064bcd4d29800e0a5478f4ce198be2ce40968c7f0622317c2b7936319c1349e0e28a8e997b32646a183df1a55328e66f839119790806200820096e354a45b8808f0b5a22dc43796b303a50806100976e992b328c64a4d159a3e34541c68d2699475a341ef83d11a5132566518c95192d34165588c9299c30facacf979a99bb294c2c24cc987a238b2650ca6b1c5d192e0438a5114a6054c2c442698c96375c1348e06992702b41754c89825a037cbda4c6789de319a63fc6cb0259317e2778c5e8bd72064b2e85ea98cf5d8c0964c5fa54204b2628c27926c51b0661486c11b2504b6a90807d2cea04b21c3c4ef025e5ca43ab838506fe1fec40486530bc2096c92c8386987f477c5e890dc97a730bc6d383991b051b066cb80c71ac904b6360952102592e4e094812104590d3e1a7881093a30f644e84b8598523594b648d92870f105c38786b7058e2dd439f8386922b24546c14b819b2610c46bf4b778dd24ec25a8d5cb1fcd2d3612b880316ea2292096c07d02592ca62908b02961b430c77c91869607468477c90ce959707145a6836694970f646b84a17867e36aa4ceccaf07be36b24b0c3d11af91676118859c922b5bb46d448d782de05d401648a79b320f7c65346c180fa09da20fc821083d19b64018c7e8b1b358c6c383891ad913fe2d6877b2ddd139601d8750863b0c746c3839518650c761cb839b184d0a7e56584e484ef5f4c6cb41c3800e229a099cd7f28ce364a096cd7f023f57046c940d5852e31841cb8c7680fb04cc363866d025a070c0e2813305da047c388829f29325cac13b94ff00fa084c06a84fe84ef1c3c31a871126c6195c46b407d825a0a7c3368133095a461c08f8711231a430c03e86f702164f2c8a282772006042c6dc858d223d0a7e099811f0cda04b40e1807d122a4f2c3ab829f01ba0bd49ad86532dfe0184b2c932b0d810a7e48a93cb0eae19b40998711025a0c7424d829e863b04cc586866c853f45148c6911f2312027c8c5411f8cda04cc4b0829f29fe0c749b1866d025a04cc37b810b1496047a14fc961025a) (ReplayFast.packedGroup 6 0x19c460b8a71087e0d6c8444ed58e3612846854b9583be34cc867917f1cb2402c00c93a52356016c76a8711237a12b464a953f172a4aec21f863121120d6c8e84ed580b6433c47d940b239e342c052862d2bde56bc8444d3383be46848bf8e591a6501b61c0806d06fd2ece76a8c16871f0e3c1cd8e06975b2e545d9839917593b5668c83931a81077e0ef8e329d9f50c47f348af87c63dba0efc8af03be18dc9a84b258cae43a2457c29b29390816696917483bf480476a81df1d9e5274c2a82050cae22bc9ad816d24963b7cb718b8b264a2c9276fd32b30a24c7276ac1df1d9e3b549004edd8aca170c9394ed580325274c2a8a25040a195c45786e914ea532c19488b12d3129d693d93a9044e019cbad8a7483bf3b3c00c90c1230a18c40ef949d30aa2b8476a863526a13b565378ed5136d077e86090011ea63b3c00c801f03be2c143e087110e121c3c31a869522f64c4c25c9585069e44741dd94e90cae197c48998509dab532c05295ef2d31312e625839118ed3b4600d81d314413b3e3408e329807300c9f28bfe9d9b2dd41c04eb587c61bf4aa64b518352069c7f14205840a2d42754d00f1fce0bfc7ee4ea5829a0d4a583c3e3160d3a7eb4985869cc70514b834759ad32532a3a9c7590be61d4a632c17b18c922be75288ae876f1a9c11e881f11820f84b6f83b712921e143f5972c9cb3402c15090ce9c67327ca4e465fa51221742c085830cbe5a4a710c4eb126d0a2e75282891b720a2c0ca98569bff1b6cbf34db381f65bda5b6d6b916d9360e55384cc9a97352c26f8bb2996b5ff4212947b1d4d229e30888a696e339343348e4a934b33a474089a51d192bb61eb83b6915b41d44564aa58532097a242c4850ba528e626c987a90931b6c36c8cb483ef270413241eb83ee07ac116408d811a105c2098848853b360c8c0408d954a024400c8681011a048cb7f806100ca0474092810b008a49d4a948c59085e07a43fd87fd30360a741f18b70853b45fc8de9125239a0a7451c4aa5811a12ac0488019011a1a04452804524ea42da0e5c1cb0b8119ee576912883e719ec31a8aa50fae1b520f4c1f303d208b26cec15315c535b620b814d29c135369c690c0995b59bc1c78d6c829b05346a64b57995a2d5c8724d838df6460a696d431218130766838d970cd23652600cb7b06212e3e298907a971303f458d4b4d85da34b21b7c4cf06de1332574d26d2aea1bbc26e4add82925f2a53acd6317161fec4018b8893931bec86949c1808636ca3cbc7eb28851d3660090cc8dcb105c5c745918b223be2273d5032b3d023e28c89c0811b023427386e515d20124047809100c254ac3fd96ee8dcb139c048952b0ff6104c124808d1aa231641f18b710dca1bf41fa952905c6492c02385af0a42254c08596630f2d0efe1df959906a50a16169828489ff010c3a644e7811a1b945a680912a52042c2738c1d15d20124a9a927500a601844e484ff265527263409183206e46048bb911d0c42191c8608b0514ea442401d8d9d13920c6456e4c1d812250a499584eb0b5a3d140cb877b30b65a72273c08d09ce2a462a885ae89cf02440858b4d0d0202342c586e5114a460c81b917522f6460431586fb1c96570427346edab363072046c6ed15d2023437280910216360c8bf91cd208a473c68591ab219e00ec54882a31ef246cc24491bc9b071bb40248ae9011a49d46c146ed9bfe1b9404895290216316437e83f507c60b8c7109045239e453c04b86ed219d388692582769c3b350c6908d3d13ba32626ffc6e5114a50a26f8d32b22fd37be1fa83169bbf2d343404ddd90224ad4aaa4b5d807a2d726d9c03b007e406a6d5c0652c91351e1f6824a9a632a3c58d4d2d95f6492a5bdcb7b0961331e111927a982b1f3c4174797b0461e5c81d9147012e351a5e1ccc719d12b7ea5b87550e5245ba3cbcef9203e435485a9065007a1e5cad34ad587be385253ed17520f614ac8be4a75a06e4604860917901321392453c6030da91d464538d7e8dcb128c5a687510122547462c83f51e761bf4bb493f922120f8ca23952b0ffa1fec124810b082601c4b1c97290bc60e14372964d147129c68ea97f123021e0c8c24a61a426560c87f49fb954e134a4f3ca7306691d3601e901e8dcb1d343729708914b0354be147519a62024408588a505da279c9958b4d206e430401d86810b5e460429087511df202646969174939340dc86091430d0244244e449e7914a1b4c69888a513f6279a50ad4ef1525279e1868b4d13ce2d7a4fdc8a51a622d7c20183eb060e2d344fd8a1493ef1a043349180914b02440858d31169a229499589f70d76146408590372182298495a868115be44245384a619ea61aec366851915aa27024fbd32b169a298481b48a59a6229d45af88a52f32105c031884313ed29d66988b5f169a5da4452809100c64fe45e186d50c7627de93b8366914b02440858d31169a27dc9958f53206e4304530851907de1f343eb8aa5114a442498f8a719392450a530d0c100763cecbb491812672189c88489c91306450c44995a511e218f48ba82cb089527de0488b4d082e36ac3eb86cd0d76319c5528ad516ea1dec88489f714c229d453e8c1514e136ae6988dab081236c6b7185ac9b572fcc6984a158d7e095c41785ad0b5e5bac6b4850d0f62070c56b49e780c6)) (q (ReplayFast.packedGroup 6 0x3de6a1892049eeb119cac54a5fa0ca3be483f4467a752297a081d76d0206041c2334a5f94be616c2ff96a29ee3151cab44de190b21b3a6e8d15b1ff131066208de11ba231127b5cbd11fcd378662096f31bc13d963e387d112d93d5e3f590349e9f0cac5494f4b84f600b2423c111108d3d2601b80411fc134ce6998e4e9e7707c41544f35a3424e348674f33a9564a24ac54d339c9234cc66b4f318ae2146a796cbd123313c9e86a8bd1234d297e9d4985b14be5e341974f19a03e4e3481d4cad84ce001a56ad0cb237e0a9480443c5878a32b456a83a307b20f1278ace4b1d220f7c6754ee59d223a3426c8e6a9cb736e414493b100ce1352729cbaf1a7e137c69e4e518db6255a641cc831032208c7564af782022bda6f6d4df0ea507c60f881e7045934ce4e88e1499f302cc5294cc9943218c43139222998b25049984cad9992393a651cc6d1a6e01e45f24a758ff629d25f0d2892ecd1c063348700977f19a496c4271891a09c2154c011055129d64018809069d145e28b973314e92eb693c8a7a96c7200c404880b069d2c9e9e693a68d5b2f843564b1d87aa0f8471647a78f4e17021c4c389164d2b8667484db19c50e2665183970712331248ac91515c2396c1f08cda95c30f741ed8cf887e309041f84ab99a56350c69e8baf1a0e1c1c69a4595a30645d48608595206d29deaf4923c8b5316a41168857020200b24f0c0a913c128967ac91071e3d271e2f892b30f5d26f61c98dec8ea32c743a84993944a2eb2426c23f13251b067278c79071638221e0c3c11dc9111e61797e3184d05ee65383d91ae504ce099817b055a22921c8c0e514fd05eebab817a83bf0e44683417b826605ec15a81df0b5a3d148908bb282f70ab40bd870f0e121c4409981df114a4d6cb3985ad1ede10bc4fe83e30ca629dc44d821b1ca10ea6883901e82f70ab4099817b0b5a3d1414d8bb285e708f41d4413382665f2415a80190dee45d4800911d23022ebc60b8077275d04ce099871105e62e543878709195a45fc8ba9001223a40dc2d785ad006e01642908567088e23a44798833109a4b04c309177052659ca179c4af026704cc15a871b2f9232b44de84d714f104ce09982ed19c104ce4de8cad05e6135c36083cd02661b04179870d0e2a2b84656917f22ea3d4c88e9183206e16bc2d68ab90a42159ca689849261a44f48bb46c195c2271c5b182f309ae32b48bf85ad1e8a1b025b1c0191a650bce570866300322e545828bc5172e2f04179876b0eda2efc7a28bb695c30ab44de8cad003261545708d07136e57a4a688aa114f126f65b197c9056a20b4217821d0d6632b437b89bd22ea44749e09180937b1c6c26b801913792d8ebab8cad1e2a45fc2d68f450e1a135c416842f043a1acc7b784131e322ae4360801915c2394a55cc567029e0eec5b18ab89e3320b49408cad22fe16b42b3842f048e0064a509211157345d4800911d230645dc89e8ab89e2b20b42178247195a006438e898b22fe1b8c2d785ad0ace5d5c8ba9001223a460c01b92f511d220cc96091772422006ca5083869e0b5dac7244f0197de0e645ce4ef5817a2bfa776c3870a7a1422768ca991c910e461498390937b305c69e8baf1a82344c5d889bd1219394e929970897c34a7c2244ac3844e2b0a5ebcbbb178a0e645cb4b4996920f745f083cf17ad38ce2aa855306cd32b61568e330b161b2c6564e338b160ab40bd4d4d817a2e720bdc17b1a9935e6452917e9a9b353c8bf8c7daeae22920bdc17b1c65306607080cf09e92e8e6a691749737216430e87f31af1190e316864304c92b2660c8c7d18da0e6c7294a759282145a512ca25072a2b22512cb9b072e2e8a3d8c63926a115f616b97aa8a170d7cadf836682f7353cbab88a522fe527451292011cda353cbab8fbf30aa006414d93510cae0a2c32f86370c721ba4be2850b0a1e29d419482d11dda1c540bd840308021ec412581d30afa20420bdc36706be05ec1a9877b1da13bb66a785e11d3e3bd442e817b1dda014277ac28b1d3e2174768c6e929de3b42776c0e501a629fc03784f49dcf03940284e9fa9b63a7a768ca7f1cbf008c5494d0197ca39c426d8e5e839f18e4a6b406980d2073a5a8c01d1da1163664f8d068743163468041ab874206ac131443fa6222d4421f4ee58d321ec276fcd3f0d4e350a76ac0190d011196c2d846495432a8469e4ec58dce0064a5d84e91231396632a84d483bf32b40ef47718ee231fa0efc1df0032494c8054d4f995a077c6a58d06887f45fc21f90889a9739648bf4d33a4a64002656c1df04ed308e8659009054245ea5cad31322f51bb62a38366872332b46198391184507ce488861c83bf2e540ef917f201634cc72c81f31d8a1bb42568c951e2e10b424f97f1237a04bc6a58d4e8ddb077c6998d0b094234cc0ef8d0b009a314c05288fb239e2e54805917f1cb207cc76291cd237a1bec3768d511daa03a2762c639269507ce867917f224a3b1431e81f3239a1924ace888b112e53ac1b4932b13fa56942568f1683e73da40f984ad19293b1689290cf006a473c685980d0d0222348e688350c923b1425091bc870b2dd41c244659e8a1194b12865d07093b56a8e83f71a7e305c69e8d411a860edc64c4b9583be34cc5ca90cf22fe396480586f7239a567444688351daa12b464a91cd22fe) (q (ReplayFast.packedGroup 6 0x5f5c60f45e5811a0aac7a284eb094604941dd83112f7e5984043801900460b44baf85e52b8616bc60f801922223b6c75786bd0f9e272cb6a46bd96c618dcb6a45e5811a0aac7a28125077613ac2518005052614841768def0f422e8a1ddc4a309d65984002812500323b6c757808d05560a4c33183bb0b5e16b429085670bca492c34b816d0b8a395427f8b930aaa15ccb3184ef16fa4924a18874d089517962d68f450b5e14842c584eb0252049426b808d010e01c42428c592a3a10bc40987fb0ffa4ad42e1969d170a0f8c1fb82e519f211bc30c85e51286242c49c86bd0e0626446108e0d18551c0e6b38e0d1aa51af66d18dad132a32ba30cd6db185d12161498e9d17450eee25184eb2cc2001409081250032444404682ab07764ad43fe952b090a09dc44c4485960a342c5c587a08777279c1e684eb2cc2128c09284d700323abc1dd924b160a342c1728b8b07c63f0c5b643bb93ce13acb30800500323b6c8888eaf011a0aac13b83bb0c6e45fc24282e507c659d2242c277079a04a4b3a951d085e1fe458183e307ee12147a2870306aa3e121ddc01909d65d7c4f39661183e19e432987cf13ce006433c8eaf07762c1c17243bb8252023404382ab024a13ac00284a32cc2307c4f383bb085e1fe400c8277079a3b6c888896d07c60fdc2428b290d79121660f81290242049426b808d010a021c00c848b090a2c642e18b3d025a056430c44858ba6121458981ca92db006476d8eaf09162b0a1ddc27700323b6c7578293021620bc4b683bb203a3a742458abca03b47fc86e91df20aa455c315932e93cf0494251816d04ee3164b3a917e91330a4c18c89e70c3e468489290cf235613fc44c501b94ba20ba80bc2932b01272e31b89caa02702446a74fff8076491a458c32911613ff601a95909ff736545de84df1b253fd65dd8bb7178a0ffc5cb4ff39a7a305c6a08d1905e7207c1794fcfa03e3f7415290469cbb59b409580fb1371385e73280f51ba5366ebea8cec999f15dc2d64b57a6865c04a3443cf9cca51a46e941f18ff6366a0bacb57199e28e41e7416f82de05d40f84d899c920f6c6744cdf8aa212c24cec99d1cba0f8466f4cf78fae1f347e74cd9803233dc2cf973c934b167c4d24ccd99da39347428a2d1d2532a67258ceb1d0628b47484933a37e432c80489332351159624e8564879f32a46c48ccd079e33626c4c3d507b6385a1e0c73f07822042525ca4b1b11349e345981483e307f469381f09f0b1d941b14f25963603dca5c46598cb211aa3c7d34d0f1d3c267848f252d4a3e127f8cc9919da19a46754fef8d1650925b7c29f16dd3bee0a683629c4b3bec94c46ab9c4a0ada310c6210df61aac7634f799ef2438a79cd6d706cd2df65be92f09daf099c003825718ce1aec3668a749b23095c037802c9b03003c48484789aeb392cbf18e889953360465483d11ae9332e5b1858896df05341ae4ae99dae2ba4911862924412ba631086232449183e801911f00b2461c8018f39232511d6092957515d2183c23a4b1d806e57420bdc17b163a33bc1eb8cca82f705ec6cc461b8c3634f230ccca71b2e364c6c88b6f0c313fa67f48a78933b26741ee83db19fd2dce1d98b732dd13e066748e891d023924713879d1f013fae3e290d30c4243427f4c61b08622dc230dc61b1d111ed637c87b49fc350c48694fdf844e055c57b4d7785ae0c3a655c8190bd90c4e6558da907b235da16cc2d90625318e8ce8c63237913ee27d90c50c4e468a7edd64b21a13f66011850f19b93f4e13c94d09f9f1aec1a743a9875240ea7e4d1a12862433a767cecf20093f1e8c78529232d3f16802811120752bb63ca8aec877b18ec1de4c638a624212626cc4d18c53f0e80a8ab69e0f46fc86582a322f53afe0e1829088e3447c23891888f4f0d94ab487a699273afc285471385d6324c054871282130ca40844eb5834a12fa6fdd3fd06cd2596425800b00fd19be31389650cdd2aae6fd8aaa880f1ee42034aa58c4e2a925c1c3051d690efe05683be93cf23244f347ff87321ffa2bec7ad0af9293640d983c87d30fa4783469789062932196c6970659295612d8a5496d709645b54b5b80ca2d6a56cc82315b1266e12b899a835b0e4c0d64b678f422e0a5accb6705cd2cf60438b58804f104401340c9882e0322336c8090cd91536293854c883b006420e473784b62cf235ec6370e6d11ce2988472880f18a420346138c261af2489c9131e89285e1f78a16957b2dd455e4ac395860e126fdc3991bf52d565aa8dc89c7710ac21487fd1c753cc62a18f3099f308841138cf89f8302f481b4fbba1963ee6883919c914f5da44538ae482ef2adc5cc84df2d7905c60bb8171005937f66fe91ba8113188c29780889f6f3194aff432d865a5bda7dac2791e892af65618abc9f67425c4744b638ff62d8a7d8cb7515793d2e1688f4a9f5f0d4c51a82909f5708ac407889e9f4b227c26786ef08d53e8e3a281551f451936326808a9cb721749388e5a9f472bdc553889e9f433e8401c803f204d3e86837803b20393d3e13d8f4e952709ec5494f9bb0b613447994f8f82962b8a664c0152d5528666648a1921e2188c87649638c4a258a7c6caf709a50f161e28b0c9f0f3e1c84291bb0a5646727c3d19d271a432a7c1c259179e53ea1bec37d21fd2f3e0168af7179d) (ReplayFast.packedGroup 6 0x1eeebb986370e7229aa3a1c80f0ffa20243848df882df2d14b36816e899f133419684ce8dff0acc6a742fb85f6560a057c257029a0de4057802c8bd3073499343d7a7ca000c1eb4593846e164c6f943d78d4e207436d83d70f2a1bfc3c085e884871b6426c82428dff1e5440e940712e6266437f87850f791a5e39495ec8cfb5b2cb8794ae844b099c7a240c5a536224c429888b11ea00ec344809908f64fac06285b12ba901a624b82f1044a1c4438787090c6a006400f8a230d6e250433e8a7500d2160233ec2f1052612a49008c8c882f29d42c042f18d9609ae00c901284d31c3c74b4225844a3da40038229082e10649ad88591a7209a433e42259ed208a4403822508261b2caab8f4114462e6c6158f1f0d2e1d0c1788f5504d61b1c3dd4c2b84523da45cd84ad0d2d2e6e61695e5154501a632a80691d662e6a0b2c00b00e6059260fc675056d30564eb865705352e2631b8678970b075c6534b6f85424b6a5aec68126a204ca131c631006a0a8413144bd9dd23b4c79f9547097a56c2598c01f008e33247c64b2990a64ac258cc4a10e351ab631586ac8cd73b04628888d0bee19aa589c0dd0ef92c1e3ca83d927e907ce31b855303e611da4b7c09924fe25bca314adb9a3e10c46914201838a0802561cb310115296e52d8e2e957b00b413f835294871b6c9f447e38ff61f8a0f9c7d30f9224f40f94a3b812204ca508ce6d2f29279e157808c93af0a4c4e7c08d193d26a6aa9896f1e552646416937a92db0adc6a746b5905218dc3e386b50e122c840f94899a9a26122405d19d238637f482047f38f4245fa3f2c2ab29a11f3e0468d4e8efb0234097474d8826105c995472193822d72381d5f7273e25d22f2d0bb28b1144ebed8a32890f006472543bba09a2f44810438b80323a220e4c0192e7a53541c597f500325cf41c58e02831f1484096d0cb2862467202ec08d010a021c00c91111db60724243812d0046033402e8bcf09022a74258405d825a03dc0e480cd02620914046808700323b6c0118d31012a121c1558293021659840c78e6d0b5e05f41dd82ed0efa484c87f90612276489c84f84330c664e34061805d02be26a21ddc5af1cda087c00c83bb192a343c68543bb8b5e39b4149877d2379063e0e4808d010e006476d812d019a008c6988487052614840c78513096202c4188924b04ee0eea289c21f2e5200646f0920107760bb46878c9487771df41be418facc204b40e480cd2e52023404380191db6008c69884871d5e0aac2d6818f0c6a1fccb4e418f8b5a3d1429080cd096202c4188924b090904b60e4848700323b6c757808d010a021c01683bb0b5e16b45298721025a03f408e8386825b006476d808d010e021401681c9090e0eec2d68a530e4216bc0c78eaf025a59841c38b4f02461fec405952b0b9a08b421d8b6e825b006476d808d010e021401681c9090e0eec2d68a530e420aac7a2818f22223abca688935292618dc28981230bca1f9409645e5811a006475781c9090e3b6c0438085005a063c1dd85af055616b47a28a530e42534449a8513024618dc290911105261794096c22d087604b22f2cf59271a3c7a289d4931636492c56d9016890f0064002863901fa24d21ddc3bb031e006476d808d010e021401681c922220aac14984870a26342c2f280fb2c3e22622f2c0191d5e284408582e7203a342c74e8b890032042c46285e48a273da400c8edb1d5e18d46878d2918b2325474e917e890f0eec7b4818f00323b6c0468087010a00b40e48eaf05560a4c08e81230876053438182e7090e343c1ae44879ada006462984870c6e24d48bf8e9d2a3a272c29088c506f9121e7b48efa8777063c00c8edb011a021c042802d03920aac13b92011cda294c3908a431fb259844eb94d109322d320c7c0191db602340438085005a072475780df10c6063c9008e6d0e42170c2898f66831f072406f9639011a021c43180191db602140168eaf05560eec0c7874d059e121c792829715b645fcbeb8c56890f0eec00c8edb011a021c042802d0e9a0b3c0e480df10c60bb409b8eaf05560a4c367979f280a1b4c39086530caa24dc62c85ad000a20bc96484870efa484c87f90612276489c916863314751df600c973d1a4a53541cc8c3e8e9b037c7d643bb8392037c10f80191d5e0eec28982eb06221b3cbcf86d31136194c80d88108e43006436787212f9a2162289c1c900323abc04682ab29a203ec00284871f3e12c21ddc08d010e072443180df00323b6c042802d1d5e0aac1dd85130e420c4417580fb256a587c4e747219db63abc31a86cf0fe63ada1ddc0df03920064757808d0526042c2d684c707760bac188979f126e0014390921321fe4184c0591608e43006469280192e7a2974a6a86bd873245fa2f2cc9721fd0eee06f81c9011a0aac981938522fe1c843d041c9811a049425183bb06225efc17684eb2cc20014094812100323b6c75782ab010a021c2f292010b5a307c35e8023015a07243a681fd165221a23a6c74d1b4a3b323a6c2ed06ae1d9458146bd8b5a307c18880191db64444757802d1ada1af40a6877d0e065d7ca5c8c151bb91c0e00c92b52ee60d8a2f2c08d024a128c1dd831109d65984094812100323b6c75782ab010a021c2f2802d14a61c0c5a7880910164ad46828b928e07307c6ce46bd828a)))) (q (q (ReplayFast.packedGroup 6 0xa4c02e82af02620914204969905b621a414885212dc648047d2800306f905ce02e825929fa572452896cb07660d8c0b987a114210c2634a8db3095e2c6a16acc5901ae128c34a8db327c6035c0ba86cd043e08bc3a885ff0c0618f4251834f00ba018c1b3835f008e052452a97ef24ea02c429082931ef23ebc2a480032d963ccc267421f89465c0a06bc21f0da21b4c183822f00ba023404380d709d6279c62c9629105e0b54183808d05021cdc1af40d7811a1b44184869504b25ca47d8805d060e08bc4f3808d01ae0b56031825906ce0d7c16a81491e96324a1a8cfe9230105d62518174831f15d40814175895e0fcc2a886d308322fcc2c5869504b21a7c9c2812f0efa3024149835105b653340018175231a1f343eb8aa910220ef42d7863d031d0d461f985510d9a1df412c812f14a21b4cae497292c7203ec34a83bd06a22ccc5a743518f4a10643798b7916ca0d44572455187e62fcc11782590aa20c1c18482d109461df496b8085010e3edc1b3455187e6569431e84a3095e125c097877d09a20a4c0018fba8a1f1b6c9e444258aaa21a21f9c3f3288e08bcbeb969887e753fc1f9805d2e490fce1178bf329fe0c1c1f982b7010e38ccaff43f389461df216ac25905aa1a721e7d7d1056d0ef65b185ac845f10b41f983cf045e099c00388050ff2200c1de85610b860f041ae422f8c760fcc1178b6b038610b462c882e845f10b462c8267000e0fcc117832b105e24f2117c7350e76182c117808d0c760fccad28085010e0a441c184a310c50fce31d869504b20fcc3ad861c87e71f443e381c3079f08bc1a7c05d13cd08be1a7822f04b21b4caab86b4869f18ec9769724845f18ec10f95a50afe1f443e395570c761a5412c8b21069e210c2d686fe843f0c24b9241c98d1e1bd2015cb4d0961000e325800308ca1102001c22f011a0a4c1e781c922ea000c2d785211a59000e00c821f079e53540e48d2528f6023404380850c96135c0018d050055000e00c973d0476102c212917f11be236c4618002879f135c325808d010e01747d385df2a5615443fd877300462d3c6e54003a5d20064692973d000609dcbff8cd92d0a374c1e786db1c060aec15c876d26d2389c4a88337039a0fca117c64b045e114c2ff964d0c0e16bc4388a1129b61fec2874607845e114c30380490c96135c2ef422f80ba192c11784d7009202347d385df10e21dcec2d89e68bbf2fe4b94455191fe34c2287d52b039108be32587772c9a135c25585450aa22bf210fc50f045e023404280df09ae5ca410f864b00ba279cc2d877308a617fc14893850bbe28423b9c44f10e21fec4018773161224a607d8a8690e35bbc2c3450f811a01747d3808d00ba143c32580df09ae5ca4042873d10e21624c2d82ae90e3037c26b87730eee16bc56b97cf0b8653ec188473d8b0a160c32e84688a1f135c06f808d045e0214b94864b00ba143c07d8b3310e2161cc2b88090e7a2b5c5bd93d490e316bcbe685410a6f150c28696d48a1f21c4286850f0a6e15042a196d48a6f037c26b97290a6d21c606f84d72e5216bc29bcb9b055d08be232801901be135cb94864b0ef602341c1825b010e0214b9e807129b635a42c584f302aa1d145478d3102620324a6a822f17862ac4221853f2b560c5c1e68cd302c614dc494887d10e2077410597f29563300456b82811e89192e00c973d0c422ac432594d495632ac45fac29301192ac600c8ab117861884b9e805d18b234942d69201072629c48e6835b06ae4224867917102c6284c7e4888b1f3204d40a191c4956300645588d5129a92ac600c862114575cf4325c3991a4918862d6920122fd177eb6581c880570064a88808d00562f0cb9e80fb11921064043829300ba3ed468f8a5114a628ac09180df0c96054c2ef822d0ff620245718ab12a5631c42c594d5230245dc9ea82b91c1657247c086852d9a18848c14a2baa2223240468d1f14a24b842b38fb501f60c64149805d270a07248c09177206e5a8488e827d218257cc8c18a2b17e9347e04685671f6a544401588c90632021c149805d0216008c0668d31039246048bb90372d42447486095f32a5e460c8a182d105b65d848b98ed70811341607d8b3309a2124404690c105262fd2665cc73173a137c63a4827904e207c4108e48904f3a2c4138e4c995f1954330816a8ddf1bbc26686550cc2279a656c16b05692de6a6886612a212c661b196992ac9288e17f938c8e2312b458c448383520a847fe441389d20012114c4af00d25f5c03484a90c6a1c4400c801f092e1b2c35b8a2316f2004402882ab0b5a3d14656841304523d647d5848324223a7466587391e112de651184970e121c443878019003e32bc44f8fab0446089c5bc8af6995f1b2c3888019195a120c21c8f62995b1c3c3848ea11445325ea1890ca992b4a6439b8f44983f294c6654333a7560ccc60f829098af5b8ca558380987f5c3c72c8678985710a49b7842a973f21a4a5d4b9bab162e7a5a2cb49178d2b2e0c9837e92c745cc8c79191230e447c8c985230c921e244b14a75991212ac5124999809605f4664805d13310baead182ea837f06fca594999824604747318cad13cd25064a085592986091406e81fd093a2b2c0984941808e022c031956313cd214e01e95d8900f2f343dec06313cd1ad631d86b51ec9) (q (ReplayFast.packedGroup 6 0x8542518a02842b08547bb862f09c2138a480c0b9120258fa4afc62f2c624bec47585f912bd2a3e957957a94ef1e5470c42018b9e373a0ecc4010401045611c80bd036e0f5408a81a303b129d61fa836694971a9c1ee897c888b1a7c22247dd8d4e40d2197c0fb04f25b2c95a832f00ba339a35ac7dd038a1ad2522c2ad1a9d28be74e8ef5173124c6ace80351261288684787852115001e0038ea4849b001c1264333800e0cca057c007015d1ad600386b482df001c0b749e1800e27820f9c00703e509a60038268882f001c20b4659800e19624e6c0071cb9145e00385168783001c1e046ab800e1aaa389c0070e25270e0038cc49373001c79d45a9800e16a24dac00716a10536003814c83d7001c0f549ab800e2ff20f4c00703d1023e003808e9337001c5c94981800e2e824b3c0071a1d1f6600387d8927b001c510491f800e266a488c00716b5215e003885691fb001c4e148c7800e26e245bc0071369218600389aa9053001c4c04811800e259a3dac00712791dfe003891e8e7f001c4884701800e1cfa0a9c00702a5191600388b68c2f001c4304145800e05122d1c007102108b6003822c88ef137cbf143e7800e20a43d1891086e73efc23b42478c36320c6a18d3f1a8228bc2d18baf1ca609043bf82470c2e34841f3985d128e252446388c312ee3b7cb0798350e021fbc3f58d350bd60e9c08387490e9e1e1468c88fd1a6e05fc0bc864506e5185e3bf861b0b462ebc1208e53145e350c30b949d1955185e69f894512e2521c30b8c1c8eff168c7298baf145e350469f8d430c36320c2eb8ff127a258ec4a1894512e2231c690840d0f2a0f6496787bf0efe1ed2463cd0714d2299449583e50aea344a2d1ca2f1a8234fc6a1861b1906175ca4e8c17148a3fc463f8947128621b44c686fd1a261b6c52583e3074e34645d988c70eda49a42d189cc9497350c6908e1d0efe501a522ca2f0c3629146908a4b1a0e0fec62c4a4b9a86305c11e949d1dbe2bb2522ca2f07ce3162517c61b144b34aca4e88a52b81286e11b963b25ca3f52504c557288925866ca80bd19d50bd617a8ca712c2292a4fccb711a5527a6300863514ee05b24e6c231194911164a28875128623342228fd4932f20b41174965964637ea198ca930661178e1f58d76888b4feca244397888a403c1cb8964888b178c00c8be5088a402436586b7095e12a424b8fdd200a401c51788e911ea39c468084db13d237422f1c445201239cc257812f17ca137c7384397888a178c73b9009201e0e5c73989971ce10e5e222871b224e00648048d01131620b47218e751d9e0e5c800499789be1a9c5f280df1b192596222812f17ca3f7434f90091fce0bfc6c6831706220f3415c8e71139a340426f8e771ce61b9c4cb8e4329f2236c466840107d63394a248e22888b259422284a303aa403c24e84a50916174c8028fdd200e16c451780990d1248524b2ce7112ca27ce2528fdc92cb128c80784450f66135c24e848b12ca40148038be5007a1a249418301202a547472145e3a012178c67280dd1399178e8048007016a39c44e6801901be5264b958cd31b1a171c2f18e6f049206e4a4b8e42939b39c45f28d0109be39cc363882913151116251900f19ca135c738849d094a122c2e89005254a3f748038e77088a02644748a4511ea090479e93c528a5259624e84a50916128c8028fdd200e403c01e80bd2c8d23663ed8553092e151c2b0855d094612bc46c80690c6e1a041498eaf0d9e5c3c36a865505da13345f18f86899f544457d84ce91ff575c44548d980ba04ba0ccc007033123162088e50906f0064462480fa9ae180caa147338e663a8a400c0b710611cd631887348e9b10dc04c883684572aac6268c7a800f3d4c47f8f6d11b218e40038267101e08ac400874d055a00140ba822f126923fe331800704ce0abc3a648d9991228920bec0470aaa33240be41c38f921f4c0e148718ae25772431c785054e3ba2421cb6319b9183e504860e8faf614c5d447d18416251443a948c8f9b1364b3e42ef85de440a3e3d67d128e26342cf881f2d8a1db47be8d088f3b08f43538a388e031c044fc8d12864f1b6c193479b903a273227cd00122ea45dc8c084f92c691dde35386708e6b00fc0fd954512ca224a390c2a12a8901eeaa2800b00f507060e0808c887729d421d41bf8f3a06fa2f4c1c50bd11bd63ba960089fb29d427e425394ea094a34eca7511b11a5602494608c97110c390410980ce04221dfc151077d035e00c80d68c0f012c07485df83da29d44f9457f80ba1e6a2bac24115b1154600d8fae89134b4465a43b78b3e0eda20cc25b1f450fce53a8ebc850b096414243bd975a55fa1a7c47d1a5d0c3606f82db80320b6c18b40db8032036cbcb840105b50c2623294da85b7035c18642d5ac762c1cbe089450d3e0ae443a8a1b062108be38f82290e39087e33182b68333278417341758c72104c0028489187d05ce76687a081af087c06b81732b4a08bc0ba95570d2a09640cc920116c6319a0cccec30a3202c43eb87cd0d2a3954aab825919ee1b94697819900062e4c8de422f8946035c0b995a525fe05d410f87cb0faa1734736822f0a3228c2117c69504b2000c8f9857f0dca1e820b9c21f011a05d4117821f0d9a035c2ff863d09461a5416a83091b6605cc06680b1010a) (ReplayFast.packedGroup 6 0xaa209c17d04522a040be917b04520a4c74e882d0b5e262c2908005025909b68ba90c1230a281483d42099aca365c4268d7e83a705541b1417d82fa1c3438a84132cc60aac1148293003216b47a285af0a42074c104826d160a1714a18901f0b9e28ba136d653003e011407484fd179a294c1b3805f03d10826155966308261c54386817d0b5a074c2d785211e8a12120e9cf450032332445788b72fae0d8a0bec0191992594c38687152cc60aac33b82290cea007cbab817d04122f3403085ad1e8a20a430e96d50b5e150c0bc8589091e074c336826d1aed05f638687152cc60aac11480190b5a5e5c6648f450b5205f41b145a9983622da199cc291b2e3594b628d9282e315545cf4147aac6405a051c2290146051c0b88e6d1a1505c60a381cf014608a414985950556028c0a383332cea05c43d0433380321bdca398f6f1cda5d5c45783f9177a2a5c54d8d930666329a0b8c22901460c5c1768147039e0a4cb3b97672ff5051e0a380a304520a4c2af8594828f051c051822902e10cce6b98d992a7e515a0b8c3331b2e5f4c0b8433385260c5c6f783550f424a6490085210abe3f220b8c2930abe5fea0a3c0a304522c1468582ab1d5206a40b68c770f0e0d6c92440a382e2051c0518019294209fc90097570fe50796344920e8147051c00c801f014631944b740a3828e0aac05080a5066625bc0a394ab248a029433b8229014e05c433a80a307fa4f642508b8b0526314cbfd40a3814a028c33b86750032007c3ae941d06861bd41af821b0f521e7ca8f80d30811051e0b88677055608a40a3821b043a07942d480a50666536c94c84651d8a0d549aa45a98096006400f802d02961cf466e890503db13a44c441e5809608a400c801f003601bc6e584a50bc1051e0b8804b0cee0aac11486750032007c0f282210446051c0518b41049a364401683ad146e178c4da41e58096006400f893d03ca02840528811032e0cca0f2c93d14a62954016822d2532052c3bf81070e7905c633a817101ce16a20b8c1ed03ca24f400c801f01a205c44b745a983ca07b40258019003e25644588c9b032e16a2458cf751162562a4acc1ed03ca24f400c801f29b62564374877e92df073c114829300325d9cc0097fb03f30bb40fc94bf18a5256602594db0522589c7c7802c83a7007412586450b86074a4abc86f179925466cc89dd1ae524b62e29431203d158e00f80452ca659e44bc86450ac600b248ecb0517451fd624891ae8417430c8c3907d165a463a0d8c4df0482207c03c859f07364fa4a9381b10fea084410594ec922f11fc6c1490596c611fc39e490195c22ea247dd005271a3f9a462cbd121a522f62c58be09107498cc164881863224b4539487f855e0adc0318ebe90e3034455640b981722312341c0b90d05009e05c802690d702e4435484181723e4241bc0b9280d1fb605c94808fd302e444047df8172220a10bc0b9042d1f4e05c88408f9302e443f45dd817225622ecc0b912ad175e05c895083f323ec0fc8d0a8a9f159c27c454193ce1bfa298c531117a4312298c043007e41fa282c6e9045d140e03094e289c724f414744258d8e2f8a1cbcca3072d04c6097813101fa000a1bac1fd08490ad62d69012835f2e5c2cf823d035e251cc0c41af8eda0e4c0c2881f0b3e21b4461898d035e0dd4b5b8f7d00e2099c33182b51755138641b843888b30f7476843a58c6e1ed430e40b98172281a17dc54110e108565ee8f74841f153cbc5420980ca2f320fbc637271d077602e8502817312942ec85d71d02116455885c30bae39c405c84a30916175c0ee816318e507760ee81f71dc23c4c78d862b09c1077610a835b122e085417d89170b922ac448b85c702b202e477082150e921fb42ee820f04121fa42eb83a503ba21cc43d88cd13421efc74c8e3909d60ebc5fd82b9017a36a42518310874b245c2e485c70172128c2eb968909c638e41f083a489c7245c2e485d70b8e5a2405c84a307aa0e966f7831285f70d6474a40b99dc2085405c8a0b06b60e940fb82fb13e902e60fb850513e218ac10a80b913d63b842ec854709c6276c2988901152627b2271c50513e21f2450084e313be085405c89eb0a8e07dc39c84430ae256cc25844e39dc207dc01e84e28f93085405c89eb0a8e3b840fb850513e218ac39c803d0c6e55a43d987c90fa61f7c39f81c5074a18740eb8301135225bc4ff869b13d9141610a80b913d61ce42a395b681733b840fb852b0a0a247441d890511de4c344f880b9092e27b2352c6370e2a1cfc33f41f788b2175c10a8a8f15563c3c7708ce903ae3e243ef8e8d0bba3994501848b1f2e128c27484eb01723ea4744890915521a94794889503ed2a3e24e8a039dc22a3c5014ab18bae33a2547c491095227b454789f095573d6ca998215940e08542528ee0952716ec7374215842a281a547ca9313e908567bb8215151e2aac314890109163d7a555c49d1eb52a4e2ee8f3d1efe2422547ca93042a122c7bb86290bba3d7c5478f20952717742eb8e651eee085424e848b09d613a422c85d7152633a46c98aa98d4e02f45fb4a938f7218a454983f51f1213847c54a9385da1ee47ad85351526560c7974a938bba083c10485d701323cf4484885528c6077443a88dd28b23922547c2ff1a39085610a8f7289c72a3c97a42158952))) (q (ReplayFast.packedGroup 6 0x4caa1d1d3752656100449285d10cfe380439f43878056006431c8a3a869309fc565433d96aa30dcab5432ba91e1fa217ac02b0e350b5e06b93d484a31a2421b86230c920944444888b1549072637b86810cd202348064127a37e0a9c804406180be01844dc40cd89d61dca059c05d0166006415686808167146424e88050ffa017412b8ed52a560e1c0e480fb065609ec05980cd2ca2049c3a1924b05ea0f2c1e4412784ae072407d8ed504f61bcc05980cd0032128c1a440cd824e03640668145005902ce0e48ed504f603ec19e83630166049c06c80cd158902ce0e486f31daa09ec19580fb070e1ff4a95805d067a006428c849d2ca259b402882d7091602ca16bc36704ae00b496396bf153a0d220e4c4eb094a006432881c92c520e1c26b86d70cc6492c18882d7194d0e1e02e80192cb613acbaf42f588120bd46cf4349ac520c4219ec0192ee50b5e6c994651b290a5e0158dde845f13a4c2d82298056006465640a3b0b632b2015c0a3005506be885938d243d00ae117802b1cd9065618b816d04ed00ae117802b2402148416b86770cea08a400c801f0dee0a4c0d785e1032a2c1448e9183067a09dc22886850d120c4430e91790a1a02c466e4195845208bc2908293032a50c414b91a5211a069c63b87870aba475a14bc29304520b5c2908195286208bc01586770cea1bdc3168297007e069cb209545112604f44338167069217142a28ace8693480414982770c86271c18b83f507d61a145b68abb0bca312462e4297a402006400f86f720fe4064277845118a209dc34286890622187484180b114a657920cac2d7045e08a400c8195218a407c86590650962069c2e78c73173a239c6cd84db022202f485f8c6b1fce09dc240847f0556534414b41af845e148416b86770cea08a400c801f0dee0a4c38a870d035e1874342833d069251cc6cd838707460654862901f20ca14c477881a71a990e8e6289431093a40ea1c3d0d3286212748d2434985261bdc11482d70cee19d400c801f045e1c54015870d035e1874342833d09d2480418487a0867b40dc8c18c5121810b5e1178e6d045200ac33a8677045e02d490084a50bc2173424c85c3067a173c16b433dae0a1614113898885af480400c801f09e6143430e85b3105a2db466683b907322692117c22f005608a48e786f70526433c255904518a21a2424891b2845f00ac1498c8c84171f4c46d4195845200ac33a8e6d24021514248849d0bc2160416b85848147028c900802b045200640ca84ed03f3157c0e740a3805619dc11482930032007c37b80a3239e433c0ca8eb10d0a1a243458b632366453c05884ed0b42013c66e41ed808e28dc4218065023506560fc8d0a8147082c0ca80a30036484408081ec81470654105802b014619dc117814b0b420cf403282ac867b08a400c801f242200b4274804b096108be0ca8675045200ac10582d70b0a1fec940822e85af088410d822703da215a0cac02b01460b5c0ca801929c60ab216bc02b0b061524736420b805608a400c801f0416012c05382d71b96123c2f042d78416029c00c801f0096294c015822905ae130423185e11d9600b216bc02b045f028cb3082ac841700ac0518229041622645a6827709ce0c42105c02b0cee19d400c801f04164d1434d84170a1a39b2105c22903e3492c1888276835f1c043da836282fb10cc21a920a81572f145db81af178100ae548802b04520a4c37b85af0aaa154c055817d03e22df4252848b1fae1714923888f12d64694954919a83e305f405585af0aaa1484114829303e24e3425284ee83e305f405585af0aa6148454882290526010c5be940d145207ec252924882fb08a454885af0aa614f42aa85210a624314869906521aa433422688e9123605f40894151806a3f92055c229152217842d7853d0cee0a4c055815103e21b9c28485ac83e3148400c85c3093204b4a7d831111ed054600c98650526154c2aa8521025a173429e858b0b86173c66f8be9016a05444168ed103e24d1c1e6836683e33a345168ce882a30a4c09698650a6217845be8019003e4adc11785b302a25c6421c89bb08be112c47485ad08825a7441985672efe4b0433d415181a6039460f85ac815716bc2e6867504522a442d7802b0cee0e1c05594ab026502ae2e780aa81c3038402840ab803214f49ec96810dce262c4168a1f0ace154c2aa85210b160a4c00f824b02a2132466f80ab1dce07c420483a3041611b4a18833c84170ecc1a383fc83e30a4c3a8820a815702ac1118019131620b437393d9003e2f3c7ef80e905da0d2430e83fd060a0b5c1e24151913e08b424c847f00a218745e7815103e10e1e548802b30b604ca104d4730f4105f62b385ac828f092c116402b805608a40be85e12cc60aac33b80192ca633240a380450afe16bc2d6853712ad051e114817d0032594c2f086770b5e16b40a382090a7a12c43fe822900560c440be85e12cc60aac33b8675268a1a6c0f8829711323bb2104d56710de5a3a0a3c22913161c7400286e3070d00ae1558b5f2cc60064b29802b028e2f34030805f0c0e0d9a0a3c02b2cc60d9c0158f6f045205b474e8146805700642b183cd02fa162c1148663082600ac10495190871082600c82091fe900ae00c85632ca608a41558b0500560874a8f87a08057492c3599493000a) (q (ReplayFast.packedGroup 6 0x17e477e8275237a318c0d38000865b1f7c4598324845709c4269408f8456128c24b85cd0b8e1b4c047832d056a38945798f44865b1b3435d822b15761ecc3ed87e1011e1b4c36385c70b9a125c25784a9094608ac0e286cd0d761f2c3ea86e5065a2b34b0d84631f4a089c7d8446397c6145c405432d9fa63ed4a568ab517c60cb4430880a84571f84c3185d1094612bc2e686c70da6023c23181770b5e28bc7369060811f1aec36684630ba21f8497f81c5011e20245ba82d71812006434f96bd156e0cf436d8a31206a136411544638b9a284222fd77b0976336a226c635059d0476528811d02990e16031804d269508161c286ce83a7074c00e98470526195c1028639059d074e2268521002a553c83d81d323b9013602693f288a3195c167444d8cae0f1221bd0c122ea29f4a18441380863d221fec041007e3fb21e4c08d20110eb63048601059d0e4644d873e870f30c45cb8c211e2230ba1c2d8210d0101fe01f8ed900fd0d4e02d95ae82bf00e40af880085ff1b24760428d85fe0a32172c99d0ead0b4631a82b6859f19fc14bc02b0cf1052600f804919920522141c2e50505082624a84a10c724e9410442618c725dc49f786788413298c26641ed912e04d477194ea82ab558c00f8639000a594c23f851103da131c59841498c722ce4002802b15ee24d2084c045062d03fe86a8ef9234d0136015808d1a9e042407286e90212589c026802b01fe20b43fd814922fd0426026802b011a03fc4168715003258644c9917e809b00ac07f882d0e2a1fec374801902124e94026815508a239b20aac08d1a9e055400d8e5e82ab023400f8dcb09722e540a4d32b29de29fa026c0ff005604249d287fb0dd2006400f9627009a5eb2084c02b011a353c07f87fb0266195c084885d00de0524168839100560234099814901fe1fec38a8657021201bc42e80690dd212c40818d4f0cbe326c94c874504c216ec7738f82829300ac07f87fb011a04cc32b846702133a7c90040ff80560234015814901fe18dca998b5c81ff00ac6a782ed01fe1ba408492c5164a1ec494c92011a965fea084c069256e00640aa81070212127409941558056353c07f835f08025d5c35980690cae0b3c00c928104962294c2d917f142228749009693075a0f220a4c0ff06c600ac6ef81490c6e00ac5ae414980d2127495b40ff80d24adc01586e901fe0a5c6a78353002a00740a48155308e04cc1c3820906ae159493243538e025f141a940ff8056377c01586e90032007cc2a80ff066a04cc1138639070903fe0158d4f00d21ba49a886570f620de41bd86370b460d0450a80ff07fa0c5c025836687fb0c14bec40ff86825d5c31b802b08ce03fc2c383550eca147c564880c875f06dc10b88d5075d0f264da828e878b2e2401593c2874717d425a89e311f10c76aa689cc851b04443168fff257a224c0048b28841301a401584a1062e353a0c9c6110442089c529800705c20f22071cf4505023252068c0e30412064c15b80d100c60aba068c01901a22f34bcb42098d960346a399675005f064c071820901a20e8cb658019005e0a346fb83cb2c360f14bce82f9063a0b8c009808b0326038c15b43c581c60a3410481931bee586c00c8bcd056d0a360718193078a0a3415b43c581a20f14071819304120e8cb65944713c90f160c980e304120e8cb659447005e1e147ed80e3078a00bc3c281ff23250a3625382090326038c9918019003e0a321e2c0d101c6064c1e683c48797475c3c291d2878b00640f48366805f064c071820901a20e8cb65829300320abc15b827f29c6022c5e69653005e01241718bdf16a63f6c4f283b98a6a257a1d2d201134d0e8e10480d107da61c218ed1510f0a4552172cc49073226f2141cdf51c3d0346104819301c600640688359056e0d24a7140d1a8e60a0c3c580d105ca16b42e78e6d1a1659d2172c28307da064c07196cb288e03443c582af050251cc163875d0e7216ac45e8f172ce903460718193056e006400f804501a22ab499184a71bed0a0e0c980e3055e0adc00c801f06ba0dec141828d808a21c2141c0e303260d7419f96cb0ba20a0c17285cf1e190a0ea3982bd2ce907d68c7916908e246420f5c019003e1d743b18a6a83d30abc75c82b6832751cc45240ff8dd2006400f927b061e089ca0e8ac681c700ac071840107720f1404683a30266195c00c801f162e2b1c7de40e3805651cc1dc808d074604cc18e80e3100a1ba4371870923fa5c7c172819300ce07a2071c02b28e60c741dc808d074604cc32b80e3051a006c0c9806701fe0cfc17181e90c6a1c3c39b41e9a49607a491e40ff805602341d181330cae038c14683b903260f1400c801f07060d8c3fd8803074a03fc2d940e3805602341d181330cae0ee407187750ff60f14401837b01fe0b1c38e40ff80561a941b140e380560ee404683a302660a0c1e281eb24f603fc53f80e300a107ae01583b9011a0e8c09982830cae0ca40f586170b465c7c38a93250962038c05281f5123d07ae015808d07720f141d181330cae006400f87f90d320e941b3836306f207aa1e2c02b011a0e8c099865726b600640bc8fbd0b5e404a1d1c63900564d44015808d07720f146a7840100d20e8c2f08c19062d0e8e015808d07720f146a786390e2a0e8a1e2c63900564d445af43b99aa2) (ReplayFast.packedGroup 6 0x2b9c04090410c3a0c641b4800900ae015411980bd03ae1a14164833906761e641d740ed801a470c020863f22da114c04e8521011a03168658005237e00548428001237a402456a87f680f701ec00a9085000a46fc01f82991306224c4258001237a031475a9008813b027403d80c5801a470ca618040813b001415b407b801a470c2ae8040800b00348e18041002a421400091bd22f6069c03d829300560274804800528fe3e6429090cb237604fcaa2862d090a098204ec07b005600348e180410c7e01c4c13407b802a42140208b39201200cc0008d4f05da46f48bd90cb18463a1c449884b0a024e948d44041802a421400091bd0082069c8bd4041a19600348e184670c6e01ec00a9085233a01040008c63237a45ec04e886502d23c8c0b38137027a46ec8b68357231a075c82085472126011428d84192cc2536ca18856f082902764488b8705260e1420a407b800200548048c63233a432c984917a801b003400a9085000246f4299812d002a42148bd90cb000246f4299800d233a4c245fa9008801b01ec006829316723c1a006c015210a432c01f8001237a45ec0d386310f0e26cc8dd874906c60cdc2998f6103f606acaa2888b11262244006813b0272228c433895b1196059c3a98755073e179411a94590bf61c941b488df11c62c644618217229a0ddc18d82cc80f700548428001237a45ec0d38787219618c401f85331ec24024611807b04c61c840d58893112204ec09c823f0956219c4ad904102ce1d4c086820b28b1005606284a9002a3c1c04e90cb237e189c00091bd238203b48e18783024e45b4a5b8987112a3b04ace8ef7208240243f392f70de202348c680a5087657d2093c001237a00548df80ed23861e0c8e08f07013a432c1aa918d25ee1ee46f687ae81db54cc062409d813a031600a8466813b02748dd80151e0e432c2548491018a180c42d85b1095646bc8e090411d8202640f140c58a42535a04ec001237a14940764015800246f400a91bb018a1484291809c818b00548dd90cb000246f48bd814323861ca43188787024e1d548048985018a23c414b4143a19645ec00a91bb000246f41ac916d0286467438191a92612077480441438ac218dca6b41278c621e1ca89826281db54cc8e140c580ba2ce400281550056098200ac549002a02760e7919c802b00548e190cb000246f429794310526023461140158a92432c7e591af013a031400a919c818b470486584ab20822a04062409d8e721524adb40159f9646bc8e0868928ee16c47a188e911ea11ec04c924520810006000809d2ac6467400a8f7b219500060f69009024e14f4842801522f6000428d85712352016c0d190cb01da2bbc8ce40ed83da005415b82ad0cae432c093853d210a45ec000851b0ae246a480484a9078a1f141a94037856e00ac014c637304d00560f69009024e0b0c290809d01da46a402d8435002a00a48e180372ac6449c84284a920823e8424890cb23822a047c991af049e25fc44588930132057cab64037858646740938521013a005401491c30a6a42140f69009006e3efc340934121221bdc2de91af04d2470434486ad248a2a02014c3c506e6443c1f38680802b049c0a182c30a42027407680150052052c6c79085075a553c8ce853523861eec0f94143858614842d540ed8ae2550400e8fbf265902761618521024e46fc2369085013a15c428d916d219603b48e185350e5646742b684a90956124489191c1150209448d740ed83da40248df90cb024e567444982fb002a28240a1409d88da0b0c84291bf2196189c12781ed15aa40248d4805b086a00cc09384f31ec2567449989311116224c446823902ba066c419884b106a20c425e80ed013a02643f6446da37e0b0c290812703da40248658ad5006a45ec236919d009e203c8d484b508e31e14ac942c3858642142408471009e46fc865917b092612d650491c28927189c09381ed2012098c3c28891111a256c41a94b710c645b479891a889030b0c842956309010b0e0f690090586068c8bd42c398da14f4093429792ea4672093c1ed0b5e0a5c8e185570a42049c2d782972386156c2ab82c321090a5e3a485af15220a5c2aa9084890b124c8e0448183da308c0964471824e07b60f6967b03da54dc8e190cb0c6211c4842917b237e284c3c2889112b61a5c8dd95670a7e18f48e084ab0922410454080c5235d07b623881ed210911c6238805d09021564233448188e20174236919d2b6a4704865810b12822664820897f0fe911c6023808b00c611c424081cf13cd120604690cb05263ee2238c5210ab246740468293192d01862aa806084a7094c21d446d9e0e441c86544679e0e3eea093d17b024e04b2231c78512bd0b0e0f682970c6e467416191ba852f07b414b91c28587432c295943105264d4496e4297a33a46ec295813f201212dc8bd42758caa0b3a0f6d66317ea432c8ce8a052385050e8df88f1233a58d480440018002448c8b6813d052640240d182b7219600ac32b8143233a18ccaa285351712470a0a1c2b70002448c32b8639052d00068b6813d05260dac00090090066068c02c81ed30e900068b6836b04ce04f414982af219600fc16191c3000251fca9b854b237a46ec0a188b91e4500061b5813d02b246745c3888b1126225c09a886714f6050c19d91a92376))))) (q (q (q (ReplayFast.packedGroup 6 0x12a408d82d1028620b41e7414385a2050c36583ce828710bc10e952b05a2055430486110d1e1adc1d688fd02862b9413886ff00de11ac2bc8f3282ab10ac16882b30fc21b520a1c6930d1e1adc44f804e82370554047811b0286128c24b84af02ae0064034882d0e3e000437394f71a0207ac5384157aed211340ab815f049204c40004157aed2066c22686150c760d5c7b8842d039658e4b94877d02ae2cf20e5c04f06de08540b5419b98b238ec0274155811e046c0a1849709461b2c36883f503961bb46fd411b8286128c24b84af023615240aa86cb0336072e1fa8a5d011a38ec615829307cd066e09782ed07ea38ec6158be3240229820afc00114e254220aac11b0ac217342a484a3092e12bc0aa8069129905560aa8019105a1c7c0008a710dce53da0aad7690c2a055406b952b025e58e4b94938504921df40cd87fb0c8a150456e969482ab404c027836f1f36279c15b411b8946125c257815f011e046a0a1c08f094614840a1815f092e12bc08dcd510ba60aa44348877039610aca95842f07c60ddc10c821b043a572408d85c1100a1a440aa899724f62c04bb4974e8237046c2de82d105660ab4b9089ab114e3afc3bd89c28397354443b88690552174c3fc87fd105a5da40e5811b089a25b20e5c5c10baa58e4027415f892e1b4c0af94870ba629241fa82a92f16072c3fc842a8287050c1fa81430fc2148424b83f10d8651cc41685d3085e4d9410c826087e3050c3f0852107e1050e0a18521011e3dbc1f8ceff26c9050e29084a3092e12bc36586d30da23164a438429028638ec736821917c60984ae243e7a4022f8c1be43658d6a113446c83648793134c24784d485df08cc63f92e505dd0ebe6649653003e022c5568af700ca30120bdce4d07be33b2096c12d0b5a05ec00c8e91075e27dc6a143af8dfa2974a9587fd18b204b42d6817b003209241f183af199e065c7108ee508290ebe6ec8d991c5a231c15d914282f7006474883931c1229746a886fd1e8a5b8c94c8d9919de37641338e2d02f60cdc51f81b70576530208ace8d0b3e04545f883c9025b29746cc917f0726382437e83a718b2376471682bb229e035c5c18d0a822b3a342cf81151c9e0e6409641159d1a167c11e81151d22137cc1681b11292253c6a1917f24c223941c98e09075e0e9ca4f8cef1c5a376420681b701e21f240cf8118822b3a342cf83e707e259f44a2894910ea498420a947322fe33bc1d397571c5a04546cc44159d1a031c70443f189ae136c4cb86e71cd50f9e746859f1a8601e4085809120150f26746859f0d7a393a1d7c99f1aa2393a1d4c6010c221a4c6c143a39dee3d74743909a870b0fac16d4377a676353a1b9c65508990d4e329844c86973a3c1cc8e4a86771b6c4be433980325a1a18dd4cf2a4d0c0ea2c96a913290bee39794a50649084626f883904222bc2177c771017a3f52166c99b0ae6169a164d019209614d481d42c39a2a2b6a0e6c3eb067e176c68b8349009607347778a7e856705946a7429986022e1207fc4b301fd04ee26b813a836319a40d8402f85da00ba098c4d702610a5e17689e882a320745df41398c9604e2021c04302a109a6884896284c750e433e425b84b62af2130c6eb0f4d095e011855084a3106c244423f867e315a11ac06508e9085e19f837e800b00145f7420b8f0a27920f9c79712f907b61f8963b041a291c4a241e3aea6283c3bc87750c2507769c087d10bcd075e1f082370d4e1f743f593f4839f0f6c05e8302835740fc82383a32079069e177834b05fa3fda0d2cb8f22fd066e0979639167905a60788f11305a198c0b48942831703c411f8825301e144c46d866302d34ba40c582b2809f13c45f18000802f466c8d885292371004e0238017055a0a4c0af8169002609e4025804f0f421652009c047002e0adc025815f0026059a0b4c04b02be37ba00bc04b02be0c5c1fa804b02be013c00b80d52851005e025815f062e0facbdb8def0022005c00988d706220ae402781590b2a305c64c8d431a42066c5d38c10809b0134099415f82d218d4023815f02ca609a0afc169008e013c0af41698096013c02382ed02d2327c15b819b07522ebc25180151f8a04447b5419b94ba22920b4cc9f2b01059e1d68f6682cb00ac15b415f8c6a2d720aec2d1059d055640183550705053e00983ad05d103fe07f8a5f029e434c77c91a4829f053c77c898f233623fc81d414fa03e43248628b0b2619018603094e2828712c404785d2827f1ef4b47413b926e000a09cc9c1204a00e4834412d9d1a5704727412787c6351a076ce7f1cf239843838be6818b23c497a409d8946053a040c69b16b101fe0a2869d14a204aa03dc821103a361202bc81b19024cfa02ac44518fd01066dc93b109a50036316866a8013293c4b440059d263a2c67693d11d1d00060008005237e010400691c3002a42148658627001214842a591bb027e3c1caa24001813a00548428001237a06941e44009801a470c020863f08a600048de8005237e402400a9085034a2b5400490cb0c4e00348e1804106ae12ac8c68a8b208201fc94981d702c90026865809d000a46fc00691c3008218fc00a9085000246f47b0916d027a01ec891825701da402456a80c5034a56745c885271262222c44991bb2352228c09a884b09561ce43308db910ba) (q (ReplayFast.packedGroup 6 0x332401684e9098a538c45f84d703ee025405680af032e4a243c58317283a588484491cf208a0a6400b40afab1605aa056c091293e342c4f38def0133099c1994095a2fe332403880ad2d7a025404c40ad832e4a24a0e851d0b7e58840a34099956e2e643e1833c812b45fc0488fb50f41022645f83f0805b001c032921130b605aa002c007003e39b401687630eba1d842518547000a32bc30e40059cda22fc00381f10b9e18241d6964d13ce13a479982d304ee53645828789000900b673680070122594c03294e3117e36ac2e185cd0aca128c900857906ce0d8c0f883b307822c64a57846505c613a453a882e800f049402e808d000e00b40448095010e3e9c24686bf0da248045b18cf9019a358a04ac007024a0c44044c02d04ee00b42c58007024a027490084eb0612492c2c5811b0f4100b60168007011a049426b80891276036c16d83eb06220f3434f86d10d7e34cc04a8c73180e31e44e88c54812b5f8c7458f0507fe188455d8e0281132974016c007005a2dfc046951d09d602bc26b805d0032022453885ad012a375463a8e671d1259f406389430132381204ac0af00ba13ac016951d011229c42d6952b1026001c5bf812509ae02546c98dd31c2e3a3404e86a713de0894aae409589d6001c0168b7f1b9a02bc02e808d2a3a022453885ad09ae02546148d591b161f3406389431aca0266974831f1e890256057805d14e216bc003812509ae027404a823d046e173c6034095afce4fa434f878523b5022600c8d971d1e31dc7348e8b0f3a3a4a016c4eb000e049426b802d2cea3c1403f80891c9a39a470897e3247e28e2044c05d024a001c01684eb0f42119405788ed14e101fe00c8e8f1c96020c63a402d89ae02745c04017832a4642003c49d01ae023414981250216122c03f8007233602642e28192800f01fc01e805d015e122c06b8ae909ae042c00b844b11d223cc47a8855000e00b48e691d3236a026479e8f51017e29c473683390b9a1b6435394651d5500b606b807f002e001c016803d015e0174574844b11d620d4479889510aa0494046848b0526042c04490d32b1a2472044c03d1446433c86480890f061ddc7a8402d815e02341498094800f01fc05780d7002e04a4090808d010e13ac149802d000e02568eb8a2321a900b65998910800f23b402e80af0b5e14f42aa80d700fe00f45748017089623a448d80070b5a159c0168113144241ea016d1c70f0a45f2003c05d0252048405785af0a7a173c06b85cd00fe00f45748017089623bc4ad802d0b5a001c214952b0ff65a740c88adf0dfa2dca003c2e515be1d543918729000e0ecc8c7401780fe01740948121011a021c04280af01ae2ba412c8521012a02b470d824d11ae0dd40a6801706023f1a0a6d1d70a524722056c259011a04840948153059a02b45284017811a148424580af010e04840948e1b002e093404c81d52b510256290807f007a01740948121011a021c04280af01ae2ba412c810b26ca093446b81d5012a3baa03fc12500fe40ec29080af011a021c092812102520b24825824d03ce14bc2949045059a410a03fc0d7011a0a4c092892d1e3100b6092808d01ae0a4c08582ed005a0254056807f038607140a680af011a021c09281210252148412682c8838b04a4092808d01ae00b402e8121010e02bc056807f012a070c1768ae90526042c0fa8521049a04e478e81c483eb035c02e8125011a00b404a82ed0526042cc11819309ca506c86941c385da02bc02e8ae9011a0a4c092810b03aa173c0fe81c3018607144298192838b02bc45682cd26c9070e0fe80af011a0a4c09282c90216053680f938d032501fe09282da805b04a4090808d010e02140578259005a053403f83628327469486282ff207502be251819309461d6c3af8519011a04a40438121015e17443b0824d301102be046805d1f4e0214043812102520d5c0a682af14a202bc4f083790386095a057c5e9000e0a040578a5a8327064c24e81c5011a0a4c7368c8c838b064c2d741c1acea2e020c9c7630aa63dc414f81c1024a0b6c3b1852104d231643a883a50032316441781c5011a021c09494db0b06160420b8ae30442200c16f87d9032607d2134c29f0382049416d8c59093a0174275985b0ea209a214fc5cf0aa6151c02e89e704ce02347d383570eba1d8c24e812509ae0a7c3048661050209f420b82cf2402342c199429f80ba279c0468fa7010a006430e82e1052224a437e882f053d0b862908125253248041f8429f811a01747d38085010e102414f87a90f5a266c16e82e114ae21fa167c609011a0494094805d05b60fac18889e705021c4a02ac23700a905ce25283650c6e0b3c32b83ad1db6598c8bf8def062e0d5c0b9426184c231e2222d7c718d110ee3b58c6e886b00d495c84be885b129400043fd87fa41a220cc6db103a1c1220ac2a1220d0fc66858b0287cf162c80943c384820f0a1bbc1ed30f1015602a89d086df09f4a6842899b7e10c46e94275a326400c8c391891f6658d2130cc610bca31520e5cd591b2630a45de8d9901e208f49c88caa83372a7c70141578dce60c2058c63904e902a605480b109a90106144806700810126024864c823727f408d41559b722174a5589132511046e08d87cf0d9602343408c9f0d02527412391cc82872a9c13889fa8237) (ReplayFast.packedGroup 6 0x27943c28fda81d7598c1b140dd893a0002065c181030620f2060c76d0bb102e60038000813b14d4231407f81be0146003812e80733d5c2f540238f0a3502003c0232a3a001c01c88a500464edc8bf4039aeaa008a012ce330b5d001e011893b004a0ce413b803916da03746cd83db27ba238c4a58c0909ae6174012827700722db406e8d9b07b6001c15c80230a323a2c782807e804b00e406e84d7003202740128b351ae90096012809d000e0ae406e8039004614640288e8b1b12392403fc07f09d604a203fcc7301f60cbc19a8b8d1c05014601280070572037401c8c090046146426b96c10862251c4618051051203ec197833504ce2d9a028c4d72d82250c974843128d20142012c039024a001c01282b901ba00e4604802309ae3c14bb096c12fc6250c70a88cd2806171c7234025800e0ae406e80391812008c26b87a11e0a0cbcb0596c1161e099c2878942800f02e403f80390526008c3d980dd093a001c00c827716da366c73683db0ec24614800917522e600948c08967136d02e603f80b9171613ac23240b980721e8203fc0230a324f5406e803918120a4c24e800709ae042c04e80b900fe0304b60843112862524974890b12ee0a247268cd718c237fc20c866309d63904b7e934328d24e9c70a876f05ee099c1f793810c1d0306011851927aa00e4724803909ae0a2400c80dd0072302412888e112ee236c97488e3121e237c43682930046127400384d7021628cc3318e8b18e633a46c484eb0252399415d9343274e389c3b7826707de1674307407f80323a2401c84d700fd02e601c80b9024902ce00c80b31cad02e6011851927aa00e4587809d01ba00e4604802309ae1e847828a0f2d825d844a197e325d213ac70a96fd1c81027601c809c816700647538399190d027626b81c0807327f4011c039061a0f3401184d7202a00e41fa83eb1c2a00e41fa8e4f01ba00e41fa8c090046135c16a8cd680a313ac72040238072297472480dd0716008c03e8c0909ae0064028861b0879014636c814c804700e402880b30046037c00382b7055a195c04e40b38072014405c8007055a0adc32b973714da05741488019105e02cc78283110c42284494c877b0b860f0205cc007055a0adc32b801b01be02760ae816680a300e41978ab7000e0ab413d82b70cae0cbc464815d019602cc508805118ca074a028c49d000e0cc4536801300a100e604e8039018205ac05c8c590dfa03741f180f6817305ac05c80191a7e254c4eb40c181ba33bc060803909ae054a060c0390172350c37e80dd09ae00640758cfd181e32ec67f823d018103ae63c86fd01f203ac2cf8e9281f31bf426b80191d5a064c3e383a71c2503ae26b82370032320c2f6894912ee03ac275812081d7135c3cd8e92807300e46cc40c18cd2167c52140398072037465384d72c76253c4729459197e35fa01cc0b901ba329c26b963b129e2394a2c894912ee25144b888751286233411b80191b2a208c06083d90f2a09cc645930f02b20cdc3a483610812092401c40c18032365426b8d031ae21bf46bd81511aa902e606e801901f20924a958c591c62204c1e6809d03223654653812d1ae600e626b963b128a25c443a8943119a252c11b80070216103458397c114361e540db8273191602d404b930f007204f409580c101d6213c3e988a3026a58ccafd8371017104b661a812d1b59064604e80f9000e092471886fd063a03740c881930352303c65d8cd5047a06520d4c2490dfa38c40c98c79035238fc096c59f025906a611b81a8832b1b6c15d8194835313ac0908195057637620cac00709ae3fe48a181a9043e4fa20c9c4d700323ab46478de91c7a59f44a192e909d65bf474d419189ae006407b8191181605bc62d419189ae00640c88cb719a233ecb3e894325d213acb7e8cf08323135c0c8816f82de2c1a0c8c0191c5105beb1d894510ea4efc17c97c081ef135c0eb8c0301ee13ac42440f789ae583c4bd894b03ae59f4676409d81f209247188e2701f2092437e8e31000e0c7462c8d931d1a00640b7809d2286129c15d80f7230505be6e9800709ae00649f282bb190e5a147538ff9229e0e4c0d185ad1c1e59dc83b40f982d60e2c27580dd02d6245407c8c091c92135c4be86d91cc905ae07c80dd1812135c0b5816f09d6064c0c88ca707ba090c67141938ea2090c735419187be07ca0b7c4d719ae35fc0eb8e4e82d700642438e910032365426b816e81f3006407c816b0d4e3a2426b80191c9605be1ee901482d703e474680dd09ae33bc0a9caf51c9d03e66cc8d7f01ba329c26b945911c6252cb1d8d9281ef1a9c6f140dd81ba001cb2280f901ee054c0b584a30322064c46b816f079a35442e78aa3032a16bc21f419589ae111a0c9d73714b106460a98245000e03740b783ed139a492a0b5c1530b9e0a4c00385af1a9d054e00381d8829b13ac7324129803231cc7248dd31d123994a1f8768824b135c03f8f0482431b6436d8dda822753447b3407b904a01ec6c340cd8c72114205fc62d04c902bea2f85a2815b06a41cf4095812e528cb19408980262952016c7e52cc1005ea4c92df0d5500162518005002e14840444017800e01946648005005a1314a718dab195e11ac044801706c60d9c9d187450af215ec28e85bf0b7a588411685a3084e092a00bc00700ca))) (q (ReplayFast.packedGroup 6 0x21fc6d586e31ac652e4173924b2ff61d1c4aa8718824300bc01e8594820b52746bc40fb8a6a18bc58e95ac81eb18e40a79266802b03b43d088a501aa2c3cb3a81290db60484082845b0ba2005407d80f500d250cc28987892fc63c1207ac36918c2335c1188e15057606dc07a833707562344469892f11660c8ca348267077a3d14b618e4481eb0aec94c83491c8a061c07a8e41025603c45ec80070a3224dca55846b0cba0e02095c411065903d620880f52dfa22cc3ef4015820a116c3d0833f1f3a088400a9808820b04a4076967502422c3c08287a107ae04ac6308e152e3e335c1db8e48825704a435380ed02422c3c1eb87a100d20e641ee940f18aa5c7c6034121961e04a436d8e4d18ee01a411d81211496116a090ce4d00d217446768af51e09041607687a110061e444028b0f2cea0414b71833f0f4a08fc1c1838108b6089c13381290d4e04847268c7700d208ec1ee833a825300f4bbe4121902a1a9c090806907ba5574103833a82431b6c2088e450ed61a343418e4109ae134a082cb0f082259d43c8803d0f42041407d812106960e6436d881d1c2a0aec1eb845b0f46391ca0188d3119e22cc2ee8a3f0ed6099c7a28e44824339347478dd7040638aa082cc6118ea080c62a40fbaec21744109401581da00f43d088a52cea005407d82b7079e081414b835525321eaa07dc8a5002a03ec0768007025e0adc1d695e8802b03ec0039675114a0174082825901ae094c00a94d902da01a41ad8e4d0f0a4922082c05d000e22947d3801504a601a415e8fdb1c9a0d6c10540fbacea22943d080fb29c6594c13f961b0692017c10b82af06a60d54b17923c81f703b401e9675114a0adc1e783ad040a0a5c07d819907e6492a07dc1ef049503b607688a481e72c3c076c7a104f200f419780dba9a2013a01ec7a1114a03b458780db00d200f40158019000213a478292010e1632b45138267164d03b601596ca81b73c144138e4d007a39143b58c610b2e00645ec841101e2041426b84e9270e22ecb3e8e41036613cc4a186e11a92175c23785b50f225ef201ec8a5005600bcb98803d00d21e844528fb5161e3d1413383090b161c2c9d388b51296289c782403d914a1e847da8b0f0032393401e80db1e0900f6017803d1149036e5ec8f4504ce2a647208309274e162c45a894b1219028e017871a80d3135c3d088a51e0a01a419f80db073203b47808ccb09b600bc01580a318d503b606d87a100d25b8c1cc8a0d114a0cfc1a48121161e384426b801901da31d4b9e967501fa03cc7d28c7908fe285a06dc7a1114a01a419f83492dc648040908f0509ae2d0c06d801901da3a3c692967501fa3e9457d847d141e3a1474986a713a9036e19f84d72a1253dc017802b01471b9c38b823f30660e0a034c121161e3c1445284d70f4203ec1cc8e2b014601a4a8440a389ae006469281291d0a54146cb893b01b63a4c0bd8ced29f2028c46d412981fa5f7c1a788090ffa201428c961b0cb21724749929919da0cdc2f240fb8242384463b8c550252006407d973d18f224ec28c834f165d04a645284d700d2332a090cf05114a135c3d0832f1e02137cbbe94c70a09041603488a481e70f7435386db1042108cbee88dd0f0a03ca07dc399003231d43d088a5065e2c3c36d882107a65e1cb3a80db2866301c21185e511b60cdc41b9299087503b60e683848147233400c8e8f0db6206c2f288a9106e0cdc6cb8767020a0e0a034c02f05e900f627482f4805f049426b80a3005e125cc32402f807a01a409286cb0146006434f8425087253dc54a811b14e23b44090874901f6536c9008621005e3c140768593120103ee00c81250d9600f403494f714e21d24212811b02423b4454a869f03360e343a0841e81e725c4302403d8d960064363812509ae028c01e849b30ca03cc094858b01f6273c55c40fb807a04a40b28019100d03ce01e80f3083a0592079c019024a135c051803d09366194094808d025500f609481250952162c00c803d011a03cc07d882d0256055c09240fb8266049426b80a30d8e1d4452080fb09661b9ca8884d3099e010413a8223162103ee0928019120210e454a8aa11da25164471894b18fe2fac05e8fce81e712a401e808d0252028c00c80d109f2159c15a403d825212a4079829301461bdc068903722ea00f407d40f3825a04a409284d701461b1c2c580190d3e125cc32890108722a541f081351da212ec526934711c623747328beb10be22ac07980bd135a06ac0e741358146547c10d969c825b04a409284d7264504ae64f8aa0825300ac04684a900561b0c5ae412589460002081ca2904ba3bdc01d905c8147040cc2d80a3025504860948a948147040c04680192cc2028a081c103011a04b401594ab0cc2006403294e30d8e007c09286c50d722b1c55d812112c904963738125020602342748997025a1984b4094ab00320194a7186c30d6e0b1c55d958b1eea041ca6697a107da2da40a3412d820608a4046410382ca0dcc0818db9025712a40994103824a063c08194d10aee118442e838309d24a84a66834d058d04a622c8438824b01a409592a10f9e04ac0948125092e3e6a095c22f05e104a603482ae824b0494037801929c60592092c6610d861adc96182c682430abc1838f7481f745dc8c08b1f22e903e6015935081ef) (q (ReplayFast.packedGroup 6 0x15c05d807513fa31e203ac0750736030c6cb80b90002015c04889fd19de2fc425280bd3119030e03a805718f901d606b80fd038e01fc630807f01ae03f40e38e4901722f6403a80571a5601e40618e4c81fb035c03f8057000202e407e8d2b17b2392463080790ba2393c40c84e91c820f9ca1340fda8e6035a06fce93022a31e206bc0b32eae000405c80df177a035c65340df894a00bc58240d78002129402b80b901ae3f0492940d780ae02e40489000818759f44a49261063502ee4fe8d42816702e403f845f17b2015c695800118c201e405992e700b102ce03f8c611c9249844a4967d1c9901fe03f80b917d601fc02b802b1a7a31cc042c39526f101fe20d8057114a26ba03ac23918c101662748e4080af00ac0b240519d1e0144725882100ae33ac0078e7318ea04a4b6781630ffe1ccc73d81851c0a5b8c2108e2880a3014402b8ceb1d1e003c7398e89046e10144a2887518ea058c1c98e05074e38a40db827326b23a441ea882b2f46365202bce8f001e39cc63a85d11d221d3c028812907263814a4383a71b2a38a4ba48e8880a3003c63a96cf2f29009e001807e801f17347488c75001e392c2e780b2801f170c741800f0372173c675400f801e173401383390006001c0978c59079a07fc042402780a2003e7448bed0482173474888190b863a0c2e78ceb0372003c7258ca91e2a317c18180b71fa2015c80a86890c52136c954926b08f1003e2e18e830b9e33ac0dc80591d122fb412085cd1d2220642908b3b167e00045f1800f1b2a25841f098432e2e01d451e887310f221ec35486a30b1624e49308995296211bc279872909a237540788027135a05fc0a0856b018606842838e7b124620ec4508585031a17f422a8e8f0ece09bc36f87830c9d003e2e68e9117da01642e78ceb00022f8c2e18e8303723a2412088190a420bb405d8dd5001e104407880d7132a52c406f8075065628f494b86290e5205042b592a91242141a06fc5c31d0633ac0dc8e890b9a3a4440c83d91c520e9c7028c75030a5a1494340d7848224fc49c887d0f92250c0ed8c7f033a31d205dc92b09a24ea4714846f05720f640df400f8b9a3a445f680590b9e33ac000810f017602dc1768e8909b609046ea800f2d0e31fa007c4110b863a0c2e78ceb03723a242e68e9110322cec59f8943128a4ba449c87d312e22654a588141001e030e0c18c74801f1d34007986d121220fc23c86dd064901667448bed0482170c74185cd1d221e4c40c8b3b167e135c27894530b9e12cc4a189451292253c67592e9127221d493088e50372610c2dc8377296251646ca8e29107e392c4958dd5082203c419087c9022e04641928059028202dc05d86dd1b0102ce11d881b0f66106c78a842311c6252c6758e8911823a3a020ce5b091a0102043c02f04550036255800c810b3a246758a3d1d2102063d0862080bb1cb439885d680a3001c00192a2801b000c028400984c2301a001c08d05260214001808105da0174085808709523fac004903721822be424891788013021c254808700ba02341498003010202e4176800d21a2435486987850df60024955849121910036001805d1fd6020404282db079a02341498a5d01720bb408580d701be412c8eb80c31d821bec447800d18a225ac3c486870be2313c05940df81ae000c02e8feb010e02341498085010202e4176810b0f0a097c447888d12d620d406f904915f212448db40df8df6552206bc00300ba3fac043808d0526021404082ed0216411c57c80a5892246d2043c08105da0234149958100ba000c50c808d0526021404080b905da042c79380872346431481d878502064cbc337888f228e17dc4b580d72a964692043c08d0526021404080b905da017408584ff17a21124868901f11d61e14af18835216a19c406b89c8810b037c04040038102037c04082ed09ee0234149958101020b6c05c813100060d5c5b087a0800702e400184f701020bb404682932b020234149800709ee03f458d808101720bb40348b6d2ff5020604682930102188408e8007000202148ba90c10006021c0a38bd0810f43040438293000e048c30680a517a10206040951d00290206040808c81932ecc1c78c4a810302e4040808582761ff400380032f0a047402e8293096654ac00a91750c4245dc8c086250ace191c22b883311d22574abc8ec7206e126c8c14081810a021c05c800301fa01740038fa7010203240a6824902621834a558d6d0469053600a87510c4245ccb7184088103021c05c800301fa0174003814d049204c462c952b0ffa137448c89e7295602047ba414d810e02e400180150c42047c052c0fd00ba001c4f381472b163dd409184d10de60b5c052869b16b229ba08fc11f1afd04c61248130823b01c408e8249000e0004a9587fd000604c424a84dc823b017405c8019002a0534256808d0246460c8c090c113ce3e9c37d82671b2a3a3c63a8e4b136e0bf444280a5058a381408e92991cf5053600a805d01720064254814d053a36520a6c015028f1f0406b8b04823f09dc08f402186d2562a005c00b004104d60d18e34825b34f46958cbd202904ae01e8a7882431274051402b8256006404882930056201c09f812082570064048802b055e018c09f8807005e37dca8380a30526594c00f89912a3e20b4679821b2502) (ReplayFast.packedGroup 6 0x38e2cd80e282370fac0ba4069883601a2083c157088901ee37b807a820b001c6f740c18c020302080c02f19e503de017928081c708dc0ee40d9854611c2060c61103c102ee1528930811f103c0604089846e08cc094408789be220c158401989be1d2cc16400fa47608341e14007801e00bc0479769089a001c007808f005e5da400c975b098a00040f6800f005e001c00c808f2ed25d6c26281070112132410e82231302021c157877f0ef602ec4d5882f1c761e2c00081c3095215b408094fd042a0a4c1aa8199086e0adc02280f68177022400c800f005e023cbb480072eb6041c04382d100c218f431d82af0ada0874111877f05260404a7e84c5130200041368e1b0a62070c0cc804501b1022600c800f005e023cbb480072eb6041c04384c50996046c41780e30c76057a00cc007001e023c00c82af30b6041425180bb0c760222082c00700320abc2b6806f30b60a4c007808f005e12a42518001038602ec300863b05a206ac03084af092e14c41368e1b09a20d8cb7480d99fb62d4c23189e4817700bc36a97211d75022601784a302bd021e01780071b7244240c38124808302ec6a14007895e00bc020804f001e023c2518001099e001c36a863b13ca3f6c3e0878503d90106007802f0386365434f80271b26013c1208087206a1b6c6ac400f801e010406c8105005e1a04884818701123fca082c2ad055e01841b2836681b30104007802f08060fac1fa882f01b20abc2268cc1072103661fa840107d6100c1e680410112003c2c5802f0d0244240c38d41165604141618a671a360b541c4404181120104007802f0da21b4c1e7806101b238cc6fd40d98286059413e865b005e1b441e780630da61afc04483eb07ea20bc75f8e7d009e11f425180d8828700bc36883cf00c6003c03086d30112182c1488965060e4ea40274089801e050c044828102ca0d0c5b040898286003c0178681011a327c0c38b6106820d0c0b2865b050e1984027800103ce127c080818d01123b9a0a1cb5f001d038e15780e32b1504160178681001e162c1a840d989a21bbcc0384cd1576562a06ad01111f50066092808d005e327c0c3400f801e0354017804f0da2046c06c8663222211341a9837302860dbc11388591ac6188400c8ab72d7a3c4419e40d9805e046c368800f0526035417687a122fe39b429083cf027e2e8a007c0d5005e1a04046811b265637c48c090011cda52740bf8669001d0106017885d009e021c02040d58da20364017804f0d7e1b4c08d882f01aa055400084c3020a038e15780e32955055606a802f0d7e05bc08d80d909ae057c0828263032904160aa91090209065615782811e661ce40b240d582360bb45c5917f01aa12a4bfd40d9805e18d42268373075a5e7c32b8515044e03640a9c4d7126a051a06cc02f039a000200cc017023600bc3408365089a195c1d683530c6a054c06c82ad1576586c0ca83990292030c76e8f850031021e3798107010d06ce9aa808882eb3d342be8118829306cc02f8175029107c620880f10f9107be1948a868087104c02183fc815723148d24003800602aa03fc00300fd021e0018086827f000c09f40db8006036a0f6c0032a1107a600183ae83cf000c1154007800e0ea20e5c0030395057e001815e8287000c00381428093000c0244171800605c2030c00300c1013e001804e83c3001c48b41278006049a0edc003070d0526001814883b3000c5cf41d7800657d20e7c00303d107360018270838f000c28141c580060ad20e1c0031ff5070600388d6837f000c76841b380065a3a0d5c003158506a60018b448343000c403419d80061a520cdc003174906660038cc2832b001c7664193800e3ec20bbc00302ed06460018cc8831f001c7c6418d800e2bda0c3c0031ca506160038c648307000c5eb418180062a820bfc003269105ee0038d2882df001c5ba416b80062d220b3c007146d05960038ad682bb000c929415780062e9a0a9c003173105460038aac829f000c5d8414d8006594a0a3c00317c5050600194ba8127000c04940e9800603a209dc00309e104c6001824a8117000c045412f80062f1a094c0031781048e0018bba823b000c5dc4119800e187208bc003176904560018bd8821f000c5f8410b80062eba06cc0031739009e0018bbc803f000c5e4401980062f6a00bc00317dd00360018bca800f007c001c00d0032000c00382492a5604bcb9b80170ff6036459b400d801a009c00a400d801a45d400c82931af9006676a8018816b45d486282a1200900660038003025e275c60b89d71a7a275c00c8d3f0216326405a80270006353c2c58823022a043c6428d370b8634ea08ac9d7004e341c0858c99079a0f84ba092ff1a85043e411936b03c1042e0038b12820700548bf40fdacc6291206bc0a309ae04aa061c00329c502e602b805081671bec028409188664e2cb15407fa6ca0e5a03ac4d700b3030c03f8057000202e4809858b00ea34ac5ec8e49016631842e880791c9e2064a13805880eb20b49ba80c30dee02e403a8091177a329c6c98a9b152e0ddc1d38d72812301d406180570172404c2c58001012233a45d487d71032509c2748ce2812301d405c809117d605bc1d38bd48123015c0618075017602e40488001017a07b4639807913e502ee05c8baf193234f40f68d0680eb)))) (q (q (ReplayFast.packedGroup 6 0x34440d88da882771dac2c78188827358ec4a2897110ea250c466879507b2322c139930f066e05643a483f506c104ae095815b26ad04ce36d88b512f61cbc099870482574be44a28875048202540b08272825303c474e410f821e0fd49aa412781e20472087c1292f4503c600380f0820746843c391a681e73cf48cd40f1804603c405b86a700a103c62e682ed13fa16bc736810281bf049c0df40b79d1a02dc06f80f0816f3a4c70480b7072631e205bce091d26014408784df016e376406d82672d8a31e205bce93016e037e2c580de816f014436d876d081e208c08784df04822d2c5a3890d016e26c46ff894712861994333898d0bae1e343438727255903c6087805109be3a4c486894f11ca250c974824101e64b4405b8e4f0cc619a46a1949f1bb203c4095832681e7043c0288e9301e606c463c40f3821e014426f8e93121a25244bb894325d2350c07980f1064e04cc20c40f39bb2527c07941338cc604ae13382ae822f047408b84df1ab504a63fd81508037006c0a94127803628aa014c01b0051014600d805081b7006c06d4125803605ca091c01b1a7d048600d83ce823b006c6ca41118036076a080c01b304d03f600d824681f3006c0e140f7803630fa07ac01b139503be00d911081bb006c4fc40d9803605da06bc01b030d034600d8902819b006c3f840cb80365dca05dc01b028d02ce00d882e8163006c6e340a58036310a051c01b1bcd026e00d8dba80eb006c6f1407380362b4a030c01b15a1016e00d8de880af3cb486340538f72464a01ec13f007a015c029805b0956411a02dc49d00023b2405240578036327c15b8d3f01ba12a437d8022807b006c24e8001007a4342029c4a90045013e078823910d500f625480b3004500ee00d86808067006c09d402f8036013a015c01b0409008e015900f00460184015900f239e00bc8d28033033a46b2019c02b201e473c01791a50292474c01991d721a612ac824803b01b2460a019d1cf005e00cc8d2402f8056403c011802f23ae00f429191c90e72052c0239621041d00f600d9183005e475c869802b201e00f431b8fe1052a0b04894403da1a6474c71b9642805f14bc869802b201e2fd4a18402b807a460c01580711826008c1e59533005d00f6038802b056e304c6a04033aa66008a015d1830056469420a90d2805707e4011c02b239e4234011900f2306068c86982a1006600f48e982b7142602ec44891ad119636e442e8369073a106c076403d8046403c150908d0346598c8eb8cf50e6a14b4029805b239255048d64033a1a6403c89484350b960bb407e87c48057008c846900f230600ac8d28b6f21a500ae01591ad004642348079183034602c48e982a7056e305a015d08d0046403c8c181a30066016c86995af05422bbc2f985ef0c3e1f1457391a50a9a21148e488330a9611742b395b90ce5008e846808d0046473c01591d300ae06748d68647230600f48694057a11a008c8e791a5011a0a4c96d90d280570a4c0a490d325b64692011c023029200aa011c08d052642348e990d3007e568409f8022809b0da43d0403d807e1e24a35402fa1a6441c8d2402b804623cc44a908d21a6598c8eb8bf503f5008e8d2908d2522598c8eb401b804600ac00d81210265008e015801b0536008c0689757007a01ca011c0570056006c099829b293a032c026802f05da492c68595632d3203d200dc04d00ae00bc04d82ed02da492c01183ad0cae01d472a828f09c6006c09382e880470134065802f24922c140158057193e008ca6c4075813600bc02680cd00ae00ac1768d4f249636c499280750961026e04d9757007a015c04d97570056035c0518c9f09ae047204dc02b00ae03dc04d83a101dd026e02b80f716ee04040ae81df013503de02b802b1a9e162c088882d085e03dc0e2815d0436616c3bd96ef01f1044602b802b007a03be6838c9f01af033467040cb80ae023406583c50ca6195cb31804d00ae00bc159829b2eae0c5ca4e8357070237c2065c0a3009a015c24e848b01ae14840f585530ac2040409c80ef05da032c64f949d0221032e02b8071114a032a06bc057139e035cbab85af0f9d035e02b910101ad0476a4e812a81f340147f3900b05963be2077c05704d501ce099829b088601cc0268057021640dc24e80ee81a3015c68340c98caa0f12026c02b009901fe86990c30f72435202cc1a902d604741e98122809b013403f813300ae2294064882d2eae03dc0e2985b0881013603f813300b2195c026852122ea0eb41e290c11df2015c01782ed136e353c2aa875880b3028c26b807f0266015c02c80c910ba153c310407f809a015c250844f0002028c07c820905360602026c125094a284406885af0266028c32b8057009a0aa41e2807e824b449c3884111805e1bdc0d781111df20794321411195d643aa077c1110001032e65080728137377c8004073a2ea400424e8001011a01cc0a491810df602e204bc149027d01ce2549182806300c4039885080ef1b6c078841104825b0400c89b11bfe3c440438943129e01cc03b92e9260e1cbc34580970196026c077836c819721043e98f0301962272077c0f1036e06d417d40b79e165b043f7878e812b4be44a2897110ea250c466894f09be2064206986d191606dc7ea87952f8202dc3df872b04aa07c43e980ef0129) (q (ReplayFast.packedGroup 6 0x34c18a813113c100261aa83570011011600d8019193e30549e1404181e2560c018403f86f60542018c01b0169002601f803101e245d483f81a3001100fe07895828063006c802400998520fd420180088037025c01880f100365f5c13b80f117ea5fea019d4310046469c2038b0c8063006c061806500be018cbeb8047000e3ef4154803100661484003814d05da279c04b83ad02260f24404981b160500c65fa801b018600640038fbd05521484a18806500be018c0238001017607a401884d30ffa45d4bd187a0806305340ce804901821254089401fab9a5b2cbc1401b803604fc00f801b17ea00c407880f90032279cb6580988063007c018801b01e2001c01180f908ce03c43d98bf500360e8c447896b000e43bc3588685029a0b9c2458d268063007c07880f900e209dc0e5401f80360684003831707d65e5cbdb81050622006c5fa80190322053409f89e713b202cc00f80a1006209e40f78763142239b43608283156e015457f4031800e5edc188831707d6053403180f11ece0bac786878b0b5a14849008f34803f0c444ec864106c616a4380828506f602ba00dc19100362fd400c82ab003e03c4077827701e204ac13683b50b5a3d1479c8128803f2fd400c812b003603bc0c882ab2daa3d1426380f1171616b41da401b97ea006407882ab0256198c127966306ca00c400d84d7000a00cca68800d003e00e413b811d0c320444001817d00ed00e61e28653075a0534019812502260114c0d401f806618dc0688227091603da00dd663006218dc5fa80190556000401c8f45098e007c06f80c10a2a089c00d401f803e000201cc0012cc600c406c801f8176007c000403197ea03c40959175034a4e3200fc36501e206441e280cb01f219540c783f50211006606b80390062010460b814f0072006401880d701e2048c69e810b016e32645328a692c7604e400f8d208073042c0788d0700320fec01d80311a8252740298d3c803300c400c8d3d0246042c26f812c803303c451280191a1900c62e88039007e27f460b8d410b3e5704018403f982e35041cc89fd006100e660b8c9d0b9a35140b1803913fa01f201cd1010291007e49583e50aea0032007c4df305a252c099400d9ba6003401c803f003e003c02d8c451b9220ac98097a3197217346ae8dcf017a038a02dc00f0072016c04d8c3b0806167c2e8917f196238cc6e78163028d003e2e88039003e17346e7800f014631146e48cb902c620acbd180a71ab9003e2e682bf1b9e174401c803f003e207c02d80b1013632c461d833d02c6078c108800f1b6e067c086840d2cd100e620d8061188a00e42e88cb900e60cf40f18dbd21320172039c03f135d01862e8803f01062ffc00f803f00c2173415f40618106052c05297e313460f4461b81e3187101762e68dce807f007c01f8d1309be02e2006c00d016d016e00689fd188e00fc689805d003e00344fe805b09be001c0638db5007e0214689405d93fa00340788d5e801b003400f4019800e3ef2006c00d1aa2006201cc0f11ab9006600c82bf0b9e003200cc0191b92028c006803f1a26268c23b833d07a60f746de8d5d067e345c2ed83490381006601f8d130172023c039809b09be023c0398c3b2cfa250c4668947124e167c55f800d048220643d9803f05da10040d68daf0b9e373c6e0982f0072199c33286a10df2039c00c81590a7614e45e8805d1b6e221c030833f21ad0176221840d106e01743c0809107750066200800701ce0c5415c82ed157e2b040ea835d0bb6172419b8db714ee00641d84073801a01cc100409b81e2355a047cd51001b00346594085820a039408740738816137c12088190b321d3c4df843108ee00e4c1789430f021edc37c85d6801b00fc68980b9001a617c6df4061a5f2250c49c8947125e37244a584df048220643d98dcf1b82166401c982f0f6e1be40478daf2dc607446e1813b1b8900363d98007010a01cc1fa800d26aa573403084df085901ce05f806127a230845428a831aaa0f64074406180c201cc052809b0b3e0bba042c03f1a260f8c1d38079010a02fe05193d11ab90216078811701fa308203cc3a707c6001cbd1830f020a1fe43fe8e31043208741e38345005e0f24ac59479055900fe149803e80eb0f24017403f807e30f46898079003d00fe0a9808507ea00fa006c0a3001a32e46de8deb0482137c09c403f82a601d4003808d017e00fc7f140bf810a0234beb900b057e31042a48c2a807f3f9c01180f1007e02fca158893018a401203ac0751a2607246f2415381e23562042c01f0062344c61e808d0109052e0788c20829345fc0a3d7d720f5050e6348c0d1922179462e412f8632567a004c363066e0d9c2d283eb001104ae31c81490201045621f8c2881fb0bcc6a94053816e0144029866901f9014e79b8053305d03760448c2f184a4a9c2f64087986a050c0974031806234ac08a807918c100c604680dd0076403200cc20d037606f40438031003103a60db881709be04aa053c823017a137c00740a181661ed2049c9511b25012e6a881710f9e10ac0258d5101d2029c050800701261ff4252889f028e48f42704147828e15246a884a502e2012c07480a1014e0a4c3fe814b0a42001c04981a706fa30ac616414b8942000444f80ba828f35440ec41218c0604820a1c11d1b5a) (ReplayFast.packedGroup 6 0x160018007000a1f8c7a3800902560004009829305da56049aa81510f4100162018003800a02dc0038003000200242b080f48013073c000400580020d6c002800900620004beb8041079a0a4c1aa83f5006e00cc39587870016033400b8052801700c40198787003600f402380450c8e14bc2db400980020d6c018801d00025f5c0208355006e0ab4019836b038e1e1c1bf8e06800b00141ad8000800b00c4000800503fa5f5c02094ab02b20d541f583f52532085401982b90f0e041c14186c118222bfa002c00106aa0fd4019806d0f41000614982ed003e04ac1d68005001200a4b3183650c6e033400080c92b0202ac02b803f008a007400d862b06ae4f9c1879355021223a40bd8833112e1e84aef8f9500aa04bc00840098012001400f829302560d9c1858b7d0ad200fc0228531006600c400080230a6a112c47488f5001a00d409a81a3001500360668499003a00448ad809f0966598400d400994ea001400f812b052600240158b7d007e01140108033006a00040d18846801303341b383eb025600fc022801d006600c494888e9112e00241b9804b0035002618884b1025e0032002c4a5003e0014014801f000a00ac18b810508020fac201802d006600c40208787001100b600f800502560a4c016803f008a00cc018801b01f600d2016c005003e04042ff82ad005604ac176806f0ada459c2348e1b01fd001600f800506ca03240668038800b0414026802d003e04ac002402d803e598c1b3810507d600b4026c01f019a04ac149803f008a0074019803100364a4447488970097013453d402d875a00b41b980650096022a02cc033008e00fc018803d0f0a011429883b8803f0adc0198047007e0a4c09f81a103220534022853109f604143d085db003e0274018878b06ae00dc09e8ef308e6010200bc051002e3934034818a8033275c00c4057807e010401b88e70089015618c80788007000c03f400d81b60032029c0ed001900b6016800c809f5994006404b86323f32024d49f0019011e00190d0808b000c86240418006433a01fc00320c900de00190be806b000c7f3403380064302018c00321a9008e00190b48043000c80f401d8006429a00dc003218d004600190c88013000c4e98363066e050a001c01b0006327c09580408007006400d82b7055a195c0018009078a0d7a004c01b056e04ac008803106b603c4004829300360352008c0032fae03aa004c0070046006c15b803300060d7c010831901e200dc00480310022075c0224011806a0a4cc068893109600240088037007e222c47a801b055a03c41499107004e616c7e284b30002122c00e403f81e200d4149803e8043006c15b8037001200cc00d82ad0526441c01a980d1122232c449884b01e200fc0108046803b03cc81d40118022006c001835f00520072022c293220e00d4c06888b114618b46469581228e3fbc241401180220c1401b82ed001200d4149980d1126212c0224047991a560408180ac808b006c15680350526000c10a803f991a56042808056802310041fa803100360ab4009831100220ca47a781310289004618883eb2b3e003415c803705da002401a8293301a224c425888b11ea441c81d828d234256042808011233500debeb80308067006c01440318036000c01b836280232d5c79e4003800604ac01e400982560072001c041003200c4001800900360ab413e827900660d6439d863706ca0464008948b2f06074c58a81288067001c018800906ce00cc012800300360ab413d80f116fa097c44988f1007e28d40e08141030a2a8c8229579234100fe001801b055a09e400481210a1500ce004800300360ab413d804f036500c600c801d80360ada008c3470232220416e8cc728b9000e0018009003600740188d4f2fae0042018c01b0032327c60a935b1f790076001801d006205e4beb801b056e0ab432b80f10526001c019829100ce01ac2ef8aa3300100ce001800926420074018812702f20d64beb801b0ba203c40069871154646448bf805902d22f4a018c01b056e013c7de401d8036002407883672cc6045400d82b700120d9c1b28637055a195c00180e1003a01241df830e803b0dec1bc81510326033c16c400381e2002400d8003008a00641b3829b00625f5c14585911a95004602283668007002400d82b7055a195c0018637162a006c0018359056e598c15686570e7618dc08c836501e20024019829104ae004400e825b1aee0452019c0f10526006c001835900860974447896b056e0ab432b873b0c6e0464342966306ca0cdc19f8033194e008c21f862d184e30942f286b08067006c0018359055a1cec01f400380120d9c00d82b7055a03c40198007008e562c029804b0005014e21587fd0852087403a8104808f00241b397d70066001cc31801b055a00341d3827f036603c413b8047232100ce004836700360adc156865700a60a441548521009e0a4c07880090065014e004836700360ab415b800d04fe013c0d9812701e201ec08f82770306003c5e9404f803600aa001c663001a0cdc02983e9009e0ae4331811d00061b6c98392e912e604746cc80f9120d013e4e29159023a329c00186db285a35ac6d38c2f1b4206e4027405381de142a024c29102360074bc14047823a006c0cd8169062500fe1bc82810012006c0b28ee7007e))) (q (ReplayFast.packedGroup 3 0xa005c0f100a2005400b8019001603a400d40318e9200c2013c0f1004e0144078804f001e001a013c02700690006000858c806f000406e40338002021a018c001012500be0008088805b000407c402b8002329a014c00104ed009e000815c804700046b04021800236a200fc0011add00760008dac803700046194019800235ea00bc001156500560008aae80270004546401180022a22006c0011869002e0008da68013000401340078002364a002c03300020052001d7d705260162000c00100760062000c00100265f5c001800700120eb400280cb078a18dc1ad8f470192194c32b830f005e02a427a81670101) (q (ReplayFast.packedGroup 2 0xa40204001800a03c41f183f700560fe42c5803101e2000c01d808d0001000e00280f100a2205c00a858b07c65f5c1b1833707ee00ac0168037079a002c0178003056e198c09580ef0d5e010c79c80070046004c00881370129000e00297d703223ce40778002802b16b42c58f450ef6065c013808d019a) (ReplayFast.packedGroup 1 0xf100120004012800280030144078800507f2000401084df1046003400e80330b3e031c0078049003d0006000800381e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37626 : (runProg 6 (evenMask 217) (s37626,get4 s37626 0) p37626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h92 h100 h102 h110 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3252 127),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u1 Z3 1)⟩,⟨Z718,(R Z4070 u76 76),(R Z7681 u92 92),Z718⟩,⟨(R u90 Z1543 90),(R Z4908 u76 76),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2526 113),(R (R Z5611 u36 36) u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3462,(R (R Z7086 u24 24) u88 88),(R Z166 u36 36)⟩,⟨Z952,Z4250,Z952,Z952⟩,⟨(R u102 Z1901 102),(R (R Z5045 u76 76) u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R (R Z5779 u36 36) u100 100) u112 112),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z3661,(R Z7275 u82 82),(R u79 Z341 79)⟩,⟨Z1096,Z4484,Z1096,Z1096⟩,⟨Z2099,Z5195,Z2099,Z2099⟩,⟨(R Z2882 u24 24),(R Z6103 u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z513 15),Z3843,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u15 Z513 15)⟩,⟨(R Z1389 u92 92),Z4708,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2236,Z5365,Z2236,Z2236⟩,⟨Z3080,(R Z6470 u92 92),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3271 63),(R (R Z6905 u82 82) u92 92),(R u65 Z27 65)⟩,⟨(R u79 Z747 79),(R (R Z4116 u76 76) u124 124),Z7766,(R u79 Z747 79)⟩,⟨Z1629,(R Z4937 u76 76),Z1629,Z1629⟩,⟨(R u49 Z2542 49),Z5662,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3510,Z7157,(R u65 Z221 65)⟩,⟨Z984,Z4290,Z984,Z984⟩,⟨(R u102 Z1963 102),(R Z5071 u124 124),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2755,(R Z5857 u112 112),Z2755,Z2755⟩⟩,⟨⟨Z386,Z3704,(R (R Z7311 u24 24) u88 88),Z386⟩,⟨(R Z1150 u24 24),(R Z4538 u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2136,(R (R Z5248 u36 36) u100 100),Z2136,Z2136⟩,⟨(R Z2911 u88 88),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z574,Z3878,(R (R Z7526 u24 24) u88 88),Z574⟩,⟨(R Z1420 u26 26),(R (R Z4747 u76 76) u112 112),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2263 u36 36),(R Z5408 u112 112),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3152 127),Z6550,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R (R Z6952 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u15 Z767 15),Z4160,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4962 u76 76) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2593 u82 82),(R (R Z5709 u36 36) u100 100),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R Z270 u38 38),Z3572,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R Z270 u38 38)⟩,⟨Z1031,Z4327,Z1031,Z1031⟩,⟨Z2004,Z5122,Z2004,Z2004⟩,⟨Z2790,Z5978,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z421 1),Z3756,(R (R Z7398 u24 24) u88 88),(R u1 Z421 1)⟩,⟨(R u90 Z1264 90),(R (R Z4580 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2165,(R (R (R Z5275 u36 36) u100 100) u124 124),Z2165,Z2165⟩,⟨(R u113 Z2955 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z645 79),(R Z3966 u124 124),(R (R Z7550 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1491,(R Z4795 u112 112),Z1491,Z1491⟩,⟨Z2347,Z5457,Z2347,Z2347⟩,⟨(R Z3201 u46 46),Z6623,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3399,Z7017,(R u65 Z116 65)⟩,⟨Z887,Z4210,Z887,Z887⟩,⟨Z1808,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2636 113),(R (R Z5762 u36 36) u100 100),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z290,Z3617,(R (R Z7237 u82 82) u92 92),Z290⟩,⟨Z1069,Z4428,Z1069,Z1069⟩,⟨(R (R Z2051 u36 36) u38 38),Z5147,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),(R (R Z6047 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z470,Z3795,Z7469,Z470⟩,⟨(R (R u90 Z1337 90) u92 92),Z4652,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u110 Z2181 110),Z5340,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u90 Z3010 90),(R (R Z6373 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z696 u46 46),Z4024,(R Z7651 u92 92),(R Z696 u46 46)⟩,⟨Z1520,Z4858,Z1520,Z1520⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5497 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3223 110),(R Z6731 u82 82),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3257 127),(R (R Z6799 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z730 15),(R Z4078 u76 76),Z7716,(R u15 Z730 15)⟩,⟨Z1550,(R (R Z4917 u76 76) u112 112),Z1550,Z1550⟩,⟨(R u113 Z2530 113),(R (R Z5616 u36 36) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3467,(R (R Z7090 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z964,Z4261,Z964,Z964⟩,⟨(R u102 Z1951 102),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2706 49),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z349,Z3670,(R Z7284 u82 82),Z349⟩,⟨Z1112,(R Z4498 u112 112),Z1112,Z1112⟩,⟨Z2109,Z5200,Z2109,Z2109⟩,⟨Z2886,(R Z6122 u92 92),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z524 15),Z3854,(R (R Z7513 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1399,(R Z4718 u112 112),Z1399,Z1399⟩,⟨Z2241,Z5372,Z2241,Z2241⟩,⟨Z3091,Z6495,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3292 127),(R Z6912 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z752 79),Z4124,Z7786,(R u79 Z752 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R (R Z4942 u36 36) u76 76) u100 100),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2546 49),(R (R Z5669 u36 36) u100 100),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3527,(R (R Z7176 u82 82) u92 92),(R u65 Z232 65)⟩,⟨(R Z995 u24 24),(R Z4298 u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5080,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨Z2771,(R Z5870 u112 112),Z2771,Z2771⟩⟩,⟨⟨Z397,Z3715,(R (R Z7318 u24 24) u88 88),Z397⟩,⟨Z1167,Z4550,Z1167,Z1167⟩,⟨Z2144,Z5257,Z2144,Z2144⟩,⟨(R u49 Z2920 49),(R Z6195 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z585,Z3882,(R (R Z7532 u24 24) u88 88),Z585⟩,⟨Z1465,(R (R Z4758 u36 36) u100 100),Z1465,Z1465⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R Z5414 u112 112),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨(R u127 Z3163 127),Z6563,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3355,(R (R Z6957 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z792 79),Z4172,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z4979 u76 76),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),(R (R (R Z5713 u36 36) u100 100) u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z275,Z3582,(R (R (R Z7207 u24 24) u82 82) u88 88),Z275⟩,⟨Z1046,Z4344,Z1046,Z1046⟩,⟨Z2016,Z5127,Z2016,Z2016⟩,⟨Z2794,Z5998,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z440 65),Z3761,(R (R Z7402 u24 24) u88 88),(R u65 Z440 65)⟩,⟨(R u90 Z1271 90),(R (R Z4586 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u110 Z2169 110),(R Z5307 u112 112),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z2965,Z6323,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z656 79),Z3982,(R (R Z7555 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1497,(R (R Z4803 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z5462 u124 124),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u110 Z3209 110),Z6647,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3420,(R Z7043 u82 82),(R u65 Z127 65)⟩,⟨Z922,(R (R Z4215 u36 36) u100 100),Z922,Z922⟩,⟨(R Z1814 u100 100),(R (R Z5010 u76 76) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,(R (R (R Z5766 u36 36) u100 100) u124 124),Z2665,Z2665⟩⟩,⟨⟨Z294,Z3632,(R Z7251 u82 82),Z294⟩,⟨Z1074,Z4450,Z1074,Z1074⟩,⟨(R u102 Z2059 102),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2841 127),Z6066,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3811,(R (R Z7490 u24 24) u88 88),(R Z483 u26 26)⟩,⟨Z1341,Z4676,Z1341,Z1341⟩,⟨Z2191,Z5345,Z2191,Z2191⟩,⟨(R u63 Z3023 63),(R (R Z6382 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z705,(R Z4034 u112 112),(R Z7660 u92 92),Z705⟩,⟨Z1530,(R (R Z4863 u36 36) u100 100),Z1530,Z1530⟩,⟨(R Z2477 u46 46),Z5507,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3235 63),(R (R Z6752 u82 82) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3263 127),(R (R Z6805 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z735 15),(R Z4092 u76 76),Z7747,(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4921 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z5648 u112 112) u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3493,Z7101,(R (R Z192 u76 76) u100 100)⟩,⟨Z969,Z4266,Z969,Z969⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z5056 u76 76) u124 124),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u113 Z2731 113),(R (R Z5787 u36 36) u100 100),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z366,Z3688,(R Z7291 u82 82),Z366⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4506 u124 124),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2121,Z5207,Z2121,Z2121⟩,⟨Z2897,Z6135,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z551 79),Z3863,(R (R Z7517 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1403,Z4728,Z1403,Z1403⟩,⟨Z2246,(R (R Z5377 u36 36) u100 100),Z2246,Z2246⟩,⟨Z3124,Z6527,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,Z6935,(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z4138,Z7822,(R u15 Z759 15)⟩,⟨Z1659,(R Z4949 u76 76),Z1659,Z1659⟩,⟨(R u49 Z2550 49),Z5699,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3538,(R Z7183 u82 82),(R u65 Z239 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4306 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1973 102),Z5091,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2778 u38 38),Z5954,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z403 u88 88),Z3721,Z7343,(R Z403 u88 88)⟩,⟨(R Z1177 u88 88),(R (R Z4564 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2151,Z5265,Z2151,Z2151⟩,⟨(R u49 Z2929 49),(R Z6207 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z591,Z3902,(R (R Z7540 u24 24) u88 88),Z591⟩,⟨Z1473,(R Z4780 u112 112),Z1473,Z1473⟩,⟨Z2295,Z5436,Z2295,Z2295⟩,⟨Z3175,Z6579,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3375,(R Z6975 u92 92),(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4180,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1756 102),(R (R Z4987 u76 76) u112 112),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2621 113),(R Z5730 u124 124),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3593,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u102 Z282 102)⟩,⟨Z1052,Z4357,Z1052,Z1052⟩,⟨Z2027,Z5135,Z2027,Z2027⟩,⟨(R u102 Z2798 102),Z6007,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3765,(R (R Z7408 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1280,Z4628,Z1280,Z1280⟩,⟨(R u110 Z2173 110),Z5311,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z2986,(R (R Z6350 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z660 79),Z4000,(R (R Z7560 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1503,(R Z4836 u124 124),Z1503,Z1503⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R Z5467 u36 36) u100 100),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3214,Z6670,Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z141,Z3439,(R Z7047 u82 82),Z141⟩,⟨Z937,Z4230,Z937,Z937⟩,⟨Z1885,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1885,Z1885⟩,⟨(R Z2672 u36 36),(R (R (R Z5770 u36 36) u100 100) u112 112),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u15 Z308 15),Z3639,(R Z7256 u82 82),(R u15 Z308 15)⟩,⟨Z1082,(R Z4462 u124 124),Z1082,Z1082⟩,⟨(R (R Z2081 u100 100) u112 112),Z5169,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z2850 127),Z6074,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z492,Z3823,(R (R Z7496 u24 24) u88 88),Z492⟩,⟨Z1357,(R Z4686 u124 124),Z1357,Z1357⟩,⟨Z2217,Z5352,Z2217,Z2217⟩,⟨(R u63 Z3036 63),(R (R Z6394 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u110 Z710 110),Z4048,(R Z7667 u92 92),(R u110 Z710 110)⟩,⟨Z1535,(R (R Z4867 u36 36) u100 100),Z1535,Z1535⟩,⟨(R u49 Z2510 49),Z5591,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),(R Z6759 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3267 63),(R (R Z6887 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z742 79),(R (R Z4106 u76 76) u112 112),Z7754,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4930 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z5658,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3500,Z7132,(R u1 Z201 1)⟩,⟨Z974,(R (R Z4274 u36 36) u100 100),Z974,Z974⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z5063 u36 36) u100 100),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u113 Z2744 113),(R Z5834 u112 112),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3696,Z7305,(R Z378 u24 24)⟩,⟨Z1129,(R (R Z4514 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2131,(R (R Z5237 u36 36) u100 100),Z2131,Z2131⟩,⟨(R Z2907 u88 88),Z6159,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z562 u76 76),Z3873,(R (R Z7522 u24 24) u88 88),(R Z562 u76 76)⟩,⟨Z1413,(R Z4738 u76 76),Z1413,Z1413⟩,⟨Z2254,(R (R Z5381 u36 36) u100 100),Z2254,Z2254⟩,⟨(R u63 Z3137 63),Z6542,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3323,(R (R Z6948 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z4146,Z7852,(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4954 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),(R Z5704 u112 112),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z250,Z3553,(R Z7195 u82 82),Z250⟩,⟨Z1023,Z4312,Z1023,Z1023⟩,⟨Z1983,(R Z5100 u124 124),Z1983,Z1983⟩,⟨Z2783,(R Z5962 u82 82),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z408 1),Z3733,Z7375,(R u1 Z408 1)⟩,⟨(R Z1256 u26 26),(R (R (R Z4576 u36 36) u100 100) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2159 u46 46),(R (R Z5271 u36 36) u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u113 Z2946 113),(R Z6223 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3931,(R (R Z7545 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1481,Z4787,Z1481,Z1481⟩,⟨(R Z2319 u46 46),Z5447,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3195,Z6603,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3393,Z6987,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4190,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1787 u36 36),(R (R Z4998 u76 76) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2632 113),(R (R Z5748 u112 112) u124 124),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3613,(R (R Z7229 u82 82) u92 92),(R u102 Z286 102)⟩,⟨Z1059,Z4368,Z1059,Z1059⟩,⟨Z2038,Z5140,Z2038,Z2038⟩,⟨(R u63 Z2814 63),Z6026,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z459,Z3774,Z7437,Z459⟩,⟨(R u90 Z1324 90),Z4640,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2177,(R (R Z5317 u36 36) u100 100),Z2177,Z2177⟩,⟨(R Z2991 u26 26),(R (R Z6362 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z692,(R (R Z4010 u36 36) u100 100),Z7596,Z692⟩,⟨Z1510,(R (R Z4849 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5472 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u110 Z3219 110),(R Z6714 u82 82),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩⟩,⟨⟨⟨Z158,Z3455,Z7081,Z158⟩,⟨Z948,Z4242,Z948,Z948⟩,⟨(R Z1894 u38 38),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R (R Z5775 u36 36) u100 100) u112 112),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),Z3645,(R Z7267 u82 82),(R u79 Z331 79)⟩,⟨Z1086,Z4470,Z1086,Z1086⟩,⟨Z2087,(R Z5189 u112 112),Z2087,Z2087⟩,⟨Z2860,Z6094,Z2860,Z2860⟩⟩,⟨⟨(R u90 Z504 90),Z3830,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u90 Z504 90)⟩,⟨Z1381,(R Z4696 u112 112),Z1381,Z1381⟩,⟨Z2229,Z5360,Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z6402 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z714,(R Z4056 u76 76),(R Z7673 u92 92),Z714⟩,⟨(R u90 Z1539 90),(R (R Z4899 u112 112) u124 124),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2515 49),(R (R Z5598 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3253 127),(R (R Z6795 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z726 15),(R Z4072 u76 76),(R Z7687 u92 92),(R u15 Z726 15)⟩,⟨(R u90 Z1544 90),(R Z4909 u76 76),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2527 113),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3463,(R (R Z7087 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z960,Z4253,Z960,Z960⟩,⟨(R u102 Z1905 102),(R (R Z5049 u76 76) u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z5780 u36 36) u100 100),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z3663,(R Z7276 u82 82),(R u79 Z343 79)⟩,⟨(R Z1100 u24 24),Z4490,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2104,Z5196,Z2104,Z2104⟩,⟨(R Z2883 u24 24),(R (R Z6114 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z517 15),Z3847,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u15 Z517 15)⟩,⟨(R Z1390 u92 92),(R Z4712 u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2237,(R Z5369 u112 112),Z2237,Z2237⟩,⟨Z3085,(R Z6486 u92 92),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3272 63),(R Z6906 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z748 79),(R Z4118 u76 76),Z7767,(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),(R Z4939 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2543 49),(R (R Z5665 u36 36) u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3517,Z7158,(R u65 Z225 65)⟩,⟨Z985,Z4292,Z985,Z985⟩,⟨(R u110 (R u102 Z1964 102) 110),Z5072,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨Z2762,(R (R Z5858 u112 112) u124 124),Z2762,Z2762⟩⟩,⟨⟨Z390,Z3706,(R (R Z7313 u24 24) u88 88),Z390⟩,⟨(R Z1151 u24 24),Z4542,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2138,(R Z5254 u112 112),Z2138,Z2138⟩,⟨Z2912,(R Z6182 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z579,Z3879,(R (R Z7528 u24 24) u88 88),Z579⟩,⟨Z1447,(R (R Z4749 u76 76) u124 124),Z1447,Z1447⟩,⟨(R Z2264 u36 36),(R Z5410 u124 124),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3153 127),Z6551,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,(R (R Z6953 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u15 Z768 15),Z4164,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1712,(R Z4963 u76 76),Z1712,Z1712⟩,⟨Z2594,(R (R Z5710 u36 36) u100 100),Z2594,Z2594⟩⟩,⟨⟨(R Z271 u38 38),Z3575,(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z271 u38 38)⟩,⟨Z1032,(R (R Z4330 u36 36) u100 100),Z1032,Z1032⟩,⟨Z2009,Z5124,Z2009,Z2009⟩,⟨(R u102 Z2791 102),(R Z5982 u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3758,(R (R (R Z7399 u24 24) u88 88) u92 92),(R u1 Z426 1)⟩,⟨(R u90 Z1265 90),(R (R (R Z4582 u36 36) u100 100) u124 124),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2166,(R (R Z5276 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u113 Z2956 113),(R Z6302 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z646 79),(R Z3976 u76 76),(R (R Z7551 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1494,Z4796,Z1494,Z1494⟩,⟨(R u110 (R u102 Z2379 102) 110),Z5458,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R Z3202 u46 46),Z6631,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3412,Z7021,(R u65 Z117 65)⟩,⟨(R Z888 u26 26),Z4212,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1809,(R Z5004 u76 76),Z1809,Z1809⟩,⟨Z2647,(R (R Z5763 u36 36) u100 100),Z2647,Z2647⟩⟩,⟨⟨(R u102 Z291 102),Z3618,(R Z7241 u82 82),(R u102 Z291 102)⟩,⟨Z1070,(R (R Z4432 u36 36) u100 100),Z1070,Z1070⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5149 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),(R Z6054 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z472,Z3799,Z7472,Z472⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z4656,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2182,Z5341,Z2182,Z2182⟩,⟨(R u90 Z3011 90),(R (R Z6374 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z697 u46 46),Z4028,(R Z7652 u92 92),(R Z697 u46 46)⟩,⟨(R u90 Z1527 90),(R (R Z4860 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5503 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3225,(R (R Z6734 u24 24) u88 88),Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3259 127),(R (R Z6801 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z731 15),(R Z4080 u76 76),Z7736,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4918 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R Z5630 u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3488,(R (R Z7092 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z965,Z4262,Z965,Z965⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R Z5053 u76 76) u112 112),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u49 Z2707 49),(R (R (R (R Z5784 u36 36) u100 100) u112 112) u124 124),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z353,Z3680,(R Z7285 u82 82),Z353⟩,⟨Z1122,(R Z4500 u112 112),Z1122,Z1122⟩,⟨Z2110,Z5202,Z2110,Z2110⟩,⟨Z2888,(R Z6123 u92 92),Z2888,Z2888⟩⟩,⟨⟨(R u15 Z531 15),Z3858,(R (R Z7514 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1400,(R Z4720 u112 112),Z1400,Z1400⟩,⟨Z2242,(R (R Z5374 u36 36) u100 100),Z2242,Z2242⟩,⟨Z3092,Z6503,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3294 127),(R (R Z6918 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z754 79),Z4126,Z7797,(R u79 Z754 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z4944 u76 76),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2547 49),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3528,(R Z7177 u82 82),(R u65 Z233 65)⟩,⟨Z1006,Z4302,Z1006,Z1006⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z5084 u112 112),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R Z2774 u38 38),(R (R Z5871 u112 112) u124 124),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z400 u88 88),Z3716,(R Z7335 u92 92),(R Z400 u88 88)⟩,⟨Z1168,(R (R Z4558 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2145,(R (R Z5258 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u49 Z2921 49),(R Z6198 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z587,Z3883,(R (R Z7534 u24 24) u88 88),Z587⟩,⟨Z1468,Z4768,Z1468,Z1468⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z5415 u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3164 127),Z6566,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,(R (R Z6958 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4174 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1736 u36 36),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2609 49),(R (R Z5714 u36 36) u100 100),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z276,Z3585,(R (R (R Z7208 u24 24) u82 82) u88 88),Z276⟩,⟨Z1048,Z4348,Z1048,Z1048⟩,⟨Z2022,(R (R Z5128 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u102 Z2795 102),Z5999,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3762,(R (R Z7403 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1273,(R (R Z4587 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2170,(R (R Z5308 u112 112) u124 124),Z2170,Z2170⟩,⟨Z2966,Z6330,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z657 79),Z3986,(R (R Z7556 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1499,(R Z4811 u124 124),Z1499,Z1499⟩,⟨(R u110 Z2384 110),Z5463,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u110 Z3211 110),Z6655,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3430,(R Z7044 u82 82),(R u65 Z128 65)⟩,⟨Z925,(R (R Z4216 u36 36) u100 100),Z925,Z925⟩,⟨(R Z1815 u100 100),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2669,(R (R Z5767 u36 36) u100 100),Z2669,Z2669⟩⟩,⟨⟨Z300,Z3633,(R Z7252 u82 82),Z300⟩,⟨Z1075,Z4452,Z1075,Z1075⟩,⟨(R u102 Z2060 102),(R (R Z5154 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2846 127),Z6067,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3813,(R (R Z7491 u24 24) u88 88),(R Z484 u26 26)⟩,⟨Z1343,(R Z4678 u112 112),Z1343,Z1343⟩,⟨Z2193,(R Z5348 u112 112),Z2193,Z2193⟩,⟨(R u63 Z3024 63),(R (R Z6384 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u110 Z707 110),Z4040,(R Z7661 u92 92),(R u110 Z707 110)⟩,⟨(R u90 Z1531 90),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2478 u46 46),(R Z5508 u124 124),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3238 63),(R Z6753 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3264,(R Z6818 u92 92),(R u65 Z20 65)⟩,⟨(R u15 Z737 15),(R Z4098 u76 76),Z7749,(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4925 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),Z5651,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3495,Z7106,(R (R Z193 u76 76) u100 100)⟩,⟨Z970,Z4268,Z970,Z970⟩,⟨(R u102 Z1956 102),Z5060,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2732 113),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3689,(R Z7292 u82 82),(R Z374 u24 24)⟩,⟨(R Z1126 u88 88),(R Z4508 u124 124),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2122,(R (R Z5212 u36 36) u100 100),Z2122,Z2122⟩,⟨Z2899,Z6139,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z555 79),Z3864,(R (R Z7519 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1404,(R Z4732 u124 124),Z1404,Z1404⟩,⟨Z2248,(R (R (R Z5378 u36 36) u100 100) u112 112),Z2248,Z2248⟩,⟨(R u63 Z3127 63),Z6534,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,Z6941,(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4140,Z7826,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4950 u76 76) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),(R Z5700 u124 124),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z244,Z3540,(R Z7186 u82 82),Z244⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4307 u124 124),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z1977,(R (R Z5092 u36 36) u100 100),Z1977,Z1977⟩,⟨(R Z2779 u38 38),Z5955,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z404 u88 88),Z3722,Z7345,(R Z404 u88 88)⟩,⟨(R Z1179 u88 88),(R (R Z4568 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2152,Z5267,Z2152,Z2152⟩,⟨(R u49 Z2932 49),(R Z6210 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z618,Z3907,(R (R Z7541 u24 24) u88 88),Z618⟩,⟨Z1478,(R Z4782 u124 124),Z1478,Z1478⟩,⟨Z2312,(R Z5441 u124 124),Z2312,Z2312⟩,⟨Z3177,Z6591,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z88,Z3378,(R Z6976 u92 92),Z88⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4184 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1762 u100 100),(R Z4991 u76 76),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2622 113),(R Z5736 u124 124),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3594,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u102 Z283 102)⟩,⟨Z1053,Z4359,Z1053,Z1053⟩,⟨Z2028,(R Z5136 u124 124),Z2028,Z2028⟩,⟨(R u102 Z2799 102),Z6010,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3769,(R (R Z7409 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1287,Z4632,Z1287,Z1287⟩,⟨(R u110 Z2174 110),Z5314,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R Z2988 u26 26),(R (R (R Z6354 u24 24) u88 88) u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z669,Z4002,(R (R Z7564 u24 24) u88 88),Z669⟩,⟨Z1504,Z4838,Z1504,Z1504⟩,⟨(R (R u110 Z2397 110) u112 112),(R (R (R Z5469 u36 36) u100 100) u112 112),(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,⟨(R u110 Z3215 110),Z6683,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨Z146,Z3451,(R Z7048 u82 82),Z146⟩,⟨Z940,Z4234,Z940,Z940⟩,⟨Z1886,(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),Z1886,Z1886⟩,⟨(R Z2673 u36 36),(R (R Z5771 u36 36) u100 100),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3641,(R Z7257 u82 82),(R u15 Z309 15)⟩,⟨Z1083,(R Z4464 u124 124),Z1083,Z1083⟩,⟨Z2083,(R Z5179 u112 112),Z2083,Z2083⟩,⟨(R u127 Z2852 127),Z6078,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u90 Z495 90),Z3826,(R (R (R Z7501 u24 24) u88 88) u92 92),(R u90 Z495 90)⟩,⟨Z1364,(R Z4688 u124 124),Z1364,Z1364⟩,⟨Z2219,(R (R Z5353 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u127 Z3056 127),(R (R Z6395 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z711,(R Z4050 u76 76),(R Z7668 u92 92),Z711⟩,⟨Z1536,(R Z4890 u112 112),Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z5593,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3244 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3268 63),Z6891,(R u65 Z24 65)⟩,⟨(R u79 Z743 79),(R (R Z4108 u76 76) u112 112),Z7758,(R u79 Z743 79)⟩,⟨Z1606,(R (R Z4933 u76 76) u112 112),Z1606,Z1606⟩,⟨(R u113 Z2539 113),(R Z5659 u112 112),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3501,Z7134,(R u1 Z211 1)⟩,⟨Z978,(R (R Z4275 u36 36) u100 100),Z978,Z978⟩,⟨(R u102 Z1960 102),Z5065,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2745 113),Z5836,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3697,(R (R Z7307 u24 24) u88 88),(R Z379 u24 24)⟩,⟨Z1141,(R (R Z4516 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2133,(R Z5243 u112 112),Z2133,Z2133⟩,⟨(R Z2908 u88 88),Z6163,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z567,Z3874,(R (R Z7523 u24 24) u88 88),Z567⟩,⟨Z1414,(R Z4740 u76 76),Z1414,Z1414⟩,⟨Z2255,Z5394,Z2255,Z2255⟩,⟨(R u63 Z3139 63),Z6543,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3324,(R (R Z6949 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u15 Z764 15),(R (R Z4150 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4955 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),(R Z5705 u124 124),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z258,Z3559,(R Z7197 u82 82),Z258⟩,⟨Z1025,Z4320,Z1025,Z1025⟩,⟨Z1989,Z5101,Z1989,Z1989⟩,⟨(R u102 Z2787 102),(R Z5963 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3735,Z7378,(R u1 Z411 1)⟩,⟨(R Z1259 u26 26),(R (R Z4577 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2162 u46 46),(R (R Z5272 u36 36) u100 100),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u113 Z2947 113),(R Z6227 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3942,(R (R Z7546 u24 24) u88 88),(R u15 Z630 15)⟩,⟨Z1482,Z4788,Z1482,Z1482⟩,⟨(R u110 Z2326 110),Z5451,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R Z3198 u46 46),Z6607,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3394,Z6990,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4202,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1788 u36 36),(R Z4999 u76 76),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2633 113),(R Z5749 u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z287,Z3614,(R (R Z7230 u82 82) u92 92),Z287⟩,⟨Z1063,Z4422,Z1063,Z1063⟩,⟨Z2039,(R Z5144 u112 112),Z2039,Z2039⟩,⟨(R u63 Z2815 63),(R Z6035 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z460,Z3791,Z7439,Z460⟩,⟨(R u90 Z1333 90),(R Z4644 u124 124),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2178,(R Z5323 u112 112),Z2178,Z2178⟩,⟨(R u90 Z2998 90),(R (R Z6363 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4012 u36 36) u100 100),Z7622,(R Z693 u46 46)⟩,⟨Z1514,Z4852,Z1514,Z1514⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5487,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u110 Z3220 110),Z6716,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨Z162,Z3456,(R (R (R Z7083 u24 24) u88 88) u92 92),Z162⟩,⟨Z949,Z4244,Z949,Z949⟩,⟨(R Z1896 u38 38),(R (R Z5034 u76 76) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2695 u124 124),(R (R Z5776 u36 36) u100 100),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u79 Z334 79),Z3647,(R Z7271 u82 82),(R u79 Z334 79)⟩,⟨Z1093,(R (R Z4474 u36 36) u100 100),Z1093,Z1093⟩,⟨Z2089,(R Z5190 u124 124),Z2089,Z2089⟩,⟨Z2871,Z6095,Z2871,Z2871⟩⟩,⟨⟨(R u90 Z505 90),Z3831,(R (R (R Z7505 u24 24) u88 88) u92 92),(R u90 Z505 90)⟩,⟨Z1382,Z4700,Z1382,Z1382⟩,⟨Z2230,(R Z5361 u124 124),Z2230,Z2230⟩,⟨(R u127 Z3063 127),Z6439,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4058 u76 76),(R Z7676 u92 92),(R u110 Z715 110)⟩,⟨Z1540,(R Z4900 u112 112),Z1540,Z1540⟩,⟨(R u49 Z2518 49),Z5600,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z6782,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3254 127),(R (R Z6796 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z727 15),(R Z4074 u76 76),Z7690,(R u15 Z727 15)⟩,⟨(R u90 Z1545 90),(R Z4910 u76 76),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2528 113),(R (R Z5614 u36 36) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z173,Z3464,(R (R Z7088 u24 24) u88 88),Z173⟩,⟨Z961,Z4255,Z961,Z961⟩,⟨(R u102 Z1906 102),(R Z5050 u76 76),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2700,(R (R (R Z5781 u36 36) u100 100) u124 124),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),Z3665,(R Z7277 u82 82),(R u79 Z344 79)⟩,⟨Z1110,Z4492,Z1110,Z1110⟩,⟨Z2105,Z5197,Z2105,Z2105⟩,⟨(R Z2884 u24 24),(R (R Z6115 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z518 15),Z3848,(R (R (R Z7511 u24 24) u88 88) u92 92),(R u15 Z518 15)⟩,⟨(R Z1392 u92 92),(R (R Z4714 u112 112) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2238,Z5370,Z2238,Z2238⟩,⟨Z3086,(R Z6490 u92 92),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3273 63),(R Z6907 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z749 79),(R Z4120 u76 76),Z7768,(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),(R Z4940 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2544 49),(R (R Z5667 u36 36) u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3521,Z7162,(R u65 Z226 65)⟩,⟨Z986,Z4294,Z986,Z986⟩,⟨(R u110 (R u102 Z1965 102) 110),Z5075,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨Z2764,(R Z5859 u112 112),Z2764,Z2764⟩⟩,⟨⟨Z392,Z3708,(R (R Z7315 u24 24) u88 88),Z392⟩,⟨(R Z1153 u24 24),(R Z4546 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2139,Z5255,Z2139,Z2139⟩,⟨(R u49 Z2914 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z580,Z3880,(R (R Z7529 u24 24) u88 88),Z580⟩,⟨Z1452,Z4752,Z1452,Z1452⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z5412 u112 112),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨(R u127 Z3154 127),Z6559,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,(R (R Z6954 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z786 79),Z4168,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z4964 u76 76) u124 124),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2595 49),(R (R Z5711 u36 36) u100 100),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3578,(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z272 u38 38)⟩,⟨Z1037,(R (R Z4332 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2010,(R Z5125 u124 124),Z2010,Z2010⟩,⟨Z2792,Z5990,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R (R Z7400 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R u90 Z1267 90),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u110 Z2167 110),(R Z5294 u112 112),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u113 Z2958 113),Z6310,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z647 79),Z3978,(R (R Z7552 u24 24) u88 88),(R u79 Z647 79)⟩,⟨Z1495,(R Z4797 u124 124),Z1495,Z1495⟩,⟨(R u110 Z2381 110),Z5459,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R Z3203 u46 46),Z6635,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,(R (R (R Z7039 u24 24) u82 82) u88 88),(R u65 Z118 65)⟩,⟨(R Z889 u26 26),(R (R Z4213 u36 36) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1812 u100 100),(R Z5007 u76 76),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2652,(R (R (R Z5764 u36 36) u100 100) u112 112),Z2652,Z2652⟩⟩,⟨⟨(R u102 Z292 102),Z3619,(R Z7243 u82 82),(R u102 Z292 102)⟩,⟨Z1071,Z4440,Z1071,Z1071⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5150 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),Z6062,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3800,Z7478,(R Z480 u26 26)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4660 u112 112),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2186,(R (R Z5342 u36 36) u100 100),Z2186,Z2186⟩,⟨(R Z3012 u124 124),(R (R Z6375 u24 24) u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z702,Z4030,(R Z7653 u92 92),Z702⟩,⟨Z1528,(R (R Z4861 u36 36) u100 100),Z1528,Z1528⟩,⟨(R Z2475 u46 46),(R (R Z5504 u112 112) u124 124),(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u63 Z3232 63),Z6738,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3260 127),(R (R Z6803 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z732 15),(R (R (R Z4082 u36 36) u76 76) u100 100),Z7740,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4919 u76 76) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z5646,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3489,(R (R Z7093 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z966,Z4263,Z966,Z966⟩,⟨(R u102 Z1953 102),(R (R Z5054 u76 76) u124 124),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u49 Z2719 49),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z354,Z3684,(R Z7286 u82 82),Z354⟩,⟨(R (R Z1123 u82 82) u88 88),Z4502,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2112,(R Z5204 u112 112),Z2112,Z2112⟩,⟨Z2891,Z6130,Z2891,Z2891⟩⟩,⟨⟨Z536,Z3860,(R (R Z7515 u24 24) u88 88),Z536⟩,⟨Z1401,(R Z4724 u124 124),Z1401,Z1401⟩,⟨Z2243,(R (R Z5375 u36 36) u100 100),Z2243,Z2243⟩,⟨Z3094,Z6507,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3299 127),(R Z6920 u92 92),(R u65 Z34 65)⟩,⟨(R u79 Z757 79),Z4128,Z7798,(R u79 Z757 79)⟩,⟨(R Z1656 u88 88),(R Z4946 u76 76),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2548 49),(R (R Z5671 u36 36) u100 100),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3531,(R Z7180 u82 82),(R u65 Z237 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4304,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u102 Z1969 102),Z5085,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2776 u38 38),(R Z5872 u124 124),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z401,Z3718,(R Z7336 u92 92),Z401⟩,⟨Z1171,(R (R Z4560 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2146,Z5261,Z2146,Z2146⟩,⟨(R u49 Z2926 49),(R Z6199 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z588,Z3885,(R (R Z7537 u24 24) u88 88),Z588⟩,⟨Z1470,Z4773,Z1470,Z1470⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R Z5417 u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u127 Z3165 127),Z6571,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,(R Z6972 u92 92),(R u65 Z68 65)⟩,⟨Z811,(R Z4176 u112 112),Z811,Z811⟩,⟨(R Z1737 u38 38),(R Z4983 u76 76),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2610 49),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3589,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u102 Z277 102)⟩,⟨Z1049,Z4352,Z1049,Z1049⟩,⟨Z2024,Z5130,Z2024,Z2024⟩,⟨(R u102 Z2796 102),Z6002,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,(R (R Z7404 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1274,(R (R Z4588 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2171,(R Z5309 u112 112),Z2171,Z2171⟩,⟨Z2976,Z6339,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z658 79),Z3988,(R (R Z7558 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1500,Z4827,Z1500,Z1500⟩,⟨(R u110 (R u102 Z2391 102) 110),(R (R Z5465 u36 36) u100 100),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨Z3212,Z6667,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3434,(R Z7045 u82 82),(R u65 Z129 65)⟩,⟨Z926,Z4224,Z926,Z926⟩,⟨Z1817,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1817,Z1817⟩,⟨(R Z2670 u36 36),(R (R Z5768 u36 36) u100 100),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u15 Z302 15),Z3635,(R Z7254 u82 82),(R u15 Z302 15)⟩,⟨Z1076,(R Z4456 u112 112),Z1076,Z1076⟩,⟨Z2066,(R (R (R Z5155 u36 36) u100 100) u124 124),Z2066,Z2066⟩,⟨(R u127 Z2847 127),Z6070,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3816,(R (R Z7494 u24 24) u88 88),(R Z485 u26 26)⟩,⟨Z1355,(R Z4680 u112 112),Z1355,Z1355⟩,⟨Z2212,(R Z5350 u124 124),Z2212,Z2212⟩,⟨(R u63 Z3025 63),(R (R Z6390 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z708,(R Z4044 u124 124),(R Z7662 u92 92),Z708⟩,⟨(R u90 Z1532 90),(R (R Z4865 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2479,Z5587,Z2479,Z2479⟩,⟨(R u63 Z3239 63),(R Z6754 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3265 63),Z6866,(R u65 Z21 65)⟩,⟨(R u15 Z739 15),(R Z4100 u76 76),Z7752,(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4926 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),(R (R Z5653 u36 36) u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z194,Z3496,Z7128,Z194⟩,⟨Z972,Z4270,Z972,Z972⟩,⟨(R u102 Z1957 102),Z5061,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2733 113),(R Z5819 u112 112),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3690,(R (R Z7293 u24 24) u88 88),(R Z376 u24 24)⟩,⟨(R Z1127 u82 82),Z4510,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2125,Z5235,Z2125,Z2125⟩,⟨Z2902,Z6143,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z556 79),Z3866,(R (R Z7520 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1411,(R Z4734 u76 76),Z1411,Z1411⟩,⟨Z2249,(R (R Z5379 u36 36) u100 100),Z2249,Z2249⟩,⟨(R u63 Z3128 63),Z6538,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3320,Z6944,(R u1 Z38 1)⟩,⟨(R u15 Z761 15),Z4142,Z7832,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4951 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),(R Z5702 u112 112),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z247,Z3542,(R (R (R Z7188 u24 24) u82 82) u88 88),Z247⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4308 u124 124),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z1978,Z5094,Z1978,Z1978⟩,⟨Z2781,Z5958,Z2781,Z2781⟩⟩,⟨⟨(R Z405 u88 88),Z3726,Z7351,(R Z405 u88 88)⟩,⟨(R Z1180 u88 88),(R (R Z4572 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2156,(R (R Z5269 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u113 Z2940 113),(R Z6211 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3911,(R (R Z7543 u24 24) u88 88),(R u15 Z619 15)⟩,⟨Z1479,Z4784,Z1479,Z1479⟩,⟨Z2313,Z5442,Z2313,Z2313⟩,⟨Z3182,Z6595,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3380,(R Z6977 u92 92),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4186,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R Z5739 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z284,Z3595,(R (R (R Z7214 u24 24) u82 82) u88 88),Z284⟩,⟨Z1057,Z4360,Z1057,Z1057⟩,⟨Z2029,Z5137,Z2029,Z2029⟩,⟨Z2801,Z6022,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z452 65),Z3771,(R (R Z7410 u24 24) u88 88),(R u65 Z452 65)⟩,⟨(R u90 Z1320 90),(R Z4634 u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u110 Z2175 110),Z5315,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R Z2989 u26 26),(R (R Z6358 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z671,Z4004,(R (R Z7565 u24 24) u88 88),Z671⟩,⟨Z1508,(R (R Z4839 u36 36) u100 100),Z1508,Z1508⟩,⟨Z2401,(R (R Z5470 u36 36) u100 100),Z2401,Z2401⟩,⟨(R u110 Z3217 110),Z6703,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨Z147,Z3452,(R Z7052 u82 82),Z147⟩,⟨Z941,(R Z4238 u112 112),Z941,Z941⟩,⟨(R Z1892 u38 38),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2680,(R (R (R Z5772 u36 36) u100 100) u124 124),Z2680,Z2680⟩⟩,⟨⟨(R u15 Z320 15),Z3642,(R Z7258 u82 82),(R u15 Z320 15)⟩,⟨Z1084,Z4466,Z1084,Z1084⟩,⟨Z2084,(R Z5187 u112 112),Z2084,Z2084⟩,⟨Z2855,Z6079,Z2855,Z2855⟩⟩,⟨⟨(R u90 Z502 90),Z3827,(R (R (R Z7502 u24 24) u88 88) u92 92),(R u90 Z502 90)⟩,⟨Z1366,Z4692,Z1366,Z1366⟩,⟨Z2223,Z5355,Z2223,Z2223⟩,⟨(R u127 Z3057 127),(R (R Z6398 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4052 u76 76),(R Z7671 u92 92),(R u110 Z712 110)⟩,⟨(R u90 Z1537 90),(R Z4892 u124 124),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2512 49),(R Z5596 u124 124),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3245 63),Z6768,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3269 63),Z6894,(R u65 Z25 65)⟩,⟨(R u79 Z744 79),(R Z4112 u76 76),Z7760,(R u79 Z744 79)⟩,⟨(R Z1627 u24 24),(R Z4934 u76 76),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2540 113),Z5660,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3505,Z7144,(R u1 Z212 1)⟩,⟨Z979,(R (R Z4276 u36 36) u100 100),Z979,Z979⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z5069 u112 112),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨Z2750,(R Z5839 u112 112),Z2750,Z2750⟩⟩,⟨⟨Z380,Z3701,(R (R (R Z7308 u24 24) u88 88) u92 92),Z380⟩,⟨Z1142,Z4522,Z1142,Z1142⟩,⟨Z2134,Z5244,Z2134,Z2134⟩,⟨(R Z2909 u88 88),Z6166,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z569,Z3875,(R (R Z7524 u24 24) u88 88),Z569⟩,⟨(R Z1415 u26 26),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2258,(R Z5404 u112 112),Z2258,Z2258⟩,⟨(R u63 Z3140 63),Z6546,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,(R (R Z6950 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),(R (R Z4152 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),Z5706,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z261,Z3560,(R Z7200 u82 82),Z261⟩,⟨Z1026,Z4324,Z1026,Z1026⟩,⟨Z2001,Z5116,Z2001,Z2001⟩,⟨Z2788,Z5970,Z2788,Z2788⟩⟩,⟨⟨(R u1 Z414 1),Z3739,Z7380,(R u1 Z414 1)⟩,⟨(R Z1260 u26 26),(R (R Z4578 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u110 Z2163 110),(R (R (R Z5273 u36 36) u100 100) u112 112),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u113 Z2952 113),(R Z6230 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z632 15),Z3950,(R (R Z7547 u24 24) u88 88),(R u15 Z632 15)⟩,⟨Z1483,(R (R Z4789 u36 36) u100 100),Z1483,Z1483⟩,⟨(R u110 Z2327 110),(R Z5452 u124 124),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3199,Z6611,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,Z6998,(R u1 Z104 1)⟩,⟨(R Z885 u26 26),Z4206,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1789 u36 36),(R (R Z5000 u76 76) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2634 113),(R Z5752 u124 124),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3615,(R (R Z7233 u82 82) u92 92),(R u102 Z288 102)⟩,⟨Z1064,Z4424,Z1064,Z1064⟩,⟨Z2040,Z5145,Z2040,Z2040⟩,⟨(R u63 Z2821 63),Z6042,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z463,Z3793,Z7442,Z463⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z4646,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u110 Z2179 110),(R Z5325 u124 124),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u90 Z3001 90),(R (R Z6366 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z694 u46 46),Z4018,(R Z7646 u92 92),(R Z694 u46 46)⟩,⟨Z1515,(R Z4855 u112 112),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5492 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3221,(R (R Z6717 u24 24) u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3458,(R (R Z7084 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z950,(R Z4246 u124 124),Z950,Z950⟩,⟨(R u102 Z1899 102),(R (R Z5040 u76 76) u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2696 u100 100),(R (R (R Z5777 u36 36) u100 100) u124 124),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3649,(R Z7272 u82 82),(R u79 Z335 79)⟩,⟨Z1094,(R (R Z4476 u36 36) u100 100),Z1094,Z1094⟩,⟨Z2095,Z5191,Z2095,Z2095⟩,⟨Z2880,Z6098,Z2880,Z2880⟩⟩,⟨⟨(R Z507 u76 76),Z3832,(R (R (R Z7506 u24 24) u88 88) u92 92),(R Z507 u76 76)⟩,⟨Z1387,(R Z4704 u124 124),Z1387,Z1387⟩,⟨Z2231,Z5362,Z2231,Z2231⟩,⟨(R Z3068 u124 124),Z6443,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4060 u76 76),(R Z7677 u92 92),(R u110 Z716 110)⟩,⟨Z1541,(R Z4905 u76 76),Z1541,Z1541⟩,⟨(R u49 Z2524 49),Z5603,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),Z6783,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3256 127),(R (R Z6798 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z728 15),(R Z4076 u76 76),Z7704,(R u15 Z728 15)⟩,⟨Z1546,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1546,Z1546⟩,⟨(R u113 Z2529 113),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z179,Z3465,(R (R Z7089 u24 24) u88 88),Z179⟩,⟨Z963,Z4256,Z963,Z963⟩,⟨Z1923,(R (R Z5051 u76 76) u112 112),Z1923,Z1923⟩,⟨(R u49 Z2705 49),(R (R Z5782 u36 36) u100 100),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3668,(R Z7282 u82 82),(R u79 Z346 79)⟩,⟨Z1111,Z4496,Z1111,Z1111⟩,⟨Z2107,(R (R Z5198 u36 36) u100 100),Z2107,Z2107⟩,⟨(R Z2885 u24 24),Z6118,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z519 15),Z3849,(R (R Z7512 u24 24) u88 88),(R u15 Z519 15)⟩,⟨Z1393,(R (R Z4716 u112 112) u124 124),Z1393,Z1393⟩,⟨Z2240,(R Z5371 u124 124),Z2240,Z2240⟩,⟨Z3087,Z6494,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3274 63),(R Z6910 u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z751 79),Z4122,Z7777,(R u79 Z751 79)⟩,⟨Z1648,(R Z4941 u76 76),Z1648,Z1648⟩,⟨(R u49 Z2545 49),(R (R (R Z5668 u36 36) u100 100) u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3524,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z227 65)⟩,⟨Z990,Z4296,Z990,Z990⟩,⟨(R u102 Z1966 102),(R (R Z5078 u36 36) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2768,(R (R Z5869 u112 112) u124 124),Z2768,Z2768⟩⟩,⟨⟨Z394,Z3710,(R (R Z7317 u24 24) u88 88),Z394⟩,⟨(R Z1154 u24 24),(R Z4548 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2140,(R Z5256 u124 124),Z2140,Z2140⟩,⟨(R u49 Z2917 49),(R Z6194 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z581,Z3881,(R (R Z7530 u24 24) u88 88),Z581⟩,⟨Z1464,Z4757,Z1464,Z1464⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z5413 u112 112) u124 124),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3162 127),Z6562,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,(R (R Z6956 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z787 79),Z4170,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z4965 u76 76),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),(R (R Z5712 u36 36) u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3579,(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z273 u38 38)⟩,⟨Z1038,Z4340,Z1038,Z1038⟩,⟨Z2015,Z5126,Z2015,Z2015⟩,⟨(R u102 Z2793 102),Z5994,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z437 65),Z3760,(R (R Z7401 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1268 90),(R (R Z4585 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u110 Z2168 110),(R Z5296 u124 124),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z2961,Z6319,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z648 79),Z3980,(R (R Z7554 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1496,Z4798,Z1496,Z1496⟩,⟨(R u110 (R u102 Z2382 102) 110),Z5461,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨Z3208,Z6643,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3418,(R (R Z7041 u82 82) u92 92),(R u65 Z126 65)⟩,⟨Z917,(R (R Z4214 u36 36) u100 100),Z917,Z917⟩,⟨(R Z1813 u100 100),(R (R Z5008 u76 76) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2658,(R (R Z5765 u36 36) u100 100),Z2658,Z2658⟩⟩,⟨⟨(R u102 Z293 102),Z3620,(R Z7246 u82 82),(R u102 Z293 102)⟩,⟨Z1072,Z4444,Z1072,Z1072⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5151 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),Z6063,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z482 u26 26),Z3810,(R (R (R Z7489 u24 24) u88 88) u92 92),(R Z482 u26 26)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z4664,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2189,Z5344,Z2189,Z2189⟩,⟨Z3018,(R (R Z6378 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u110 Z704 110),Z4032,(R Z7658 u92 92),(R u110 Z704 110)⟩,⟨Z1529,(R (R Z4862 u36 36) u100 100),Z1529,Z1529⟩,⟨(R Z2476 u46 46),(R Z5506 u124 124),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u63 Z3234 63),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3261 127),(R (R Z6804 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z734 15),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7743,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4920 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R Z5647 u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3491,(R (R Z7094 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z967,Z4264,Z967,Z967⟩,⟨(R u102 Z1954 102),(R Z5055 u76 76),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2727 113),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z357,Z3686,(R Z7290 u82 82),Z357⟩,⟨(R (R Z1124 u82 82) u88 88),Z4504,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2113,(R Z5206 u124 124),Z2113,Z2113⟩,⟨Z2896,Z6131,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z550 79),Z3861,(R (R Z7516 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1402,Z4726,Z1402,Z1402⟩,⟨Z2245,(R (R Z5376 u36 36) u100 100),Z2245,Z2245⟩,⟨Z3096,Z6523,Z3096,Z3096⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3316 u112 112) u124 124),(R (R Z6932 u24 24) u88 88),Z35⟩,⟨Z758,Z4132,Z7807,Z758⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z4948 u76 76) u112 112),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2549 49),(R Z5694 u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3536,(R Z7181 u82 82),(R u65 Z238 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4305 u124 124),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z5086 u124 124),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R Z2777 u38 38),Z5943,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z402 u88 88),Z3719,(R Z7341 u92 92),(R Z402 u88 88)⟩,⟨(R Z1176 u88 88),(R (R Z4562 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2150,(R Z5264 u112 112),Z2150,Z2150⟩,⟨(R u49 Z2927 49),(R Z6203 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z590,Z3886,(R (R Z7539 u24 24) u88 88),Z590⟩,⟨Z1471,(R (R Z4774 u36 36) u100 100),Z1471,Z1471⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),Z5432,(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u127 Z3166 127),Z6575,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3372,(R Z6973 u92 92),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4178,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1755 102),(R Z4986 u76 76),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2619,(R (R Z5716 u36 36) u100 100),Z2619,Z2619⟩⟩,⟨⟨Z281,Z3591,(R (R (R Z7210 u24 24) u82 82) u88 88),Z281⟩,⟨Z1051,(R Z4356 u112 112),Z1051,Z1051⟩,⟨Z2025,(R Z5134 u112 112),Z2025,Z2025⟩,⟨Z2797,Z6006,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z447 65),Z3764,(R (R Z7406 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1277,Z4624,Z1277,Z1277⟩,⟨Z2172,(R Z5310 u124 124),Z2172,Z2172⟩,⟨Z2977,Z6343,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z659 79),Z3992,(R (R Z7559 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1502,(R (R Z4828 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u110 (R u102 Z2392 102) 110),(R (R Z5466 u36 36) u100 100),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u110 Z3213 110),Z6669,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3437,(R Z7046 u82 82),(R u65 Z130 65)⟩,⟨Z935,Z4228,Z935,Z935⟩,⟨Z1871,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1871,Z1871⟩,⟨(R Z2671 u36 36),(R (R Z5769 u36 36) u100 100),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u15 Z305 15),Z3637,(R Z7255 u82 82),(R u15 Z305 15)⟩,⟨Z1081,Z4460,Z1081,Z1081⟩,⟨(R u102 Z2072 102),(R (R Z5156 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2849 127),Z6071,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u90 Z491 90),Z3817,(R (R Z7495 u24 24) u88 88),(R u90 Z491 90)⟩,⟨Z1356,Z4684,Z1356,Z1356⟩,⟨Z2214,Z5351,Z2214,Z2214⟩,⟨(R u63 Z3031 63),(R (R Z6391 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z709,Z4046,(R Z7666 u92 92),Z709⟩,⟨(R u90 Z1533 90),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2509 49),(R (R Z5588 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),(R Z6757 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3266 63),(R Z6884 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z741 15),(R Z4104 u76 76),Z7753,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z5655,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3498,Z7131,(R u1 Z200 1)⟩,⟨Z973,(R (R Z4273 u36 36) u100 100),Z973,Z973⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5062,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u113 Z2739 113),(R (R Z5833 u112 112) u124 124),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3691,Z7296,(R Z377 u24 24)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4512,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2130,Z5236,Z2130,Z2130⟩,⟨Z2906,Z6150,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z557 79),Z3868,(R (R Z7521 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1412,(R Z4735 u76 76),Z1412,Z1412⟩,⟨Z2252,(R (R (R Z5380 u36 36) u100 100) u124 124),Z2252,Z2252⟩,⟨(R u63 Z3136 63),Z6539,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3321,(R (R (R Z6947 u24 24) u88 88) u92 92),(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z4144,Z7836,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4953 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z5703 u112 112) u124 124),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z249,Z3543,(R Z7191 u82 82),Z249⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4310,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z1980,Z5099,Z1980,Z1980⟩,⟨(R u102 Z2782 102),Z5959,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z406,Z3729,Z7360,Z406⟩,⟨Z1235,(R (R (R Z4574 u36 36) u100 100) u112 112),Z1235,Z1235⟩,⟨(R Z2158 u46 46),(R (R Z5270 u36 36) u100 100),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u113 Z2943 113),(R Z6215 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3914,(R (R Z7544 u24 24) u88 88),(R u15 Z621 15)⟩,⟨Z1480,Z4786,Z1480,Z1480⟩,⟨(R Z2318 u46 46),Z5443,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3186,Z6597,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3392,(R Z6981 u92 92),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4188,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),(R Z4997 u76 76),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2624 113),(R Z5747 u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z285,Z3596,(R Z7216 u82 82),Z285⟩,⟨Z1058,(R Z4364 u124 124),Z1058,Z1058⟩,⟨Z2030,(R (R Z5138 u36 36) u100 100),Z2030,Z2030⟩,⟨Z2806,Z6023,Z2806,Z2806⟩⟩,⟨⟨Z455,Z3773,(R Z7429 u92 92),Z455⟩,⟨(R u90 Z1321 90),(R Z4636 u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2176,Z5316,Z2176,Z2176⟩,⟨(R Z2990 u26 26),(R (R Z6359 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z688,Z4006,(R (R Z7566 u24 24) u88 88),Z688⟩,⟨Z1509,Z4848,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3218,Z6713,Z3218,Z3218⟩⟩⟩,⟨⟨⟨Z152,Z3454,(R (R Z7068 u24 24) u88 88),Z152⟩,⟨Z943,(R Z4240 u112 112),Z943,Z943⟩,⟨(R Z1893 u38 38),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2686,(R (R Z5773 u36 36) u100 100),Z2686,Z2686⟩⟩,⟨⟨(R u79 Z328 79),Z3644,(R Z7266 u82 82),(R u79 Z328 79)⟩,⟨Z1085,Z4468,Z1085,Z1085⟩,⟨Z2086,(R (R Z5188 u112 112) u124 124),Z2086,Z2086⟩,⟨Z2859,Z6091,Z2859,Z2859⟩⟩,⟨⟨Z503,Z3829,(R (R (R Z7503 u24 24) u88 88) u92 92),Z503⟩,⟨Z1367,(R Z4694 u112 112),Z1367,Z1367⟩,⟨Z2224,(R Z5359 u112 112),Z2224,Z2224⟩,⟨(R u127 Z3061 127),(R (R Z6399 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u110 Z713 110),(R Z4054 u76 76),(R Z7672 u92 92),(R u110 Z713 110)⟩,⟨(R u90 Z1538 90),(R Z4898 u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2514 49),Z5597,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),Z6772,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3270 63),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z745 79),(R (R Z4114 u76 76) u124 124),Z7761,(R u79 Z745 79)⟩,⟨(R Z1628 u24 24),(R Z4936 u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2541,(R Z5661 u124 124),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z213 1),Z3506,Z7153,(R u1 Z213 1)⟩,⟨Z980,Z4282,Z980,Z980⟩,⟨(R u102 Z1962 102),Z5070,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2753,(R Z5853 u112 112),Z2753,Z2753⟩⟩,⟨⟨Z383,Z3703,(R (R Z7309 u24 24) u88 88),Z383⟩,⟨Z1148,Z4534,Z1148,Z1148⟩,⟨Z2135,Z5247,Z2135,Z2135⟩,⟨(R Z2910 u88 88),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z573,Z3876,(R (R Z7525 u24 24) u88 88),Z573⟩,⟨(R Z1418 u26 26),(R Z4745 u76 76),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2261,(R Z5406 u124 124),Z2261,Z2261⟩,⟨(R u127 Z3151 127),Z6547,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,(R (R Z6951 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u15 Z766 15),Z4158,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4959 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R Z5707 u124 124),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3561,(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z269 u38 38)⟩,⟨Z1027,Z4325,Z1027,Z1027⟩,⟨Z2002,(R (R Z5117 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u102 Z2789 102),(R (R Z5974 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3741,Z7389,(R u1 Z415 1)⟩,⟨(R u90 Z1262 90),(R (R Z4579 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2164,(R (R Z5274 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u113 Z2953 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3954,(R (R Z7549 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1490,Z4793,Z1490,Z1490⟩,⟨(R u110 Z2328 110),(R (R Z5454 u36 36) u100 100),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R Z3200 u46 46),Z6619,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3397,Z7016,(R u65 Z115 65)⟩,⟨(R Z886 u26 26),Z4208,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1791,(R Z5001 u76 76),Z1791,Z1791⟩,⟨(R u113 Z2635 113),(R (R Z5761 u36 36) u100 100),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3616,(R (R Z7236 u82 82) u92 92),(R u102 Z289 102)⟩,⟨Z1065,Z4426,Z1065,Z1065⟩,⟨Z2050,(R Z5146 u124 124),Z2050,Z2050⟩,⟨(R u63 Z2824 63),(R (R Z6046 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z466,Z3794,Z7452,Z466⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z4648,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u110 Z2180 110),Z5326,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u90 Z3009 90),(R (R Z6371 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z695 u46 46),Z4020,(R Z7647 u92 92),(R Z695 u46 46)⟩,⟨Z1516,(R Z4857 u124 124),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5495 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 Z3222 110),Z6720,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3460,(R (R Z7085 u24 24) u88 88),(R Z165 u36 36)⟩,⟨Z951,(R Z4248 u124 124),Z951,Z951⟩,⟨(R u102 Z1900 102),(R (R Z5043 u76 76) u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z5778 u36 36) u100 100),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z3651,(R Z7273 u82 82),(R u79 Z340 79)⟩,⟨Z1095,Z4482,Z1095,Z1095⟩,⟨Z2096,(R Z5192 u124 124),Z2096,Z2096⟩,⟨(R Z2881 u24 24),(R Z6102 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z512,Z3842,(R (R (R Z7507 u24 24) u88 88) u92 92),Z512⟩,⟨(R Z1388 u92 92),Z4706,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2235,(R (R Z5363 u36 36) u100 100),Z2235,Z2235⟩,⟨Z3073,(R Z6454 u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u110 Z717 110),(R Z4064 u76 76),(R Z7680 u92 92),(R u110 Z717 110)⟩,⟨Z1542,(R Z4906 u76 76),Z1542,Z1542⟩,⟨(R u113 Z2525 113),(R (R Z5609 u36 36) u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37626 ok37626)
