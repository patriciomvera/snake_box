import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s34146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391851) (lf 134148203610148) (lf 57349)) (node (lf 1826959) (lf 9150539902853831098384) (lf 1826959) (lf 1826959)) (node (lf 12101532530700077006856) (lf 1004418174752014344) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7181262891) (lf 990907379560972370) (lf 7181262891) (lf 7181262891))) (node (node (lf 11342520453) (lf 864780749122306076) (lf 8560172046994641551398) (lf 11342520453)) (node (lf 31338833158153) (lf 7822239234749645635624) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 936853735786283028) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 891787497708126216) (lf 2039929) (lf 2039929))) (node (node (lf 936836693155233932) (lf 963877534855512118) (lf 1098993765584617520) (lf 936836693155233932)) (node (lf 16443138197) (lf 95665833705518) (lf 16443138197) (lf 16443138197)) (node (lf 16711950551) (lf 1044940128051331110) (lf 16711950551) (lf 16711950551)) (node (lf 3187075) (lf 846753699786522636) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 1008923975214694486) (lf 8560199085085080240196) (lf 6107389979)) (node (lf 1564735) (lf 1008923970718318664) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 120952655151160) (lf 1827035) (lf 1827035)) (node (lf 3375425) (lf 945837291111579668) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 3375485) (lf 936856480001851428) (lf 1204363)) (node (lf 12953329809) (lf 7822176177757792567324) (lf 12953329809) (lf 12953329809)) (node (lf 6241738821) (lf 1004393985764278284) (lf 6241738821) (lf 6241738821)) (node (lf 2105553) (lf 7231754255613330292744) (lf 2105553) (lf 2105553))) (node (node (lf 7453250302387237781643) (lf 783718705078321192) (lf 990885382684344362) (lf 7453250302387237781643)) (node (lf 32438747488267) (lf 8265006128515753967656) (lf 32438747488267) (lf 32438747488267)) (node (lf 8043744303020015894674) (lf 122607492284452) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255135803) (lf 7748515291257270468616) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 1008908582051905594) (lf 945863679390810168) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 7896134305132256542774) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 14965735472) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195157) (lf 7231970430594467725324) (lf 3195157) (lf 3195157))) (node (node (lf 51129237020685) (lf 7084252365015470014480) (lf 8560235114981610897478) (lf 51129237020685)) (node (lf 96718788228421268019740704) (lf 8265123246295321624660) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 876645) (lf 909834889686761540) (lf 876645) (lf 876645)) (node (lf 3457353) (lf 7674692292762348781588) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 878287698908119056) (lf 1044949469739221028) (lf 4630814725)) (node (lf 30239724216359) (lf 864776895194464284) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 936853735249412108) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 9002677715489687502856) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 1008913530189774888) (lf 114354578456624) (lf 5301739535)) (node (lf 25841409253391) (lf 8043735271623384268840) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832804051) (lf 115455096930340) (lf 14832804051) (lf 14832804051)) (node (lf 974959) (lf 9002956938666584981512) (lf 974959) (lf 974959))) (node (node (lf 10537312389) (lf 1008913531800387648) (lf 990907372917112888) (lf 10537312389)) (node (lf 33539064422427) (lf 8043744288718243676218) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869909) (lf 122610311200816) (lf 6241869909) (lf 6241869909)) (node (lf 3260709) (lf 8560199054298754662412) (lf 3260709) (lf 3260709))) (node (node (lf 121506572181645) (lf 783705504831881232) (lf 8560280156475442823248) (lf 121506572181645)) (node (lf 5704818693) (lf 12818571320) (lf 5704818693) (lf 5704818693)) (node (lf 7047258149) (lf 1098986069003329604) (lf 7047258149) (lf 7047258149)) (node (lf 3244369) (lf 8560199058696801173524) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208302727) (lf 963877532305375248) (lf 1044926379994775590) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 8265123215508996046876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436465225) (lf 860278798225293332) (lf 5436465225) (lf 5436465225)) (node (lf 136355885498580) (lf 7674593206973476683784) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 26940249612301) (lf 954870335063883822) (lf 1044942872669356080) (lf 26940249612301)) (node (lf 1369129474381381648) (lf 7084387489496965791790) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 134704470204565) (lf 860290894061338662) (lf 134704470204565) (lf 134704470204565)) (node (lf 1958079) (lf 76969035464716) (lf 1958079) (lf 1958079))) (node (node (lf 14429642899) (lf 13087244360) (lf 8117477222917199183932) (lf 14429642899)) (node (lf 1548349) (lf 9150539929242110165056) (lf 1548349) (lf 1548349)) (node (lf 123709890978005) (lf 990896933328093234) (lf 123709890978005) (lf 123709890978005)) (node (lf 3162419) (lf 909808493555646484) (lf 3162419) (lf 3162419))) (node (node (lf 188431) (lf 7822284257551779889168) (lf 188431) (lf 188431)) (node (lf 963883583311200390) (lf 105012487651336) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781927) (lf 936859785985917002) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 936839987327189028) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155655) (lf 3277173) (lf 111055640920100) (lf 155655)) (node (lf 4362346525) (lf 9150548910053085855760) (lf 4362346525) (lf 4362346525)) (node (lf 7181393995) (lf 1044940126038065160) (lf 7181393995) (lf 7181393995)) (node (lf 7449731119) (lf 1098993770618060882) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885787659) (lf 927848736091652124) (lf 8117504232420335550502) (lf 2885787659)) (node (lf 57728186064937) (lf 7084387486198430908456) (lf 57728186064937) (lf 57728186064937)) (node (lf 102157552558725185994768402) (lf 990873288258060308) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872496543863466164280) (lf 990866690986672136) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1543675923) (lf 1008913531129298998) (lf 7674728338052042227762) (lf 1543675923)) (node (lf 134153036513428) (lf 9150566940944269787182) (lf 134153036513428) (lf 134153036513428)) (node (lf 1843413) (lf 105014769418282) (lf 1843413) (lf 1843413)) (node (lf 3318163) (lf 990868890009862156) (lf 3318163) (lf 3318163))) (node (node (lf 14698127515) (lf 1008926174237950042) (lf 8560226106682844512324) (lf 14698127515)) (node (lf 516143) (lf 1117015860944044104) (lf 516143) (lf 516143)) (node (lf 12987084341976450695248) (lf 882808887433527356) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3522881) (lf 846758097833099284) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3473789) (lf 1098986069003108388) (lf 1597587)) (node (lf 319523) (lf 756690507627036700) (lf 319523) (lf 319523)) (node (lf 5436383245) (lf 860285394758287372) (lf 5436383245) (lf 5436383245)) (node (lf 7986913395) (lf 8117197971152999383048) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140957189) (lf 837761900606865448) (lf 9002920928561263624234) (lf 1140957189)) (node (lf 11745452171) (lf 954855485617012776) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 122608163455012) (lf 1744981) (lf 1744981)) (node (lf 138004951417018) (lf 7674737322161552801800) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 1220629) (lf 107214866972730) (lf 909835981346619448) (lf 1220629)) (node (lf 1107989974220161174) (lf 9150539923744552026166) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 120410684874907) (lf 107758515421232) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 7453367388276404027404) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736280084) (lf 702640715028725776) (lf 7748569370736682729546) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 9150566962934502342742) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 1004417079266902084) (lf 942183) (lf 942183)) (node (lf 3375437) (lf 9002857866071852417044) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000375941) (lf 878297594512916496) (lf 1098993765584617508) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 864776898684125212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405666967751) (lf 1004418175020449804) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 882780298319003656) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 107213659013160) (lf 134148203675696) (lf 9731956871)) (node (lf 855780147877691534) (lf 8265105207707556298792) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206611) (lf 122610311200804) (lf 134705007206611) (lf 134705007206611)) (node (lf 2105595) (lf 666609713080860684) (lf 2105595) (lf 2105595))) (node (node (lf 1745045) (lf 107215269625920) (lf 1098999263142838328) (lf 1745045)) (node (lf 94905178124558541550665754) (lf 927847081589669952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869853) (lf 105015306289202) (lf 6241869853) (lf 6241869853)) (node (lf 3211559) (lf 8560226075896518934540) (lf 3211559) (lf 3211559))) (node (node (lf 8117288054694580748428) (lf 7084369458605781860368) (lf 9003002015344788996178) (lf 8117288054694580748428)) (node (lf 116561454579844) (lf 127556167467103) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892455) (lf 936857586962661446) (lf 1892455) (lf 1892455)) (node (lf 3277139) (lf 8560226080294565445652) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208417415) (lf 1116982327450206224) (lf 891803990382542886) (lf 11208417415)) (node (lf 31338833174565) (lf 6862972514117985091624) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523123217) (lf 122605479002132) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147479) (lf 9002776794681489833992) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907356971112272592904) (lf 981891932828155950) (lf 1044943972181000240) (lf 82209907356971112272592904)) (node (lf 11289920813158002606098) (lf 837765196524503086) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12618104422856248672326) (lf 1004410480183771174) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8658067553) (lf 909804095509135372) (lf 8658067553) (lf 8658067553))) (node (node (lf 10134659209) (lf 1008919577168183374) (lf 8560280145480326545468) (lf 10134659209)) (node (lf 68723839311901) (lf 8265123235300205346880) (lf 68723839311901) (lf 68723839311901)) (node (lf 123160135155924) (lf 105015977410616) (lf 123160135155924) (lf 123160135155924)) (node (lf 3359031) (lf 1044916484390027284) (lf 3359031) (lf 3359031))) (node (node (lf 1319063) (lf 864770301614358544) (lf 1319063) (lf 1319063)) (node (lf 44535120453701) (lf 882810539452432392) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273269289) (lf 1004423676739420234) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440993) (lf 846770192460890148) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 127550328602660) (lf 1138821)) (node (lf 6510092321) (lf 9150593946049359642640) (lf 6510092321) (lf 6510092321)) (node (lf 120410416439435) (lf 1098953083654496264) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 1044957723861254236) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 963877533110681628) (lf 9003001991155533185062) (lf 9597722763)) (node (lf 128104447402121) (lf 8264979106917989695528) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410953392339) (lf 1098983322371915796) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130793) (lf 7453331357280361742344) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422773267) (lf 864793393975787578) (lf 882808885621522488) (lf 3422773267)) (node (lf 1499191) (lf 7822257256844736544822) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1004411579963850794) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 882782497342423052) (lf 3326217) (lf 3326217))) (node (node (lf 14698111115) (lf 119859854671962) (lf 9002956971651933814852) (lf 14698111115)) (node (lf 1564847) (lf 8043744299713359953998) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450596896) (lf 990896933999181884) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3260741) (lf 936830091722686484) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1098987168514752548) (lf 1409359877)) (node (lf 1400995) (lf 8264925057125391384604) (lf 1400995) (lf 1400995)) (node (lf 12249052440094292082700) (lf 882810539720867852) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8255332435) (lf 666607515399782408) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731940491) (lf 92369916067880) (lf 9003056036550084984874) (lf 9731940491)) (node (lf 1548459) (lf 1116985074618269736) (lf 1548459) (lf 1548459)) (node (lf 64327135158341) (lf 108864469516324) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672658288700) (lf 7748542312855034740744) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182981046450943836164) (lf 927847087293972544) (lf 1044943972181000248) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 8265123229802647207990) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 111057050353712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522845) (lf 9002893890470824935436) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 7084306408210998558736) (lf 8117513259410799607882) (lf 86322065875085)) (node (lf 680003) (lf 9150593986731289870426) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 990899676335603775) (lf 1892547) (lf 1892547)) (node (lf 3539277) (lf 8117450179329202356244) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2617319431) (lf 878304191582781456) (lf 765703199339659302) (lf 2617319431)) (node (lf 127005338443943) (lf 85770229055516) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813078204559) (lf 1044940126306500620) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 945830694041714696) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 878304193596047406) (lf 945859281344233520) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 981877086065737768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482325) (lf 134148203995172) (lf 16443482325) (lf 16443482325)) (node (lf 2105535) (lf 6936642381429482881036) (lf 2105535) (lf 2105535))) (node (node (lf 1237015) (lf 117658683621448) (lf 8117450201319434911804) (lf 1237015)) (node (lf 102816351084699) (lf 1008911876090298432) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 1004410480989077554) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195179) (lf 9002956940865608237068) (lf 3195179) (lf 3195179))) (node (node (lf 8117414157133615890572) (lf 9150404794865009737744) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 43435608825863) (lf 1004379691844468744) (lf 43435608825863) (lf 43435608825863)) (node (lf 6912794663) (lf 990900782491205702) (lf 6912794663) (lf 6912794663)) (node (lf 3359063) (lf 9002956945263654748180) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40134926016521) (lf 756694358065217564) (lf 7305757421183091310630) (lf 40134926016521)) (node (lf 26940786663433) (lf 7822203205952626606120) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510223377) (lf 882810540257738772) (lf 6510223377) (lf 6510223377)) (node (lf 16712130791) (lf 891787497708060680) (lf 16712130791) (lf 16712130791))) (node (node (lf 82209907429036952849055752) (lf 95668451377198) (lf 1044946171204288560) (lf 82209907429036952849055752)) (node (lf 16308953267) (lf 9150449847353957941294) (lf 16308953267) (lf 16308953267)) (node (lf 16577650899) (lf 1004413778718703654) (lf 16577650899) (lf 16577650899)) (node (lf 8657838145) (lf 1044912086343516172) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319061) (lf 113262784905294) (lf 7674737355146901635140) (lf 1319061)) (node (lf 12953559227) (lf 981897974504865864) (lf 12953559227) (lf 12953559227)) (node (lf 121510666338460) (lf 108864469516344) (lf 121510666338460) (lf 121510666338460)) (node (lf 3277113) (lf 7748380189865518874644) (lf 3277113) (lf 3277113))) (node (node (lf 1269911) (lf 981863889644355600) (lf 1269911) (lf 1269911)) (node (lf 44535120453641) (lf 1004411577682149384) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 1099000918181838922) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539297) (lf 103358119936036) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1044938474622779428) (lf 1138823)) (node (lf 15100813469) (lf 6715371533333206204444) (lf 15100813469) (lf 15100813469)) (node (lf 119860392116362) (lf 105012755988492) (lf 119860392116362) (lf 119860392116362)) (node (lf 1958097) (lf 1099005860212703327) (lf 1958097) (lf 1958097))) (node (node (lf 13624270987) (lf 1008913529384468508) (lf 882798990016774186) (lf 13624270987)) (node (lf 127554691580040) (lf 7600923341861002149928) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410953375891) (lf 105014769303588) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410315284712) (lf 9002857859474782650376) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12013707411) (lf 927848738104918074) (lf 1044938474622779448) (lf 12013707411)) (node (lf 30239992635415) (lf 864791192335286326) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 990885382885965866) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457297) (lf 945832893065134092) (lf 3457297) (lf 3457297))) (node (node (lf 15944730714125) (lf 136350381604984) (lf 8117477228414757322822) (lf 15944730714125)) (node (lf 70922862534705) (lf 8265123242996786741326) (lf 70922862534705) (lf 70922862534705)) (node (lf 17248821457) (lf 1098981670956818492) (lf 17248821457) (lf 17248821457)) (node (lf 3293511) (lf 1098959680723943444) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 89619861889040) (lf 1044946171204288548) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 7822239228152575868956) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535523139655) (lf 891789698409218060) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 7674512142180183867400) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246853) (lf 963877533915988008) (lf 103358120001584) (lf 10537246853)) (node (lf 1433647) (lf 8265069178910537269288) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 122609103093796) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056879) (lf 8560226073697495678984) (lf 1056879) (lf 1056879))) (node (node (lf 14295408787) (lf 963877535526600768) (lf 945870276460675128) (lf 14295408787)) (node (lf 1405189058732695592) (lf 8265006138411358617658) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 53332555817045) (lf 115461539381296) (lf 53332555817045) (lf 53332555817045)) (node (lf 3522847) (lf 9002902897670079692812) (lf 3522847) (lf 3522847))) (node (node (lf 88521223348365) (lf 9150341744470226436112) (lf 9003002010946742485066) (lf 88521223348365)) (node (lf 1728707) (lf 105013293342740) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 1044942878508122180) (lf 1597603) (lf 1597603)) (node (lf 3457359) (lf 8117459186528457113620) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764917767) (lf 107212047974416) (lf 882796790993518630) (lf 4764917767)) (node (lf 127005875298439) (lf 9150539909450900865052) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092566125297806) (lf 1098955282677751820) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936103172250566740) (lf 747672308155727880) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7600842263877932630150) (lf 107214061240366) (lf 909834881834975280) (lf 7600842263877932630150)) (node (lf 35737416572945) (lf 6863008546213539004462) (lf 35737416572945) (lf 35737416572945)) (node (lf 16443416725) (lf 860285396503117862) (lf 16443416725) (lf 16443416725)) (node (lf 2023663) (lf 7748299120674179547148) (lf 2023663) (lf 2023663))) (node (node (lf 1237127) (lf 123158389325896) (lf 7748524327043827548220) (lf 1237127)) (node (lf 9224227824150620029098) (lf 8265069192104676802624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369941) (lf 1004413779524010034) (lf 8389369941) (lf 8389369941)) (node (lf 3440943) (lf 81367081975828) (lf 3440943) (lf 3440943))) (node (node (lf 778273) (lf 9150422809263519252496) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 122604673597448) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 1044943972181205062) (lf 15638257831) (lf 15638257831)) (node (lf 3490135) (lf 91262686642212) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9731907719) (lf 819744752848519196) (lf 9002857875967457067046) (lf 9731907719)) (node (lf 57727112241161) (lf 6863008542915004121128) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085573265) (lf 1004411578487455764) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880247) (lf 1044909887320358920) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520417976457) (lf 878307492667850806) (lf 1044949469739221040) (lf 88520417976457)) (node (lf 133602945163411) (lf 963865983540854830) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798001593970114710) (lf 1004418176765280294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105569) (lf 8117315066942334484492) (lf 2105569) (lf 2105569))) (node (node (lf 1269787) (lf 1008922877850550356) (lf 9002902928456405270596) (lf 1269787)) (node (lf 12685107357) (lf 981901273039798344) (lf 12685107357) (lf 12685107357)) (node (lf 778331) (lf 122609505796152) (lf 778331) (lf 778331)) (node (lf 3522875) (lf 81367618945044) (lf 3522875) (lf 3522875))) (node (node (lf 1237135) (lf 7896134284241535614992) (lf 1237135) (lf 1237135)) (node (lf 57729259970569) (lf 936853734980976648) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 1004423677142073424) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178857) (lf 114354578391076) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 103358120001572) (lf 155653)) (node (lf 8191210140627507527822) (lf 954842294161932304) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 990896930509520904) (lf 1663051) (lf 1663051)) (node (lf 13355992209000575352874) (lf 990907373118521426) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 11342585993) (lf 878307490923020316) (lf 9002893904764476096550) (lf 11342585993)) (node (lf 57728185999397) (lf 8264961092519480180776) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618231379) (lf 1004417076045676564) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306077753) (lf 909801896486043656) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 936836693155233928) (lf 981884785264377910) (lf 1044956066809086000) (lf 936836693155233928)) (node (lf 16443220117) (lf 8265069182209072152622) (lf 16443220117) (lf 16443220117)) (node (lf 1843415) (lf 1098983323579875366) (lf 1843415) (lf 1843415)) (node (lf 3219847) (lf 882782497342357516) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 1008923977362178134) (lf 9002920942854914785348) (lf 10537361555)) (node (lf 532543) (lf 1117010363385823304) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 127556167467064) (lf 1827031) (lf 1827031)) (node (lf 3408193) (lf 990873288056373268) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3391869) (lf 945863679390810148) (lf 1335435)) (node (lf 15100813457) (lf 8043537106642709839900) (lf 15100813457) (lf 15100813457)) (node (lf 5033730061) (lf 860280996711710732) (lf 5033730061) (lf 5033730061)) (node (lf 17248886993) (lf 7305541231908302716936) (lf 17248886993) (lf 17248886993))) (node (node (lf 1155085) (lf 878297596123529256) (lf 7674728333653995716650) (lf 1155085)) (node (lf 10994736874783047434250) (lf 9150449844055423057960) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929188018558074372242) (lf 12818251812) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315739) (lf 8117450172732132589576) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 1008913531397734458) (lf 990899676335603768) (lf 14161240211)) (node (lf 100617327796375) (lf 8265069186607118663734) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 105015977410608) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277077) (lf 7453331359479384997900) (lf 3277077) (lf 3277077))) (node (node (lf 51131384569877) (lf 702640711539064848) (lf 8560280150977884684358) (lf 51131384569877)) (node (lf 106115624304800) (lf 9150566961834990714964) (lf 106115624304800) (lf 106115624304800)) (node (lf 942181) (lf 909834883244310596) (lf 942181) (lf 942181)) (node (lf 3162443) (lf 7748479269057321205780) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 756694357259911184) (lf 1098992666072973348) (lf 9463472261)) (node (lf 30239724199943) (lf 7822284264148849655836) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858300615) (lf 1004417075508805644) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315699) (lf 747672307484622856) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239495) (lf 1116985077504344104) (lf 115454224302128) (lf 3154239495)) (node (lf 61026049810471) (lf 8265096200508301541416) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295916741) (lf 122609640030244) (lf 14295916741) (lf 14295916741)) (node (lf 974943) (lf 8560280116893024223240) (lf 974943) (lf 974943))) (node (node (lf 1286293) (lf 1116998271643877440) (lf 1044950569250865208) (lf 1286293)) (node (lf 32439015923739) (lf 8265105217603160948794) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605909) (lf 127556167467056) (lf 68725718605909) (lf 68725718605909)) (node (lf 3309861) (lf 9002920912068589207564) (lf 3309861) (lf 3309861))) (node (node (lf 121508719730837) (lf 7822203192758487072784) (lf 9003002014245277368400) (lf 121508719730837)) (node (lf 97926681115941660810297348) (lf 105015977697340) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1099000917779185732) (lf 7852564549) (lf 7852564549)) (node (lf 3342673) (lf 9002920916466635718676) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355786375) (lf 981891930814890000) (lf 1098969576328527910) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 981870488995971100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223439) (lf 1004393986301149204) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 8117315064743311228936) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398541) (lf 963865988708352046) (lf 1098986069003108400) (lf 44533509398541)) (node (lf 1466419) (lf 837765193034842158) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1004406082137194534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445859000902036996286) (lf 76969572335628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159239) (lf 954876383787122766) (lf 9002920938456868274236) (lf 12282159239)) (node (lf 35738222026781) (lf 8043744292016778559552) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890977949) (lf 990889780932476978) (lf 123709890977949) (lf 123709890977949)) (node (lf 3195187) (lf 936830091722522644) (lf 3195187) (lf 3195187))) (node (node (lf 778263) (lf 7896071233846752313360) (lf 778263) (lf 778263)) (node (lf 1035941177349128326) (lf 860285394489851912) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15503777959) (lf 1004417079669555274) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 990883183660941348) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3309941) (lf 114354578456612) (lf 155659)) (node (lf 6509830173) (lf 963849493416689680) (lf 6509830173) (lf 6509830173)) (node (lf 6107521035) (lf 1044909887320743944) (lf 6107521035) (lf 6107521035)) (node (lf 1958119) (lf 1098993765584724050) (lf 1958119) (lf 1958119))) (node (node (lf 5033271307) (lf 954852741669879836) (lf 8560226090190170095654) (lf 5033271307)) (node (lf 57727649128457) (lf 837761894499958824) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438002440724053245970) (lf 1004423673115541524) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259417144) (lf 1044909887320424456) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3422724115) (lf 1116999922186387510) (lf 7748569357542543196210) (lf 3422724115)) (node (lf 16376021140) (lf 9150593962542034059310) (lf 16376021140) (lf 16376021140)) (node (lf 2040021) (lf 882810541734133802) (lf 2040021) (lf 2040021)) (node (lf 3211529) (lf 1044912086343614476) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 1008926176385433690) (lf 9002947964452679057476) (lf 12550627475)) (node (lf 1581247) (lf 123153624596552) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600452128) (lf 1004410481660166204) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3547567) (lf 882786895388934164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 936857579513495588) (lf 7158066364012550996100)) (node (lf 352291) (lf 6862972507520915324956) (lf 352291) (lf 352291)) (node (lf 6241787917) (lf 105012756152332) (lf 6241787917) (lf 6241787917)) (node (lf 7852679251) (lf 8559919828922833928200) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946296333) (lf 878304193193394216) (lf 8117504234619358806058) (lf 1946296333)) (node (lf 12550758539) (lf 963862685005971496) (lf 12550758539) (lf 12550758539)) (node (lf 51132995625029) (lf 107764957872164) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329235005) (lf 8117459179931387346952) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1243008891726479364) (lf 105557948629027) (lf 936857579513495608) (lf 1243008891726479364)) (node (lf 1107989974220062870) (lf 954863184882860086) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138003407790235) (lf 122608700391472) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391773) (lf 7674728317161321299980) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280076) (lf 6420223621556246741008) (lf 8117504252211544850506) (lf 85837127663781805736280076)) (node (lf 565315) (lf 981902374833176662) (lf 565315) (lf 565315)) (node (lf 942187) (lf 945863686705791044) (lf 942187) (lf 942187)) (node (lf 3391821) (lf 7305793440084505690132) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221601413) (lf 819744752043212816) (lf 1044956066809085988) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 927827290380369948) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912858267791) (lf 990896930777956364) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867123) (lf 891787497707962376) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745239183) (lf 819750800632234030) (lf 882808885621522480) (lf 11745239183)) (node (lf 1071961176664260774) (lf 9150548923247225389096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330785941) (lf 127556167467044) (lf 121510330785941) (lf 121510330785941)) (node (lf 2105591) (lf 6272559594774731063308) (lf 2105591) (lf 2105591))) (node (node (lf 10537312389) (lf 113260637044808) (lf 7305793462074738245692) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 954868679756546112) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 860290894866645042) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227943) (lf 9002947933666353479692) (lf 3227943) (lf 3227943))) (node (node (lf 8117414157133615939732) (lf 819734301850910736) (lf 9003056058540317540434) (lf 8117414157133615939732)) (node (lf 116561454579844) (lf 134153237332063) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047274567) (lf 1004417079401119814) (lf 7047274567) (lf 7047274567)) (node (lf 3293523) (lf 9002947938064399990804) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355901063) (lf 1116999919636250640) (lf 936839987327336486) (lf 13355901063)) (node (lf 22542605918217) (lf 7084333443002902364200) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412305) (lf 860285395295158292) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 74770549178376) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907429028706310520840) (lf 1008901984982138926) (lf 936859778536783920) (lf 82209907429028706310520840)) (node (lf 11289920815357025861650) (lf 864786790799114286) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12618104422856248672278) (lf 891817740720455718) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658067521) (lf 936825693676011532) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237141) (lf 1008919579315667022) (lf 9003002003250161090620) (lf 1237141)) (node (lf 1423172670715281436) (lf 9150593972437638709312) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1008927827197329564) (lf 107764957872184) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3424567) (lf 1098959680723779604) (lf 3424567) (lf 3424567))) (node (node (lf 1319055) (lf 927820693310603280) (lf 1319055) (lf 1319055)) (node (lf 57729259987013) (lf 882780300131205128) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 1044946177043005514) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473761) (lf 882798990016725028) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 882808885621522468) (lf 1204357)) (node (lf 1319069) (lf 1008885489690476560) (lf 1319069) (lf 1319069)) (node (lf 119860593516738) (lf 860268902083624972) (lf 119860593516738) (lf 119860593516738)) (node (lf 16040911023) (lf 1098999263142862940) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 981874339434151964) (lf 9003056034351061729318) (lf 10403029131)) (node (lf 11342758024) (lf 9150422822457658785832) (lf 11342758024) (lf 11342758024)) (node (lf 133605361361107) (lf 1098959680724262932) (lf 133605361361107) (lf 133605361361107)) (node (lf 17249018101) (lf 7674692286165279014920) (lf 17249018101) (lf 17249018101))) (node (node (lf 5570453523) (lf 878307492936286266) (lf 891816085010481208) (lf 5570453523)) (node (lf 31339772796967) (lf 864791188845625398) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 909832139498405930) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244301) (lf 891789696731381772) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 1117015865977405536) (lf 8560280149878373056580) (lf 14698373275)) (node (lf 1581121) (lf 8265105228598277226574) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 990895278490615868) (lf 15101305041) (lf 15101305041)) (node (lf 3293509) (lf 945837291111645204) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 936859778536783908) (lf 2483101701)) (node (lf 1466531) (lf 783712105391308828) (lf 1466531) (lf 1466531)) (node (lf 1495245659191197708) (lf 882782499154460684) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 7718199347) (lf 6936642379230459625480) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246859) (lf 107213658587176) (lf 97860293378096) (lf 10537246859)) (node (lf 1400973) (lf 92367298822184) (lf 1400973) (lf 1400973)) (node (lf 46734814781461) (lf 122608834625572) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025499227422780) (lf 9002920909869565952008) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1243039678521843716) (lf 927848738507571264) (lf 1098987168514752568) (lf 1243039678521843716)) (node (lf 66524279136297) (lf 9150593966940080570422) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 122609103093808) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359007) (lf 7453376395475658784780) (lf 3359007) (lf 3359007))) (node (node (lf 103914386186381) (lf 756683907067609104) (lf 8560235117180634153034) (lf 103914386186381)) (node (lf 1614019) (lf 1008926171620704346) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 990899682979577924) (lf 1892515) (lf 1892515)) (node (lf 3359055) (lf 8560172037099036901396) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 864780748316999696) (lf 801731996492890150) (lf 4764803079)) (node (lf 100616656707719) (lf 7896134290838605381660) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532717199) (lf 1044912086343999500) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936103172250681428) (lf 990866690986508296) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 11745222791) (lf 864786796906020910) (lf 990895278289027120) (lf 11745222791)) (node (lf 35737416622121) (lf 9150593959243499175976) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832803989) (lf 134155384815652) (lf 14832803989) (lf 14832803989)) (node (lf 2056439) (lf 7231790286609372577804) (lf 2056439) (lf 2056439))) (node (node (lf 5838659591) (lf 117660831105096) (lf 8560172059089269456956) (lf 5838659591)) (node (lf 138001260109995) (lf 1116998268757803072) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389402717) (lf 891817741525762098) (lf 8389402717) (lf 8389402717)) (node (lf 3309867) (lf 8560280119092047478796) (lf 3309867) (lf 3309867))) (node (node (lf 270363) (lf 7084387473004291375120) (lf 270363) (lf 270363)) (node (lf 98531217821735768226848834) (lf 860268901815189512) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040927463) (lf 990900776048754758) (lf 16040927463) (lf 16040927463)) (node (lf 3408215) (lf 8560280123490093989908) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740061023700435124228) (lf 878294296783290396) (lf 7453331373773036159014) (lf 9740061023700435124228)) (node (lf 57727649128487) (lf 8264925063722461151272) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750363153) (lf 882786897200971796) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130775) (lf 909801896485978120) (lf 16712130775) (lf 16712130775))) (node (node (lf 79724190736521) (lf 107214061666350) (lf 1098989367538040880) (lf 79724190736521)) (node (lf 12550824083) (lf 864786794288775214) (lf 12550824083) (lf 12550824083)) (node (lf 14430134423) (lf 936853736994242598) (lf 14430134423) (lf 14430134423)) (node (lf 2105593) (lf 747674507178983436) (lf 2105593) (lf 2105593))) (node (node (lf 1220745) (lf 963886881576763476) (lf 7748524331441874059332) (lf 1220745)) (node (lf 106115557187741) (lf 1008919572671742024) (lf 106115557187741) (lf 106115557187741)) (node (lf 123160135106716) (lf 122608834625592) (lf 123160135106716) (lf 123160135106716)) (node (lf 3359035) (lf 9002758786880050085908) (lf 3359035) (lf 3359035))) (node (node (lf 1269903) (lf 1008885487811231760) (lf 1269903) (lf 1269903)) (node (lf 57729259986953) (lf 909832137216704520) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 945870283775557712) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162467) (lf 107756703318052) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1098981670956531748) (lf 1204359)) (node (lf 1319057) (lf 6862945485923151052828) (lf 1319057) (lf 1319057)) (node (lf 5436432453) (lf 76972189581324) (lf 5436432453) (lf 5436432453)) (node (lf 16040927441) (lf 5460866824533992112136) (lf 16040927441) (lf 16040927441))) (node (node (lf 11476885643) (lf 1116999920441557020) (lf 1098971775351783466) (lf 11476885643)) (node (lf 127554691580040) (lf 7822284270745919422504) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605092909203) (lf 12818186276) (lf 133605092909203) (lf 133605092909203)) (node (lf 2056315) (lf 7305793433487435923464) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 954870335869190202) (lf 891820483057057848) (lf 14161191059)) (node (lf 65424633258007) (lf 954863182198407222) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357895706) (lf 1044940128319766570) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490065) (lf 990868890009927692) (lf 3490065) (lf 3490065))) (node (node (lf 33537051025429) (lf 136352529088632) (lf 8560226107782356140102) (lf 33537051025429)) (node (lf 96718788228421268288241712) (lf 9150593980134220103758) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15101206689) (lf 891820491177246788) (lf 15101206689) (lf 15101206689)) (node (lf 3342663) (lf 7231970434992514236436) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 107215269134371) (lf 1098989367538040868) (lf 4630618117)) (node (lf 10773348921001831055364) (lf 9150404801462079504412) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 61028197556295) (lf 1004411577950584844) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 7748299118475156291592) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 981877088682983464) (lf 107756703383600) (lf 702640716170477700)) (node (lf 26941189349415) (lf 9150512894450206359592) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045589) (lf 114362027737124) (lf 64327672045589) (lf 64327672045589)) (node (lf 1056863) (lf 9002947931467330224136) (lf 1056863) (lf 1056863))) (node (node (lf 10537312403) (lf 981890282822516800) (lf 990906273405468728) (lf 10537312403)) (node (lf 1531963) (lf 1008908577555415098) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 115455096930352) (lf 6510321755) (lf 6510321755)) (node (lf 3178789) (lf 7674755338759085572108) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682637) (lf 756683910557270032) (lf 8117513262709334491216) (lf 121506840682637)) (node (lf 1613893) (lf 12818571300) (lf 1613893) (lf 1613893)) (node (lf 133056343589026) (lf 1044942872669577284) (lf 133056343589026) (lf 133056343589026)) (node (lf 3490127) (lf 9002902902068126203924) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4765048839) (lf 927831143100301328) (lf 909818389160394790) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 954848891231698972) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125265038) (lf 105013292859412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712114419) (lf 747672308692598792) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187857) (lf 927837191689322542) (lf 936856480001851440) (lf 1187857)) (node (lf 11215908654132681310224) (lf 7084369475098456277038) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 134705007206597) (lf 1004400584578973734) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023647) (lf 8117234002149041668108) (lf 2023647) (lf 2023647))) (node (node (lf 1499287) (lf 136350381572168) (lf 8117459208518689669180) (lf 1499287)) (node (lf 9224227824150620029082) (lf 9150512907644345892928) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820701) (lf 1004417078058942514) (lf 6241820701) (lf 6241820701)) (node (lf 3522863) (lf 81367618846740) (lf 3522863) (lf 3522863))) (node (node (lf 221207) (lf 837748703850086416) (lf 221207) (lf 221207)) (node (lf 118211393151111) (lf 860278797419986952) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 1098987173548294214) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 91263223513124) (lf 3359067) (lf 3359067)))) (node (node (node (lf 92918464454791) (lf 878301993364799516) (lf 7674728331454972461094) (lf 92918464454791)) (node (lf 31339370061861) (lf 7084369471799921393704) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027448465) (lf 909832138022010900) (lf 14027448465) (lf 14027448465)) (node (lf 16577781975) (lf 1098953083654111240) (lf 16577781975) (lf 16577781975))) (node (node (lf 114908697043081) (lf 107214598111286) (lf 1098992666072973360) (lf 114908697043081)) (node (lf 8929061901273685835922) (lf 981880382318772270) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101255893) (lf 990896932522786854) (lf 15101255893) (lf 15101255893)) (node (lf 2105537) (lf 9002758782482003574796) (lf 2105537) (lf 2105537))) (node (node (lf 3959660571) (lf 1117009268907638868) (lf 7674755369545411149892) (lf 3959660571)) (node (lf 1581245) (lf 1008922871206674504) (lf 1581245) (lf 1581245)) (node (lf 778327) (lf 115461539381304) (lf 778327) (lf 778327)) (node (lf 3277117) (lf 846758097833033748) (lf 3277117) (lf 3277117))) (node (node (lf 1564823) (lf 8265069165716397735952) (lf 1564823) (lf 1564823)) (node (lf 57729796874249) (lf 1004417075240370184) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016041) (lf 1044957723055947856) (lf 16712016041) (lf 16712016041)) (node (lf 3211625) (lf 115454224236580) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 107756703383588) (lf 286725)) (node (lf 1318945) (lf 8043744265628499492880) (lf 1318945) (lf 1318945)) (node (lf 6107553867) (lf 990866691188293640) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 1044950575089516626) (lf 1957999) (lf 1957999))) (node (node (lf 756683911430455428) (lf 89620667236380) (lf 8560181054193896308774) (lf 756683911430455428)) (node (lf 57727112224777) (lf 9150404808059149271080) (lf 57727112224777) (lf 57727112224777)) (node (lf 63228026216531) (lf 945860935041040404) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259515496) (lf 936823494652919816) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 936836693155217544) (lf 981891933365026870) (lf 1098999263142838320) (lf 936836693155217544)) (node (lf 12617924756) (lf 9150512897748741242926) (lf 12617924756) (lf 12617924756)) (node (lf 2040023) (lf 1098969576328912934) (lf 2040023) (lf 2040023)) (node (lf 3285391) (lf 909804095509233676) (lf 3285391) (lf 3285391))) (node (node (lf 10537361547) (lf 1117010368419266646) (lf 7748569367438147846212) (lf 10537361547)) (node (lf 516155) (lf 117656066375752) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 134153237332024) (lf 1827023) (lf 1827023)) (node (lf 3440961) (lf 1044916484390125588) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3416479) (lf 990899676335603748) (lf 1597579)) (node (lf 15101075617) (lf 8264898035527627112476) (lf 15101075617) (lf 15101075617)) (node (lf 6241738765) (lf 105012756086796) (lf 6241738765) (lf 6241738765)) (node (lf 140753462165712) (lf 7674476113383164837896) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 1140957195) (lf 819747502097350696) (lf 8117450191423830261802) (lf 1140957195)) (node (lf 10994736881380117200906) (lf 864783495753891880) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206032956583854226) (lf 14965735460) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315707) (lf 8560172030501967134728) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 1116999922454822970) (lf 1044942872669356088) (lf 14161436819)) (node (lf 855784546461073558) (lf 9150512902146787754038) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138003542139035) (lf 103360468844592) (lf 138003542139035) (lf 138003542139035)) (node (lf 3293461) (lf 8117414146134136815628) (lf 3293461) (lf 3293461))) (node (node (lf 51131384569869) (lf 8264843985735028801552) (lf 9003002008747719229510) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 1008922873085821012) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 827459) (lf 1004413780731969604) (lf 827459) (lf 827459)) (node (lf 3244363) (lf 8117414150532183326740) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 878294295977984016) (lf 990907372917112868) (lf 10000343173)) (node (lf 56628540203047) (lf 8265006121918684200988) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967755) (lf 945860934504169484) (lf 131405666967755) (lf 131405666967755)) (node (lf 16309182643) (lf 74770012209160) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 1116999921246863400) (lf 120952453529648) (lf 5301985295)) (node (lf 91277957943850287122137102) (lf 9150539916047970631720) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443416787) (lf 120959097602084) (lf 16443416787) (lf 16443416787)) (node (lf 909407) (lf 9003001974662858768392) (lf 909407) (lf 909407))) (node (node (lf 1220741) (lf 1116999922857476160) (lf 1098993765584617528) (lf 1220741)) (node (lf 94902964506261946789871642) (lf 8265123232001670463546) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294557) (lf 134153237332016) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326245) (lf 7748569336651822268428) (lf 3326245) (lf 3326245))) (node (node (lf 121508719730829) (lf 8264925050528321617936) (lf 9003056057440805912656) (lf 121508719730829)) (node (lf 14228693186) (lf 107764958093380) (lf 14228693186) (lf 14228693186)) (node (lf 7852564517) (lf 909835989198389318) (lf 7852564517) (lf 7852564517)) (node (lf 3162451) (lf 7748569341049868779540) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 1008895936393117712) (lf 846767993437749286) (lf 11208351879)) (node (lf 1384489) (lf 1008892086760243228) (lf 1384489) (lf 1384489)) (node (lf 5436465169) (lf 860280997248581652) (lf 5436465169) (lf 5436465169)) (node (lf 8121147507) (lf 8560036922513145774088) (lf 8121147507) (lf 8121147507))) (node (node (lf 44533509398537) (lf 963877534318641198) (lf 936857579513495600) (lf 44533509398537)) (node (lf 11289668611578869858322) (lf 7822257252446690033710) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1761367) (lf 882810541465698342) (lf 1761367) (lf 1761367)) (node (lf 2105473) (lf 882782497342259212) (lf 2105473) (lf 2105473))) (node (node (lf 14429642887) (lf 963883583041880142) (lf 8117504244514963456060) (lf 14429642887)) (node (lf 68723839311931) (lf 8265105220901695832128) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 1044940128856637490) (lf 121510733455517) (lf 121510733455517)) (node (lf 3309875) (lf 945837291111481364) (lf 3309875) (lf 3309875))) (node (node (lf 86441664369572614215221262) (lf 8265006115321614434320) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575395639430) (lf 105012487716872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 1004418179181199434) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375457) (lf 1044926379994693668) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 115454224302116) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 8265123208911926280208) (lf 4362346513) (lf 4362346513)) (node (lf 58829979639883) (lf 1098953083654234120) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958095) (lf 1044956072647655516) (lf 1958095) (lf 1958095))) (node (node (lf 5033385995) (lf 954870333855924252) (lf 9002956955159259398182) (lf 5033385995)) (node (lf 57728185999369) (lf 7822257249148155150376) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020455122562727954) (lf 1044940126843371540) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710125199416) (lf 1098953083654176776) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5570207763) (lf 100066497888310) (lf 8117504239017405317170) (lf 5570207763)) (node (lf 134153036513428) (lf 1116988373421981742) (lf 134153036513428) (lf 134153036513428)) (node (lf 2040033) (lf 1004410480452206634) (lf 2040033) (lf 2040033)) (node (lf 3227913) (lf 1098955282677366796) (lf 3227913) (lf 3227913))) (node (node (lf 14698111123) (lf 1117012567442522202) (lf 8117513256112264724548) (lf 14698111123)) (node (lf 1564859) (lf 7896161339924160348238) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450695200) (lf 1004411581171810364) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178821) (lf 891794094777892884) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3539325) (lf 945864778902454308) (lf 1089541)) (node (lf 417827) (lf 7084333436405832597532) (lf 417827) (lf 417827)) (node (lf 6241689613) (lf 122604942196748) (lf 6241689613) (lf 6241689613)) (node (lf 7852679219) (lf 9002641686692668473352) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946263557) (lf 864783498371137576) (lf 9002947950159027896362) (lf 1946263557)) (node (lf 837765199679471754) (lf 981877083783888936) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672045651) (lf 107758515421220) (lf 64327672045651) (lf 64327672045651)) (node (lf 14020102025499227619420) (lf 8560181037701221892104) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1243039678521843730) (lf 105564055601216) (lf 945864778902454328) (lf 1243039678521843730)) (node (lf 9076653868811560468630) (lf 8043744286519220420662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 108864469516336) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473693) (lf 8117450174931155845132) (lf 3473693) (lf 3473693))) (node (node (lf 85837127663780156267462668) (lf 6715371526736136437776) (lf 8560226109981379395658) (lf 85837127663780156267462668)) (node (lf 581699) (lf 9150593984532266614870) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 945863680263340100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440973) (lf 7674728321559367811092) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221666949) (lf 878301992559493136) (lf 1098999263142838308) (lf 13221666949)) (node (lf 100617059377319) (lf 1008892084880998428) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967695) (lf 990868890211549196) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727329415253) (lf 909801896485879816) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892722831) (lf 878301994572759086) (lf 909830483788398640) (lf 13892722831)) (node (lf 1071961176664260750) (lf 963862687556223016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319253) (lf 127550328922148) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105583) (lf 666609713886167052) (lf 2105583) (lf 2105583))) (node (node (lf 117108525670533) (lf 113262784528456) (lf 7453367414664683094076) (lf 117108525670533)) (node (lf 94905178124557991190806554) (lf 963875879145504832) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510321749) (lf 882810542271004722) (lf 6510321749) (lf 6510321749)) (node (lf 3424553) (lf 8117513225325939146764) (lf 3424553) (lf 3424553))) (node (node (lf 8117414157133615939724) (lf 7822239221555506102288) (lf 9003056064037875679324) (lf 8117414157133615939724)) (node (lf 1630279) (lf 860264503768612872) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 945864786217418822) (lf 7047274535) (lf 7047274535)) (node (lf 3342675) (lf 8117513229723985657876) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13356032135) (lf 89619862355984) (lf 990883183661088806) (lf 13356032135)) (node (lf 57727112241189) (lf 783718698971414568) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510223433) (lf 105013293023252) (lf 6510223433) (lf 6510223433)) (node (lf 7986667575) (lf 846751500763267080) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849072140) (lf 1008913530592428078) (lf 945866977925742640) (lf 82209907429036952849072140)) (node (lf 12550856883) (lf 7822284274044454305838) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248573974) (lf 1004411579695415334) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8658034785) (lf 945832893064970252) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237129) (lf 1117005970372755534) (lf 9003056046445689634876) (lf 1237129)) (node (lf 1423205656265465914) (lf 1008911877969543232) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1008927827197329564) (lf 107758515421240) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211577) (lf 6936723450620822208532) (lf 3211577) (lf 3211577))) (node (node (lf 1564833) (lf 954842291477479440) (lf 1564833) (lf 1564833)) (node (lf 40136939708425) (lf 1004410478170505224) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 1044957722653294666) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490145) (lf 97859890708516) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 891816085010481188) (lf 1335429)) (node (lf 10805813393) (lf 1116971880747565072) (lf 10805813393) (lf 10805813393)) (node (lf 981897982089117834) (lf 666609717040283660) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 1099000919389798492) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 981891931620196380) (lf 93462246850602) (lf 11476770955)) (node (lf 15570641062) (lf 837761897989619752) (lf 15570641062) (lf 15570641062)) (node (lf 120410819158163) (lf 105014500835364) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114409) (lf 8117414143935113560072) (lf 16712114409) (lf 16712114409))) (node (node (lf 10134659219) (lf 102265520717882) (lf 909830483788398648) (lf 10134659219)) (node (lf 31339772796951) (lf 7822284278442500816950) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626072694859) (lf 936853737262678058) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293453) (lf 909804095509299212) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 123156242071648) (lf 9003002007648207601732) (lf 8043618171440365453450)) (node (lf 35738222010417) (lf 9150548944137946316878) (lf 35738222010417) (lf 35738222010417)) (node (lf 17248821469) (lf 1044940129527726140) (lf 17248821469) (lf 17248821469)) (node (lf 3342661) (lf 990873288056438804) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 945866977925742628) (lf 4630585349)) (node (lf 1315073083908046852) (lf 7084369465202851627036) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1495245659191148556) (lf 1004410478438940684) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16577896691) (lf 7231790284410349322248) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940485) (lf 927848736896958504) (lf 846774590507466800) (lf 9731940485)) (node (lf 1548429) (lf 7822347321140702724136) (lf 1548429) (lf 1548429)) (node (lf 64327135158293) (lf 111063492804644) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020102025498824769596) (lf 7748569334452799012872) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10537312403) (lf 954868685058244672) (lf 936859778536783928) (lf 10537312403)) (node (lf 66524816023593) (lf 864793387868880954) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956382669815962) (lf 114362027737136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473695) (lf 7674737324360576057356) (lf 3473695) (lf 3473695))) (node (node (lf 121506572230797) (lf 7822176171160722800656) (lf 9002956974950468698186) (lf 121506572230797)) (node (lf 1630403) (lf 105012488036360) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 990899676537126980) (lf 1990851) (lf 1990851)) (node (lf 3408207) (lf 9002893894868871446548) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617368583) (lf 878307490117713936) (lf 91263223595046) (lf 2617368583)) (node (lf 127005875314855) (lf 8265069172313467502620) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297862) (lf 1044957718492545036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724918087124272316500) (lf 1044909887320260616) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892706439) (lf 878307492130979886) (lf 1044938474622779440) (lf 13892706439)) (node (lf 26941189333009) (lf 1008898683830009896) (lf 26941189333009) (lf 26941189333009)) (node (lf 16443416773) (lf 860280998456541222) (lf 16443416773) (lf 16443416773)) (node (lf 2056431) (lf 7453151215494289850380) (lf 2056431) (lf 2056431))) (node (node (lf 5838921751) (lf 119859854393416) (lf 9002893916859104002108) (lf 5838921751)) (node (lf 138001260109979) (lf 105561438355520) (lf 138001260109979) (lf 138001260109979)) (node (lf 6510321693) (lf 1004411580500721714) (lf 6510321693) (lf 6510321693)) (node (lf 3359023) (lf 9003001976861882023948) (lf 3359023) (lf 3359023))) (node (node (lf 270359) (lf 837748700360425488) (lf 270359) (lf 270359)) (node (lf 98531217785703672605851654) (lf 1004384089891045384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 1004423676470984774) (lf 16577798375) (lf 16577798375)) (node (lf 3424599) (lf 9003001981259928535060) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605864921497911300) (lf 783715955829489692) (lf 7674692302657953431590) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 9150368779262130241576) (lf 31338833174537) (lf 31338833174537)) (node (lf 12396644407632502259728) (lf 1004410478975811604) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130743) (lf 936823494652854280) (lf 16712130743) (lf 16712130743))) (node (node (lf 114908697059469) (lf 837769597188259894) (lf 945870276460675120) (lf 114908697059469)) (node (lf 16308986035) (lf 927837185985019950) (lf 16308986035) (lf 16308986035)) (node (lf 16577650887) (lf 1004417077253636134) (lf 16577650887) (lf 16577650887)) (node (lf 17249018081) (lf 747674507715854348) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319049) (lf 981901280086278228) (lf 8117459212916736180292) (lf 1319049)) (node (lf 1548475) (lf 113258019799112) (lf 1548475) (lf 1548475)) (node (lf 1826911) (lf 122609103093816) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 6936741465019331723284) (lf 3391803) (lf 3391803))) (node (node (lf 1564827) (lf 1116971880478736400) (lf 1564827) (lf 1564827)) (node (lf 57729796874309) (lf 909801897895477256) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016103) (lf 1004418179583852624) (lf 16712016103) (lf 16712016103)) (node (lf 3260771) (lf 108856349163556) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 891820483057057828) (lf 1335431)) (node (lf 1581217) (lf 7084306414808068325404) (lf 1581217) (lf 1581217)) (node (lf 6241787979) (lf 122604942032908) (lf 6241787979) (lf 6241787979)) (node (lf 2105577) (lf 630578717038575624) (lf 2105577) (lf 2105577))) (node (node (lf 13624369291) (lf 89620667662364) (lf 846770192461004842) (lf 13624369291)) (node (lf 15570641032) (lf 7896071247040891846696) (lf 15570641032) (lf 15570641032)) (node (lf 133605361344659) (lf 14965669924) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389615707) (lf 7453367386077380771848) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 963877535123947578) (lf 909834881834975288) (lf 12013723795)) (node (lf 65424633159703) (lf 1008906378532159542) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439179) (lf 1098971775352168490) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522833) (lf 1044912086343680012) (lf 3522833) (lf 3522833))) (node (node (lf 18143888187405) (lf 6198808649475800924176) (lf 9002947965552190685254) (lf 18143888187405)) (node (lf 96718788228421268288241696) (lf 1008919574550937678) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445746397716005126304) (lf 891820484734795844) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375433) (lf 7305757411287486660628) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2483200005) (lf 117660831105059) (lf 945870276460675108) (lf 2483200005)) (node (lf 1315106069256880132) (lf 837755297430192156) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100948774286038799349235726) (lf 909832137485139980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880275) (lf 8117233999950018412552) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 981891932425502760) (lf 108856349229104) (lf 1171471)) (node (lf 61026184060971) (lf 927833890537193512) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327135043605) (lf 122609505796132) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007727) (lf 8117513223126915891208) (lf 1007727) (lf 1007727))) (node (node (lf 117108525670547) (lf 981891934036115520) (lf 1044949469739221048) (lf 117108525670547)) (node (lf 33539064487979) (lf 102262903472186) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 122609640030256) (lf 68725987057755) (lf 68725987057755)) (node (lf 3195173) (lf 7748542315054057996300) (lf 3195173) (lf 3195173))) (node (node (lf 121508719763613) (lf 6715398548333900709904) (lf 8560235120479169036368) (lf 121508719763613)) (node (lf 5704851525) (lf 105014769737770) (lf 5704851525) (lf 5704851525)) (node (lf 7852597349) (lf 1044957722250641476) (lf 7852597349) (lf 7852597349)) (node (lf 3539279) (lf 7674755343157132083220) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597689991) (lf 927848735286345744) (lf 936839987327270950) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 8043744272225569259548) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092016033906830) (lf 81370236092436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662549) (lf 6936723444023752441864) (lf 16443662549) (lf 16443662549))) (node (node (lf 26939175837705) (lf 927848737299611694) (lf 945863679390810160) (lf 26939175837705)) (node (lf 1369129474381430824) (lf 819750794525327406) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 121510330671253) (lf 105014500982822) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023615) (lf 8559955859918876213260) (lf 2023615) (lf 2023615))) (node (node (lf 1761431) (lf 136352529055816) (lf 8560181066288524214332) (lf 1761431)) (node (lf 9224227824150619963546) (lf 927847084676726848) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556701) (lf 945860937054306354) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211569) (lf 846758097832935444) (lf 3211569) (lf 3211569))) (node (node (lf 221199) (lf 864770298124697616) (lf 221199) (lf 221199)) (node (lf 127007486173319) (lf 1004393985495842824) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911015) (lf 1098987168514957382) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 846767993437601828) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11342520455) (lf 837759151358033948) (lf 7748515307749944885286) (lf 11342520455)) (node (lf 26940786647049) (lf 819747495990444072) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206673) (lf 909808494965243924) (lf 15101206673) (lf 15101206673)) (node (lf 16577781943) (lf 846751500763332616) (lf 16577781943) (lf 16577781943))) (node (node (lf 720655664502898824) (lf 927848737836482614) (lf 990907372917112880) (lf 720655664502898824)) (node (lf 12685041813) (lf 1008901980485648430) (lf 12685041813) (lf 12685041813)) (node (lf 16711868629) (lf 990883183862710310) (lf 16711868629) (lf 16711868629)) (node (lf 17248821441) (lf 9002776796880513089548) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107144219) (lf 116561319788628) (lf 7748542345840383574084) (lf 6107144219)) (node (lf 12953559197) (lf 1117009263874179144) (lf 12953559197) (lf 12953559197)) (node (lf 778319) (lf 122609640030264) (lf 778319) (lf 778319)) (node (lf 3326269) (lf 882786895388868628) (lf 3326269) (lf 3326269))) (node (node (lf 1826967) (lf 7896161305839299887120) (lf 1826967) (lf 1826967)) (node (lf 12101424440460528091144) (lf 945860934235734024) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 136355080093864) (lf 1098992671106433104) (lf 136355080093864) (lf 136355080093864)) (node (lf 3309929) (lf 120952453464100) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 548869) (lf 3178869) (lf 108856349229092) (lf 548869)) (node (lf 2214830097) (lf 8265105194513416765456) (lf 2214830097) (lf 2214830097)) (node (lf 7181295691) (lf 1004423672310235144) (lf 7181295691) (lf 7181295691)) (node (lf 7449960527) (lf 1044950569250971730) (lf 7449960527) (lf 7449960527))) (node (node (lf 1138699) (lf 107212853280796) (lf 8117477210822571278374) (lf 1138699)) (node (lf 31339370061833) (lf 819747499480105000) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438020456222141603906) (lf 945837291984273428) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515448) (lf 945830694041878536) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1204243) (lf 1008906383028650038) (lf 1099005860212703280) (lf 1204243)) (node (lf 16376103090) (lf 8265123225404600696878) (lf 16376103090) (lf 16376103090)) (node (lf 16711950549) (lf 1099000915765919782) (lf 16711950549) (lf 16711950549)) (node (lf 3293443) (lf 936825693676109836) (lf 3293443) (lf 3293443))) (node (node (lf 12550643867) (lf 117660831416406) (lf 8117504248913009967172) (lf 12550643867)) (node (lf 516151) (lf 1008926169741606984) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 882810542942093372) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 1098959680723877908) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3441021) (lf 1044942872669356068) (lf 1335443)) (node (lf 303139) (lf 9150341751067296202780) (lf 303139) (lf 303139)) (node (lf 6241787973) (lf 122604942131212) (lf 6241787973) (lf 6241787973)) (node (lf 1990771) (lf 7748263089678137262088) (lf 1990771) (lf 1990771))) (node (node (lf 1946263563) (lf 878301994170105896) (lf 9002893906963499352106) (lf 1946263563)) (node (lf 12550791339) (lf 927833887450136616) (lf 12550791339) (lf 12550791339)) (node (lf 8929206034056095482002) (lf 105015977410596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 9002893888271801679880) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 102265521143866) (lf 1098986069003108408) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 8265096208204882935862) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 138003407855819) (lf 107764957872176) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326229) (lf 7305793435686459179020) (lf 3326229) (lf 3326229))) (node (node (lf 85837127537679366701088780) (lf 9150287701274697891856) (lf 9003056051943247773766) (lf 85837127537679366701088780)) (node (lf 140750441922720) (lf 8265123247394833252438) (lf 140750441922720) (lf 140750441922720)) (node (lf 876647) (lf 936856487451033668) (lf 876647) (lf 876647)) (node (lf 3293515) (lf 8560136008302017871892) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221568645) (lf 783715955024183312) (lf 1044950569250865188) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 9150449837458353291292) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114912858300559) (lf 945832893937762316) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224480056519836713138) (lf 74770549080072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 92369916493864) (lf 127550328602672) (lf 9731956875)) (node (lf 96218744414351) (lf 954855488301465640) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916693) (lf 120952655151140) (lf 14295916693) (lf 14295916693)) (node (lf 115457138689183988937637950) (lf 9003056017858387312648) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14295408773) (lf 105564056027200) (lf 1044956066809086008) (lf 14295408773)) (node (lf 94905178124558541550665770) (lf 1008908579434659898) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369947) (lf 134148203995184) (lf 8389369947) (lf 8389369947)) (node (lf 3162407) (lf 8117504218126684389388) (lf 3162407) (lf 3162407))) (node (node (lf 6936696433977169445004) (lf 9150368766067990708240) (lf 8560280157574954451026) (lf 6936696433977169445004)) (node (lf 13222035588) (lf 115461539487826) (lf 13222035588) (lf 13222035588)) (node (lf 6778560549) (lf 1004413780866187334) (lf 6778560549) (lf 6778560549)) (node (lf 3195219) (lf 8117504222524730900500) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355835527) (lf 1008913528579162128) (lf 882796790993584166) (lf 13355835527)) (node (lf 26940786663461) (lf 6715398561528040243240) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412361) (lf 105013292957716) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 9002758780282980319240) (lf 8121147495) (lf 8121147495))) (node (node (lf 82208726765350394861289480) (lf 981880387217866798) (lf 990900775847247920) (lf 82208726765350394861289480)) (node (lf 11289920815357227327522) (lf 9150422825756193669166) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 47834326425623) (lf 882796792805621798) (lf 47834326425623) (lf 47834326425623)) (node (lf 8658067577) (lf 891789696731217932) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429905047) (lf 981897981551394894) (lf 8560226102284798001212) (lf 14429905047)) (node (lf 68723570860061) (lf 963875881695756352) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890928797) (lf 1098976173398679602) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326259) (lf 990873288056274964) (lf 3326259) (lf 3326259))) (node (node (lf 1319067) (lf 9150449830861283524624) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 860290892048072712) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 990902975072010314) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 93461709930532) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 120952453529636) (lf 1106053)) (node (lf 6509830161) (lf 981863891926204432) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 1098983321566609416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958063) (lf 1044956066809110620) (lf 1958063) (lf 1958063))) (node (node (lf 5033517067) (lf 963859940924637212) (lf 8560280133385698639910) (lf 5033517067)) (node (lf 89464347826477860678582280) (lf 7896044225443127574568) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 102158438020456222074355730) (lf 1044916484390510612) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130805) (lf 7231970428395444469768) (lf 16712130805) (lf 16712130805))) (node (node (lf 3422740499) (lf 107214598537270) (lf 9003001997752602951730) (lf 3422740499)) (node (lf 16376103060) (lf 7084387493895012302902) (lf 16376103060) (lf 16376103060)) (node (lf 136354475983060) (lf 891817740988891178) (lf 136354475983060) (lf 136354475983060)) (node (lf 3293449) (lf 846753699786588172) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 119857707188314) (lf 8560235113882099269700) (lf 12550627467)) (node (lf 1564855) (lf 8265096221399022469198) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095471648) (lf 945860937725395004) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195205) (lf 909808493555810324) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3359103) (lf 1044943972181000228) (lf 872488965)) (node (lf 1368227) (lf 783712101901647900) (lf 1368227) (lf 1368227)) (node (lf 1495245659191197764) (lf 860290892316508172) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 7986896947) (lf 666607514057605128) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887580933094851559428) (lf 878307491728326696) (lf 9003001993354556440618) (lf 9887580933094851559428)) (node (lf 12684976269) (lf 1008898681950765096) (lf 12684976269) (lf 12684976269)) (node (lf 51132995624981) (lf 122608700391460) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025499227619388) (lf 9002902895471056437256) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1243039678052057092) (lf 107215269199936) (lf 990900775847247928) (lf 1243039678052057092)) (node (lf 35737953558569) (lf 8265105215404137693238) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 122608834625584) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490077) (lf 8560172032700990390284) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736230924) (lf 6862945479326081286160) (lf 9002947967751213940810) (lf 85837127663781805736230924)) (node (lf 614467) (lf 1008923972597448790) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1004418178778546244) (lf 1990887) (lf 1990887)) (node (lf 3457357) (lf 7748515297854340235284) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 837759150552727568) (lf 1099005860212703268) (lf 1105927)) (node (lf 96218610196615) (lf 1116978477548503068) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532717255) (lf 1004423672578670604) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867109) (lf 936823494652755976) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222795) (lf 837765199141748782) (lf 936852081955274800) (lf 11745222795)) (node (lf 1071961176664227982) (lf 8265123222106065813544) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804037) (lf 134153237332004) (lf 14832804037) (lf 14832804037)) (node (lf 2105567) (lf 666609714423037964) (lf 2105567) (lf 2105567))) (node (node (lf 14295474325) (lf 116561319460936) (lf 7674728343549600366652) (lf 14295474325)) (node (lf 103916399648939) (lf 981890277923422272) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 882803389875388466) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162411) (lf 8560235083095773691916) (lf 3162411) (lf 3162411))) (node (node (lf 8117414155484147122316) (lf 8264961079325340647440) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 630578720997998600) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 1004418178912763974) (lf 7449927751) (lf 7449927751)) (node (lf 3424597) (lf 8560235087493820203028) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 107212048400400) (lf 1044926379994841126) (lf 1122313)) (node (lf 31339370061863) (lf 7600842277067709333544) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436416017) (lf 860290892853379092) (lf 5436416017) (lf 5436416017)) (node (lf 16712130803) (lf 882780298319101960) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907429036952849072136) (lf 1116999921649516590) (lf 990902974870536240) (lf 82209907429036952849072136)) (node (lf 12282388627) (lf 8265006131814288850990) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 909832139229970470) (lf 14430134471) (lf 14430134471)) (node (lf 8658034753) (lf 990868890009763852) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805747849) (lf 113260637421646) (lf 7453376426261984362564) (lf 10805747849)) (node (lf 1423205656265465884) (lf 963883575726948424) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 123160135155868) (lf 122608700391480) (lf 123160135155868) (lf 123160135155868)) (node (lf 3227961) (lf 7231871355800711905300) (lf 3227961) (lf 3227961))) (node (node (lf 1826977) (lf 963849490866438160) (lf 1826977) (lf 1826977)) (node (lf 57729796874311) (lf 891817738707189768) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757368004648) (lf 1098989367538212938) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3514795) (lf 3758489636) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 990895278289027108) (lf 1597573)) (node (lf 12953329821) (lf 6420223628153316507676) (lf 12953329821) (lf 12953329821)) (node (lf 113263322349706) (lf 1004384090159480844) (lf 113263322349706) (lf 113263322349706)) (node (lf 1958121) (lf 1099005865245966440) (lf 1958121) (lf 1958121))) (node (node (lf 13624254603) (lf 1008895937198424092) (lf 846770192460939306) (lf 13624254603)) (node (lf 127554691580040) (lf 864783492264230952) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605361377491) (lf 122606686879780) (lf 133605361377491) (lf 133605361377491)) (node (lf 17249018089) (lf 8560136001704948105224) (lf 17249018089) (lf 17249018089))) (node (node (lf 10403094675) (lf 107214866546746) (lf 990895278289027128) (lf 10403094675)) (node (lf 31339772698647) (lf 8265006136212335362102) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357961290) (lf 990896932791222314) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375377) (lf 936825693676175372) (lf 3375377) (lf 3375377))) (node (node (lf 1286173) (lf 123158389555296) (lf 9003056050843736145988) (lf 1286173)) (node (lf 35737953509409) (lf 963883578277150798) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101304993) (lf 1098983325056270396) (lf 15101304993) (lf 15101304993)) (node (lf 3162439) (lf 1044916484390191124) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 990902974870536228) (lf 1409392645)) (node (lf 1315106069458231330) (lf 819740898920677404) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1695823) (lf 891817738975625228) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 7453151213295266594824) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537279629) (lf 954870334661230632) (lf 936846584397054000) (lf 10537279629)) (node (lf 12617859212) (lf 7896134297435675148328) (lf 12617859212) (lf 12617859212)) (node (lf 64327672045637) (lf 111057050353700) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056887) (lf 8117504215927661133832) (lf 1056887) (lf 1056887))) (node (node (lf 1220755) (lf 954870336271843392) (lf 990902974870536248) (lf 1220755)) (node (lf 11511308769138242404392) (lf 7822284280641524072506) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810525) (lf 114355585286192) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 8560181039900245147660) (lf 3490079) (lf 3490079))) (node (node (lf 121508719730843) (lf 8264898028930557345808) (lf 8560280153176907939914) (lf 121508719730843)) (node (lf 1663171) (lf 105012756471820) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1004423676336767044) (lf 1990819) (lf 1990819)) (node (lf 3440975) (lf 7674737328758622568468) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2617434119) (lf 89619861930000) (lf 846767993437683750) (lf 2617434119)) (node (lf 127005875364007) (lf 8265096193911231774748) (lf 127005875364007) (lf 127005875364007)) (node (lf 8191291231262545068174) (lf 1098983321835044876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936101522781798484) (lf 1098953083654012936) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892968591) (lf 95668450951214) (lf 891820483057057840) (lf 13892968591)) (node (lf 35737416622097) (lf 1116985074887098408) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295802005) (lf 105014500917286) (lf 14295802005) (lf 14295802005)) (node (lf 2056383) (lf 7674512144379207122956) (lf 2056383) (lf 2056383))) (node (node (lf 1237139) (lf 123156241842248) (lf 7674737350748855124028) (lf 1237139)) (node (lf 7010609527555859234970) (lf 7896134310629814681664) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057693) (lf 909832140035276850) (lf 68725987057693) (lf 68725987057693)) (node (lf 3408175) (lf 9003056020057410568204) (lf 3408175) (lf 3408175))) (node (node (lf 270351) (lf 7822257235954015617040) (lf 270351) (lf 270351)) (node (lf 98531217821732469624815622) (lf 105012487553032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1044943978019749958) (lf 15638257863) (lf 15638257863)) (node (lf 3473751) (lf 9003056024455457079316) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9740205152082650513412) (lf 878297595318222876) (lf 8117414160427787976742) (lf 9740205152082650513412)) (node (lf 57728185999399) (lf 783718702461075496) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101206735) (lf 891817739512496148) (lf 15101206735) (lf 15101206735)) (node (lf 16577880279) (lf 990866690986606600) (lf 16577880279) (lf 16577880279))) (node (node (lf 114908697059465) (lf 864791194952532022) (lf 990906273405468720) (lf 114908697059465)) (node (lf 16308920467) (lf 954858784151896110) (lf 16308920467) (lf 16308920467)) (node (lf 14430036119) (lf 945860936248999974) (lf 14430036119) (lf 14430036119)) (node (lf 17249018049) (lf 7674593209172499939340) (lf 17249018049) (lf 17249018049))) (node (node (lf 87970997764232) (lf 1008922875703066708) (lf 8560181070686570725444) (lf 87970997764232)) (node (lf 12685107357) (lf 963886874261880904) (lf 12685107357) (lf 12685107357)) (node (lf 794719) (lf 114362027737144) (lf 794719) (lf 794719)) (node (lf 3506491) (lf 9002776801278559600660) (lf 3506491) (lf 3506491))) (node (node (lf 1826971) (lf 79173159288848) (lf 1826971) (lf 1826971)) (node (lf 44535120437257) (lf 1004413776705437704) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257833) (lf 990906280049344592) (lf 15638257833) (lf 15638257833)) (node (lf 3309923) (lf 111055640854564) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 909834881834975268) (lf 1597575)) (node (lf 1843361) (lf 756690504137375772) (lf 1843361) (lf 1843361)) (node (lf 5436432397) (lf 860278797688422412) (lf 5436432397) (lf 5436432397)) (node (lf 1908945) (lf 630578718380752904) (lf 1908945) (lf 1908945))) (node (node (lf 13624500363) (lf 107212853706780) (lf 936842186350592042) (lf 13624500363)) (node (lf 1400875) (lf 8043645199630836695080) (lf 1400875) (lf 1400875)) (node (lf 8929206034056162730178) (lf 105015306240036) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389615675) (lf 7674728314962298044424) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 981891933633462330) (lf 936856480001851448) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1116992771199664182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 12818251824) (lf 138003542139091) (lf 138003542139091)) (node (lf 3178773) (lf 1098955282677432332) (lf 3178773) (lf 3178773))) (node (node (lf 33537050976269) (lf 6862891436130552741904) (lf 8117513257211776352326) (lf 33537050976269)) (node (lf 96718788228421268288176160) (lf 8265105231896812109908) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 843877) (lf 1004411581708681284) (lf 843877) (lf 843877)) (node (lf 3424585) (lf 7453331363877431509012) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630683653) (lf 734172510832263184) (lf 990906273405468708) (lf 4630683653)) (node (lf 1368103) (lf 8264979100320919928860) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 1004413776973873164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 8559955857719852957704) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 1008898686447255592) (lf 111055640920112) (lf 3154255887)) (node (lf 61026184060967) (lf 7896161319033439420456) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308438262509764628) (lf 115461539381284) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007711) (lf 8560235080896750436360) (lf 1007711) (lf 1007711))) (node (node (lf 14295408787) (lf 1008911880586788928) (lf 1098992666072973368) (lf 14295408787)) (node (lf 33539064487963) (lf 8265096210403906191418) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555816989) (lf 120952655151152) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227941) (lf 8117477196528920117260) (lf 3227941) (lf 3227941))) (node (node (lf 103914386137229) (lf 7084333429808762830864) (lf 9002956978249003581520) (lf 103914386137229)) (node (lf 6778691653) (lf 105015306608690) (lf 6778691653) (lf 6778691653)) (node (lf 7047258181) (lf 1098986074036666436) (lf 7047258181) (lf 7047258181)) (node (lf 3211601) (lf 7748542319452104507412) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 954870333050617872) (lf 990883183661023270) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 8265105201110486532124) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 122605478903828) (lf 1712209) (lf 1712209)) (node (lf 16712114389) (lf 7231871349203642138632) (lf 16712114389) (lf 16712114389))) (node (node (lf 44531361882121) (lf 954858789453594670) (lf 990899676335603760) (lf 44531361882121)) (node (lf 1369121227842846736) (lf 7822239238048180518958) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 134705007206549) (lf 122606687027238) (lf 134705007206549) (lf 134705007206549)) (node (lf 1958111) (lf 9002677717688710758412) (lf 1958111) (lf 1958111))) (node (node (lf 12282159251) (lf 10939760712) (lf 7674755365147364638780) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 8265096213702441074752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369885) (lf 1004418177570586674) (lf 8389369885) (lf 8389369885)) (node (lf 3244337) (lf 882786895388770324) (lf 3244337) (lf 3244337))) (node (node (lf 778267) (lf 7600923328666862616592) (lf 778267) (lf 778267)) (node (lf 1035945575865442498) (lf 860280996443275272) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781959) (lf 1099000917913403462) (lf 16577781959) (lf 16577781959)) (node (lf 3473755) (lf 882796790993436708) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9731907717) (lf 878304192388087836) (lf 8117450189224807006246) (lf 9731907717)) (node (lf 57727649128485) (lf 7600878305864728363048) (lf 57727649128485) (lf 57727649128485)) (node (lf 123159329751184) (lf 1004413777510744084) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577650871) (lf 882780298319167496) (lf 16577650871) (lf 16577650871))) (node (node (lf 936828446616682632) (lf 954870335600754742) (lf 1044950569250865200) (lf 936828446616682632)) (node (lf 16443220147) (lf 1116988373153153070) (lf 16443220147) (lf 16443220147)) (node (lf 1761493) (lf 1004423674323501094) (lf 1761493) (lf 1761493)) (node (lf 3162371) (lf 76969572433932) (lf 3162371) (lf 3162371))) (node (node (lf 6107127827) (lf 981902379597906006) (lf 8117477227315245695044) (lf 6107127827)) (node (lf 1548445) (lf 981902372551442504) (lf 1548445) (lf 1548445)) (node (lf 1843423) (lf 120959097602104) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 936830091722620948) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 8265096187314162008080) (lf 1564815) (lf 1564815)) (node (lf 12101532530700077023240) (lf 945830694914506760) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449960491) (lf 1099000918584492112) (lf 7449960491) (lf 7449960491)) (node (lf 3342697) (lf 127550328537124) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p34146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f2220c57d088112361d8848c8b1b15dc2c645898aee16222c5c5770b150f26108907c874f0ecc1e44225844a0e9a93ec22f24f90f2e1d983caa56308c4945528187724a0290ec6f124394936300924ca4670edc91952398c8a48e2912c3b7244948ae1db922aa447160491151f5872247d28f5c04d23d50b2e1c882ca85a30e44168445d8b0a1172296c5810a590f161d983c4882b0edc20a4413876e104a22bc58508ad11562c2845488b7161422d4327871e0c9a195c38f06550cb61c7832c893f0ee424f435f871a0d7a1acc38d06b10d5e1c6835684c308bc130425d845e0972131c22f04c5129e1dc84a689430ee4250425b845e096a1f2c3b507c913e62c184f8864b0e3c1924329871e0ca217dc23305f50ab611882ac87cf0ed41f343e3876a0f8a1efc3b507bd0f861da83e0882f0edc20b4419876e1062252c3b909490e8e1c583a28a6b160429a45318b0214c2297c5810a5d14ce2c08532a3b30edc8ec459d8afe1672944c3b5256149ee1dc927a8b7316e49445205871e4812960c04b078d138602684e0a57f183c31252bd8206019412f42cd84b609842ee82cca57700fc1e1474d902e1d323ecc7ef0fb11dae40b876aa573086c08150838216491a7b7cf6f21054ade10e83a4a56b1c9440552b38bc2176434c52b180da178c1f352af81a6033c01543c387560f0a956c5b1003e097a955c38f0cea056c194507d8aee1bc42c64f7186c64aaa251c3b909453dbe7b78f71097a41f27b7c4b509623dba955c55125194aa61c880cb23e94a9e25a918ca31f12f425a918ea54b06440638202a5471bb42bd92a109061f6c3ee8831104a1f943e9858d03aa13aa398c78b0e614a36108928ca543060435084830a314a7e10d8176a4e349c48118f5f095e40922c8c5770b210f2602383c8a53b160c2bf850ea53717642fe52998c1616ea94bc38f02b60c9294ac68525271fa440ac81710294a4605b81cea51f3f548ca84b32391491e1d5803f025e491c1e144a38c8a128a846c1850166071a841cf73211a12cc8415101a1c63e1c259910089470494251528d8aee1bc42c69221073d4a2e1db85baa51316c400f826086b70e341ad528783ce07c40bb528583de07f40bb5283a4ea084c0f881caa503046c252527fa4f249f60308260a4f716042c1849ea4f317842ee86e2a4ef0a9c1ac42e9845a0ba293ac21302ed49ce1dc811b094549c69388f6509563d9a938c4b909664112937c3b9094549b62e580530be601dc3fe870f8fc61c3a935c15b065549a61da85d707c53ce679c8f4308723d2a933d179230610e48c55265845e176412e5263817e0b121aec38d06b949860c381cca4bf085405b8100859f0e44167525d8716085c1d1525b8b7e17ca92cc2cb0c27184c2dd52578456022415243a78dfa0e9a92ac3f90b7e0f0a929c42b0852107c8bf4aff95fe2d4c16b89f4a4a3494473580df1dfd494607180e51c3d493e1c686370c760d62926c22b011e0a923c9c7e30f25492e086803d096a47fc924d1f7025d1c963f18724a48f1e54393c77f0e4d491675e8ec509623a8a921c5af0d5147762f191dc88b315fc23c80cd08b1490637e8225074948fe375839c837302dc05981b900ca00aa91ec74f0e7548ee1da85850b060f9a3b0c08f0545041640e876081ff04140f580fea4730494253431f870e0c7a91bc70b0f1d48761c1921ca46b00ac0af82f9065148ce04b8414a463160c8f1802b0306080a3aac8310ea9069e2bb858f034e48be3f3872b904a1caa916cff920ba09ac73a425f845e097a915c097082d477611791dca4530e2c1d3522782fa146a8f9c58501ae47ca912c0970831488e35184930a6148863c387ed8fde1fb290fc387065e487610883a083a316041c686a70dc5073e0e781e703a108ee2e0823aa437062c015521984d6485e11c921580ea484e39e870b903e1c2a908c0fb0109483e07d80baa41b014c03b520b850a08e2904c27f0471481e0cb8130847b089c11e52058cfe059c19452038c3a185c3715201896a043409851ff8b8a08f28fec20b03ca163439988310fc947ee1d8862b021a12328fcc13123ef1d04391c8030e4547d630782ce8ff71a4434b86e2822f0edc04f8416822b045c08a82028e8f1fec3a351f38c2a11628f8c3910599474e2c2861508b906e60d881b90166080c08a822f017600ac0d881b923a547be0ad81768f47161422c47998fc61e623cbc81d0f451c063808796800b001400085cd04911fee40e87f88f5f20143d744e1876613823a7c81d0e9d1f260ae82028e0b1c143e44007800e00043a9c5cb07a91c0e38187fa8e931d2440f87628e131c243a947a7903e1d22270c4e107910b261c882c88e131c243d351ed8e92207c3a851eb89ae47a61d983c8a3cf20743a343c787660f1a8f2c7eb0e33201438c51e382c20594015415f82c6057c01551e182b2055c01543a587160e928efc0bf05ae03ba8eec06d04c1476e3b9883110410e7e1c1839ea26f476c8918423226d476e212842d223947660c281890831475e117801f0b62098a8b5c1eb03e6073211cc2270471458e36886c9030e0d6a8aac3b7076645548b1842122d527ee236846f08c227ea8eac06523a701a410143cb80960f2a8e8d1d123a600bc0198ec8a3a7474471780391c3547460188037007a38728e7c2110739) (ReplayFast.packedGroup 6 0xd9c97e53bfa77e4f04808827d218d4f0614582851fdd4efe7358e8b04fe391a9dec15f00560bbc19453bb86f60e8a9dcc16709f14ede34e92f2a76b19a434353b38246047c1014a638aa6155429d8a62a763053c0e34a5b8aa615542a68a5aa75f061c1bb81c6a65b1bac34e854726594eb61c6818704054eae35285baa753185406b845aa74f1dd43c152d984224b629d2c46308e211b44f553a38156081c238933f028f479407641398272051c0155361a6c203b29cac61527294e8615992c4a73f1a74359539d8f721faa930c37924c14e6e2c6926b0d614bce37492f2a7334abc167539787720edc297539581ae0b3a993c18703951ef699387b68e671ccc3de5393831a080a9c8c6c90d9a14cc9c7c1f30f454e3697d81aaa7171cbc3bb52fd82f61a7c97e81aaa7134bec3585387855247c29c2c3850ee61c1c1a4815105c60ca29c1c1f30a654e0612682cb05921b649bfc1f906554ce61b89338a58b035c9625373a6e60a4a9bec21926694dee935858ca6f307cc08153778312158c0e652d584224b529bac0c702014dce081829d019217dc13185bb0cf247fa9b8c58f23ca4d0a9b7c7dd0fcd4db63bf851aa6d70e7c0d5872f0f0d4da606080eca6474c8c1e15339a67a0a9c1d281e703d64ce29b3c6d5260104d609a81c6a6cb0a7c99bc17b266d4d8e0c1818500554cde1b39336a6c31c6439a535f8fba1ed29aec5d70b754b6e375836525b53c267848f0308423c129adc6770dc54d6620293578c1210fa9aac63f0dc54d4e2f993518e061cf299dc18726754d3e9a7842d084a43629a7d0df084643ba9a6c17b06c606aa9a5c3690dd60e7a9a4c79f07fd4d1e103933f261b0d9c98653458e321fac2c55343817e0b5c07653418fca162a99fc5570dd2163a99ec2a70d921b341ae81f326014cee1539339a6021b541ae53378d3e0d2a99ac6f90b394cce1de917a8f93160c3e453318dd64cb2997c6fb0c494cb61cf86b32657200c3c147a18f421faa0a0c141026a00aa994c5650a1d4c9e3ea84eca64b02f40ee92e0a6471d143ca53218106086c985931f83f205da98ec6a1080a146a98dc15f06554c660628440a62f1a9c29a5315856a03fa989c0b5016200aa988c5350a6612442b9530f879e19b40aa84eca61b05ec2ab820b0fce1cac05581aaa617020c984c21b01f94c1e0ad8328a60b0b5c05f92daa607012405d52db873e4b6c0765301854e47c297fc7db0e514bf635992fb8e6220b297cc26b01cd4bde065925ea5eb018412f52f3a4da163a978c5d904bd4bbe30680cd0c4a4a9422d52ed831214ca975c4b523094ba62f183e4a5cf1a7428d52e58efe20aa971c1930d4e14ca970c34b053e47c296fd2d925bb1e1c3f68590a5b71c6c3c352d98de20e7a96bc0cb258d4b56378839f25a748842c752d1a1be10a478452cf835648bc2c752cd879e0ffa965c05f010914660be869d09061462964c0cb054e4b1e30791f0a58b18548f852c38c120b12952c5d70bf94a8e38c872ca5431c143c8527f8846408293bc58d24db1acc935c8030fcd498e8f280ee844b0e2c11252598f0e1fb41e452558fe61f9210bc2172451017e02e805f0405492e0068736a47f087491452358c1a116a913c69d101d487e3068624a4331ba42ab858ca42312c47be52098c1e0b2a3bcc7790fe106e602481b8a3ff0e3c91a51fd8aee47f2166c22f0599477e33492a2a39f0e3c935507d8722496241bc3f324d920d6117927e834f082c0d3483380664862418c581254920be2bc92a0904b00d492a48238712498a40fc39124ed20761c1923e902f089c92547618c021d82407c579244d1d4e1d68752901300f48ff48058b8a08f211dc22704751fbe378921e8fc7010c908440f8b824822172c22d05c908d6113823487430e0c1d042a584560a92151c22b05450ebe1d7840e8fc308348ef458f8aee163a1e9c3ad07a50f5e1d683d686430e1c190424b8452092a123c229048d09261148248858b0e241624347870a0d1a11bc227046d0bae11682ea85cf08b4173478b8706473a1cec38307390e6e1c1839a89170ec424543d5875a0f52243c3b1090d123e1d8848e89130ec4244451b8af2146a21fc57d087d145e2bc85168e671e2c39947898f161e223bcc78b0ef11d6e3c5875a8e3b1e2c38e41e58fde0792397c7ef0e5d1eee3f787ba8eff1fbc3f0471b8fde1c6a3bec77f0ef91d163bf87448e231dfc38847678efe1d9a006c7e300191c563f187148f971f8c3e547b9900a1ee23d0c8050f411f3e40b87ce8fab205c3ea479f902e1e7a301c8250c05200e41288228fbb20943ee47ab904a1eaa3bac8250ee91fce41887f28e0f20c438347db90621f6a3e8c8310fa11ece41887b28ee720c43b9476990621da2400c80310111dee401877a8ee3200c3b847c1901e1f023d2c80f0f491d7e407875e8e27203c38947bf903e1efa3b6c81f0ed91d7640f875c8e73207439c46ff903a1bfa3e2c81d0f891b1e41986c68fef20dc36347f5906a1b1a3f9c82f0d8d180e40086028b5b1fd42d647398fe616b239bc7f70b59079639b81e48e6b1cd40f247338e720792383c73303c90036383800c8dff1bfc00644dd809a13748f4434d870a0d321a2c38506890d261c2834886970e141a545198af21462274c57b09d113ae2bd84ea89db15ec276443d8afa)) (q (ReplayFast.packedGroup 6 0x6413144dd895247a21b5c36b19ca501c8f58c6086db006405d436b86da33eca038c6106d610b42108c1f19de012404b8cd717b602ec0df84dd19c12f6e64a836d19f61084677842d183e109c6798cd700824d743a1870f2456110c67580db01f62f6c1f6805304fa01d2265c74504790db62658ce506da33cc1b58429183e0ad46708cd709bb0e5466e44cba80e1374630436d86da187c680436da80e31841b58c950dae07d42e084cb19ee0ec4269859323d63394020823d0e761d0c39e81050f261c0c1b684b11a060c0c1808cdd19c2336414181130c660bac174833d06623354a0f8ceb288614d40a1856aa887110c08b436da80e3184412836ca87b4c8c11e44cb992a1704a038c6109ba3394020823d0e761c04265811b0b2650f4a218cef0a3a128427284ef082633ac21b94498b960f4aa1ed40718c20fac1fc8ceb17b6506c2d7943ca887501c6308423183e50be0e08572a82714749125407a85e501ca098d02a87b0fac675943b89de50e603183e4a80f3374a03873d0e0650bc2548c95287233942e384b319ee18e4a2486611a021a04141941f19d613bc937801b07ca17241de85f2a873509ca17d43b192a00f49249407992a00f411e85c719ca502c5ed8c95280e4fbaa15d24904790daea178ce1056a307ca178ce106fe50e41b58d01192a335c13f85c1285600f411e873f0ebe02ac170543986d6340464a8cd704fe0e2c14a8a1ca85f50ac0948361060a50b467b942f192a0dac68085c1285600f411e87430e4a50ec60f819f025550bea178d03192a0dac68085c1285600f411e87430e4a50eca1c8131096612bc672943f19f550e6a178d03192a0dac68085c1285600f411e8743034633eca1c84b3287e3392a17c361285604a4324830ea857318464a836b1a020e341c58cdd050650bc181830119c23364a1e8a89067a05cc66a82b3285550f61b58294a85f32541b58d0119ba0a0c36886dd0716340c34c8683052a2a8aa08c1fb03da05da1b5c36b192a04a4a1785c70b8a33946819411287a510ca2581ed03ea4b040e4544b87161354521544383da07d41c5943f09b6290c1bf81c6a87b3254a1785c51a06171c672836b287a33ec26d83c4a87b06840d1943ca82312a464a942f0b8e5042a20c5930ad550e63929438a85f51041b5942f2886340aa24c4a9096633dca23c695288b18e4330544389521a54330863919ee12cca085441992a0dac01e823d0e861c94a1d812ea87f136c1e5543d99c20ad460f5439a87250ee086810b19ee50b466c542f992a0dac01e823d0e861c94a178cd90216504ca1ccc95286f00f4097542f992a0daca16881719ed50b61c6838f166f049432282fa86d73184a16836b0606340c64a85c519ba08f43a08771166e335c13d8338a857335c66e8293285d2cde1b583031a062cdc3288cdd192a0e2c66b827b283a2a9259bccdd166e134c26b8cfb19ca0ad42168c1e966f0e3c1c58b150666507454d436b992a0e341c78ce106d6336418081191a060bec2e28627285650b411e8741100250dc59b8654a85b3254016942ca8570e341c7811905f6191467b83012856340a59bc6ab19f60e341c5865109a62cdc1b38143148550de1c6838f02320bec3228cf70c4e32541808d030b8a195ca15c4b123d633921b6c17317b50dae1c6839106d60acc60f82ad013e0db4677535d992a08d413d8cdc86db1094211942b19f50dae6709437008a32541c681ff0716335419e891112260adc1b683c719ca171c020823d0e761d043a781050ef64934152836b19de002c043819724560bac05d862726ba4ffa1b6c33d192a16842d5860119de025c20c836d047a50b6020942c86db1cec3a081050ef60bac1b5836d0226157c67b851d19f550dea1b8cd68eb71d6c3fb5437992a2f6c0ff81ed071609f4a1b8c1f01fa037414989b0a86f32545ed803304fa08d43a0877b0e761d3c67081ff03da01241598cd5067a0dac926819719de025c91580bb286b11ec08154318c5a042ca18943385d21d94392812ea8630ccc95ac12f256a1952a17cc1f03fe07b41c58bdb01fa037414389b0a85b0f1c672542b89ba3392a14c5930ae51c4e389873ea84f12a41e25425825e47dc11d5423807a508609791f70471507e1f585cb24b550760b98292a83713bc93954198bae0f92a0bc6330226122aa0ac4d5074d504e25484bd28230f14672540f847a1954a06c8010e81502e02383c6a81318b432a540784fa335aa02c6392501500e1c783912803018412d53ff88f648d29fec3850d3e1fca24dc5af07c6126a9fdc231045e0b2a24dc49b09f14fe648c89670d4206041a653f78df648fa9aac64326a94fd634f86b2a7e7164c23f53f185ee049c31c830aa70f00ac9579386a7df00f411a53ed8156081c0d553eb8df2088c23e859ca7d319a43425357818a4d5a3ebc0c10fae1f443dc87e508821ae49e853e7843a0e8a9f2c033050217149f1c077242608e29f0c1930d4e14c29cdc6e927354f7e06380c900554f760c2818327b701fc03c802aa7b305ec34f8348a7af1ba429e858ea7ab14ec202846323554f4e37893d0a6d3083c2359368a7a3083c2398590864319b40aa8320a79f08849e053cd8aae06aa9e5c55f25f94f2687483ed21c14f1e324830ca77708849dd53c585023ffa9e1c55725f94f0637b9228a5fb) (ReplayFast.packedGroup 6 0x2eca148102981335ac1c7839124ca347c1488be5194601041328c951ae20fb42ec8263009e171c11c87430e1e01d4072861f1aed20de1c7839124ca0a44a0847998f321cda003ccd5000e1d4e3a985c10b7e32aa3a9cdb90b8e332a003ccd506d6001c3a98db91b0620dc13282812806302241bc041192a375c11c87430e1e20dc6048cf780a62e8e1f68076906f010411c87410ee21d0c64a838f0722018413185af17461b8436886250e4a010467b82b518a2496c70b8837085a383426984c11a05496e33084d1085a383267bcd9528ca198425484d9098a13446468e051c1a04340d181309747350c6c186e10da21b7434086990cbe18945d1883798a220dc6f59407056e10b41bf94291c192e8e15a8d95072a0ce241bc6e103fe100c210842308ba383462880fb27e51d4e1b58cd5000e1d4c3408ba3283e2e8c64a838f0722010411c873d0e0633dc03788370b920a7412e4cf7a84a17ba41bc0410472513c39e8bef0e060fe492d475386d63354003883728a601043a982390e861cf4387870319ee0fe40208c95071e0e44a3185c90b96098c6b8804f27c9518e1fc925b0d0648346b84cf7800e01043a982390e7a1c0c64a94250bde17c434183eb1ae11d4e02083ab044e0e341c7839104ca0a1412d940319ee509400c8be3055a18b45ef823d0e761c0439c86010ea5514e66a836b28c608dc1b58c9519aa366c2e5873d0e06514c2f75465861e101c18354538d0635aa5f9cbf31019507e64a8d9b0b96514a6e2c7030bdd20de1b58cd5000e32541c78391106e37146cd8dbf07e62fa4a01806104ca098c2d78661046e12a426c84c50e8631c46d58725007a376e086812e9b8b32541c7839107d60fe46ed8bef00c2098c2d786610dae07d426284d10a6237442168421186e48946e2483786d6335400388370952507ca1ec0412879507e66a836b283e518e132828528062fa2a0fc36b192a33546cd85cb19c208da41bc36b19aa001c5d1883721071ffc5f9c745046d2e8e1328283050a500c5f24b2982e62fa241bc36b192a517ca318dda880f0e341c7813f82320bea003ccab106e332c09f8007192a32c46519463199e1a0ca0f8265051a500c5eb43d7865e2ca2116c303199d001e64a8cb119960fac3fc87fd0e021e4c8418c5b045a33141eb8ccf096e0f0c01d80070842306421b922b19690f5e64a8cb1071e0e448eb822f07ae0f0c2558421085a32fc65a8c190c72046c04b80490b7600ac0278bf287af3254658838f0722000401d803518322f5c030826317e6108465a422d992a32c466583eb0ffa1e4c8418c5b0ff208b4a318cce845b1c0464a8cb107d6172c1d586d703ea0e3c1c8822d104a0f0c5eb80010076001c03083d71832098c65184e50b5e2fcc3419273196a14d42028ba2845b1c041d584b1197e50b464f822d0c5a1ce464a8cb1071e0e44a3282630b5e49cc94084e50a3a0f4c2038cb4a8cb013c00c83d5086e101c20b8cb4a8c70e3c1c886610b5e097413180610539420e01f83c319bb12cc25e8cbf288a333a09fcc9519620fac2e583ab071e0e44254908304ca33745eb806104c651843fc87fd0e021e4c1e18001007630645f98cb50842331409f803f18b504fe1c7839100c2098c2d791d7045e0e34022813f00560bec64f822d012a326430087390c5a137c667546187d6517e2e585f0a10712a467b8c9f0292420c62d4cdd8b960fac25483ab104a33743c748378d0232546588ccb0da21b7465186990cbe196c286850528be2f5c01a828d106d517e64a8cb119960fac37081ff0da2500c0b9808304ca316ca0f803f0ffa1e4c31283c308fe12cc25c845d197e331428e849ea8bb0fb49f2545b897a420aa27c041289e08e2a2ccc0f0d062f92a2bc03d05024f8aa2ac68328a708dca28d3510bdd513e39e944d8e06507aa25d323047133de1c6838f0722096c12e801b19ed510e04a82ac97e71724915843707a91d4e64a838f0722096ca01804f00322fbc5f9841707d610dc3a95425992a0e3c1c885c90b96098c0308bee8e231e54388807699df00d46774d5387e600cc6a94cef87e6014c6775407871a0e449d2c09f05594d761fc8d52a6a71e546abc7450475354e02993e29a2700cc11d4d039c0a205c6464d018e721cec11b4cfb802647a267bc5af05f533561b583c519aa0f1a679c5c126a608ea677d21300ed33ae2be80c503c93366085942499ab12a464a838d071e0e440078011002600b402680470096096c13182650b5e17242ec82fb19b233546eb8c771962354c2e0810b04721d0c39281310342133c6e84cd599aa32345e98c5b0b820fcc11c8ce18e7a337638185f099ab0e341c782fb095233545eb8be3021608d43a18725026206842678c0299ab0e341c782fb07220ab466a841919ba10940458ceb19c20fcc2678e0c99c3089c02983ad071a0e3c17d8ce10e021bfc1eb810d021613942538d5c99d7133c6624cd9871a0e441568c51186e2f3460c8cd907e6014c20b823b086e1cec380875299cb1f2c3a14ce18e764fba66ecc7b1b8a344c5f98cb51aae0eb4115808900a6042c66b93ee99b331446098c37185230f45e68c1918460eb4116810b00a6023c11d8cd7801a1d0a4fdd3a513f62dcc23289f299ab1b5c0fa84c3099e14c264ac38f072231862f1806d04c5307e01e942497b7))) (q (q (ReplayFast.packedGroup 6 0x8e46cac2671a4d352625a810d2491351613494208bf3036c01e80071b7e0bfc6b58d8704d208e439f875f1a4e0b6c2fc4c0f80a201ca1b5c36b0bf33354685436b800e349c133803d285a36ac11c873b0e9e08a415d87611b42205c04b83b71a4e50b411986d7071a07d41c78391071636fc17f863b1b0e0bec6b5922500260e5429885bb017629ac2fc85650cc10a665e9800705fa0a646188d6b04d208dc39f875f06d50b6e15d839505b50dae6938cd51a16361c003839506d50a660038041053220343a2823917cb099c1348d1e853305cc14c4771800e0e441c5839505760524576436b85760b7214cc04105fa101c3138301285a2f9411c82990e821dc41b58c0f1a8a12c46c78339072a34e26a2c04117ca08e43a087711b2e0ce41ca8d44981f01045f282390e861e4c1e186551c2e303c1fb861f1bf90dae203862705c60dac6a4865497cb001c134826b17c90a6634082fd080e189c2d78301285a3724003823f071a381470b8d95053212c432b8dd102920d945464dc9800e08fc6e44dd18716052454d4dc9852617f26a4d42d05c60dac2588d7a97a750b4003826d1a9201045e98301080e189c11d87430e821c3c40081731b9201441fc80769b932ff46079459190b12c432a4c778d0619525e9cd490082001c13685e7285a08fc1c6838f18ee32146098dc90962324431d82fb0026006c11d873d0e06375c5e98dd1000e38362e685f09baf07ec0f6806f02ed372602083ab000e09b46e48bd326a620926e4c041000e09b42f3823f071a0e3c0218dc9192218ec17d801b04761d0c3c983c31ba30fd46eb8c809b9350b4642862b0082001c136823b0e82200432a868318d931de6a48041000e09b4a16838d071e08ec3a187410e4a200463b84bd1bb604bc6bd81070d060bec313865498ef0104003826d04761d0c392942d18ee37246224dcd9ba20bea63bc041000e09b411d942d1b9a31dc009801b1af638345fe805107f2515a706c73d0e06001c2e685f10bce001c11f83f51be6375e07d829501093746083812e9b9b1d0c3928dc9821a12cc0974d49800e09b411b8c310e761cfc39e91e70ebe1c0c00385cd04da335468585ef1a4e001c2e6826d05760b7412383311ad534b668582bb1a4d33561c68391288530263418ad6979b2f3401a802f18612f365f4803b17992fe6611940718792fbe31c926e97c713548f4470d821a480432b854b09190dae6c283011a9106fe1c683912849001e1b5838f072233540039265052230240df88371b9a1c345d1c041006a2f5a386c38f072217641318019001e49941488c95174632c464d8bd7199e0fb41818ca7072a2f8c38680db017607045f7470d871e0e4493282910bb2098c5eb8c9519620fb4027826500ea1c343af838f0722499464d826505c12fbe1c7839123ae08bc36b81f5198a108465a92250a622f9e31c85ba97c7326c1ca8bd703fe07b41c580fd28c627725d1c5c7071e0e442ec8263009e49941328291192a08e43a1870f17c634b45d18be097c7171c1c7839124ca099411c87430e1e0e3c1c885d904c6013c9328265192a2f8c6e4807697c70e3c1c885d904c600649328291192a2fbc607830117c60c0c5f3839517f22f9c1c6838b1ba22f7c19e8b349ba30e341c882ac9b9b0e3c1c8926504ca0a4464a8d9b19562fa401982350e861c3c90683f10c3e369a681c10d18ef0e341c7942d05f618ec704477ba88e0c2a1b7c10b021a327ca168cbe837f0e3c1c885d904c60064027800f24ca09941488c95037e0dbc2e1877b19622f5c62d83ed006a12f43bed20d246e0f0a3bdc5c3008208e43a1870f0e4a1dec06d807317a612f4097810b021a2f8ca168bfc8ef7170c02082390e861c3c392877b17a612f46e6477b80ee375c1f680bb18ee065c25e813286df32ac5f48d2718e2171401982390e861c94387807301b6037461880bb032e205c0958dab021650b46a641bf98120e3c1c885d904c60064027800f24ca0994148877d19562fa469385c5006608e43a1870f037e01cc06d80dd1862070405d41bf8b8a2fa401982390e821dec3a1870f1a4e0064027800f1b66340c03980db0176065c0df836f1b0d340e2e28be9006608e43a1870f1a4e013c61880dd00e5300e044808b1a16501c6d0477d871e0e442ec82630032013c007926504ca0a4464a8d030efa12dc6628c0328ba37423bec5c31b9a00d46e483c31c1a1e5406d87450efa514c11c94639936037460c54538176065c0df8239194e326c662836f872a1aac1b74dc987da0fdc30f8dc89b9b170c5eb8bef008208e43a1879317f20f0a681c38f072217641318019009e003c9328265052232540ff81ed1a0637340e080bb0206507e2699428a7cb08e43a1870f00e5383601a8e0c9b9b170c6e68cb119362f5c60c803507da0374706c3c3246e01d26e6c5c3008208e43a1870f0f260f0c6eb8bef17f30fa45fc4d038b86192425484b11a0638340e1941f008208e43a1870f1b9a4f945fe5425855a0ada6e6c307285a311469c8dcd01ba0fb403a4dd79bae01daa0fccbf27cb50b41834e0d9c1a3064214925b8c3e32ea706c5c3008208e43a1870f1c1a4f945e6842917f3187c5fc4e0d83fe07b407e86e11bae2fbc5fe83e917f2164c9f9856b0a3a11726ebc07307da34b406e8c369a0712a40ff81ed0382) (ReplayFast.packedGroup 6 0x1cea123c36f0e7608e42d1859f05d21d24123436fa3ce04141b742af855e34b2160c2b518610a8616d810f056a304c14c8c2905420ac461142a182162edc2e3804107561dec615800704520e341c0838f07220e2c189826916222b7c58a823906860aec16082a106fe1d0c0068a391656015c104934b0e0e1e023bdc10b0b8e010425984b9097a31146258c570c7230ac003831304d208e439d91e7020a1e5c17482e50b5616a4123824b0542013c02d8c3709de0f8424f84370a2214741d78c3c8ee308249b5476d8216171c020942a8ecb042c924471182261c423b1c5c7008208f2388c633091917e6003823904ce348a19bc33d1846042c1d5838f07220e2c1b383631632021e579800704520e341c882430dfe021c15642db85320c12116c7891035043e14c8cab1946306408782db066e32fc25984b1045a316a19bc2db0952327c0038313047e0e3c1c883370ef6332c1578710866f001c11f838f07220abc64c8c9b04de0aec0b9829314cd0b6e2fc8c9f000e0c4c1c6838f0716329c1828337197e0ee408d876305b632623b1c049000e08fc1c7838b046202540158c9b04de0e5453d807d05250cde00383130c66044c17487630eda326c1378395066d1c4613b8c9919360a5415d8a668bf31a0425485f919ba316a2fccc9f0bf20ad418345f999aa32640038313071a0e3c1c58303194e0b6e64d833d072a2c3a087cc9f000e0c4c60c86d703ea043c2d185c3199e044462d87710bf232fc26f8113198a14c417492250eca32d43e5851309190446085803f2865043e64f82db18b6001c1898c1917762b9400180090222043c0898cbf0e2232ec5fe84c707020e3c1c8838b15be2c544e680bf05ae08349b04711800e05cc5eb827507ee1c441e14ae598b6001c1898c1915ca2f9400383130c5a0ba43b281050f96201c5e98427083612346628cb5282632fa572cc5b000e0c4c60c838d071e0e441c58cbb17fa2b9465f863305d20414403814915be273458a8b110bf202fc16b820d199e4b6c32b4bfd800e08fc1c780fb19360a4c137814915012f9666784d90bf30e341c7838b0bf12f4e28886570a8e33140e084d30ae12b960038313071a0e3c1c8838b0ee2333c31682e9020a201c32b84c715be273458a8b11017e0b5c570c20d25b51dc61c6838f071613342fccb1516220c0c0a18ca706c628e216dc2db183116962eb943a86df091c2d482e885b704a415a8304853350b414c8cab183232fc16d8ccf06020bfc62d8ca3194e12cc66a8c9906de326c003838d07220e2c15d8395080f2b84516836715e50dbe6538cd5193207b40fa81cb1946001c1c8838b19360aec1ca84d115d90b6e14c8c1905b6335464c42db853250b465f862b05b6306465584b106de101c62d838d071e0bec083803f0b4a4894288848d0b5b1f34393812e8b4b32fc258862b0b4a195c1d5800704521b5c0fa8cb50a6a18042fc85ad0b9a106c92d8cca8bf332d401f87230e0a04c424681970a9633142b78593083632ea2d2c4b10c5616921b7d42d197e12c43158cd519320dbc2fc86570b4b201c3e2848d0a22489465a808f0c0216922fcd42d197e12c466a8c9905ee16d4003838d0722326c15a82bb194e1aac66285f9011e32d4912877106ca0da4572856514551dc61c6839107162b8457683670aca28b22fcc00705760eac1198229071a0e441c585f915c20d9c51681c1016602e462d802b007e04c402786ff0e3d17e61ca8ca286df50b41b78c5b05fa328c6538cd5193232fc2588771193516963a78cd51932001c15182bb19350dae8f3824885b70a6416d85c319550b6e14c942d071a0e3c6558ccf0c760bec1808107197e316c259803f0b7e168c2d2800704520e341c7863b05f6006c17f8ca71996306466a8c9905b61c7c3e2848b091a13942889225196a023c37f805b283232c216dc131034637446624299800e0a643a985c70b8a36fc180863b1ad631c4134803d1a064fbc3a18725025e12a46c24299a85a001c5e9829906d6010416d85f9188a304c08684b31a8a30aa2fccbfd0bf250b470284b3021a01040038d451b0517e66cb86810bf22f94a168e091afd17e6020942d071a0e3c25e85f904721d0c3a087251002195431382fb020e481c63645f98082001c11482670bf22022704c4b30d2a38226cbd42d1b2e12a425984bd1c12373631d86609b2f37346cb4dd786fe0c3a6e6c649181d365e5f28d7f8082340ca104c6d8026008405d4be597ca001a5fecc8d056a0c3c1c6838f0c760bec00980210d2a02ec0f681f51b92072a16dc36b053231b45fe8c1305b6303e15a830e85b7001c13480db00820bfc11c8c6f0e7e1d7c63382db19aa31925fec00718da09a406d836b00822f4ca1682390e861d04392870f1002303c5fe8d7f095212cc7028e090c76361634a86609aff340c00380411a89340e0838d029ad30aec16f4bfda85a12f46b48ddb17f935ee1b38b0e9ad312f4a168d7b0c4e19543408d691bb638126bdc4bd071a0e3c6e64d69897a0e341c78083025e041c17d8d498b5e17f2636c36b05322f4c6cb8c6d008250b46c18d7b021a12cc6a48d850c760bfc11c8d690e861c9409881a31afe374634a8dc989a219826a4cd490471365e00382671a3d17e66a48d3886d70a645e9942d000e36e46188dab18e200f41b585f91a92)) (q (ReplayFast.packedGroup 6 0x1dc027829d04c12fc62c1858507bd2f762c1858517e24a245ee4cdf9a06372a645c5830b0a35cc9448cde9843160c2c28c2097cf0104a2545f38b0616146ef44df97aa35842c085f3183a489427084df197232bc2108cc88be72f5462a8c8b17ce1a042e084e11b5634ac13f90830be52f9e645868117aa358462a858117ce4894678827f0506137c6a08581244a10846ba4cf18082170411c873d0e0617cc67884df08423642704c05127c5322e5ea857f0b0613642874c6997ce30d260bc4e117ab358462a8c1718be17045ea92c118ea010464587950e8a103c6344c8b8b0248946458c7e97ab2f549608c7499170f0c21084a9181a322a702c5c104fe17c25f1c04b17c5363e2628c2698f318ac32a483380a220ca5eacbd507d631e26b0cc131ac2363c26984df197d380601c840e9bf705cc5f64ded8b9a014413c824897f70fe41f583f51b96329c5fd4ddf8b9a172c64bcc97251232ca6dec3b1096220926cac2110de249641d04d8f9ac2363c63f4bd58b0616141fc83e100c62f526c7cd8f099e30326c7c42318e935866c78d6098c7160c2c285cd0b96318c9448c789b1f363c6ca84d7197d36566ca842d1b7933c62c185850b9a172c67892891b8d1cce399843e9b7f16fc1fc82850be536f62128da49b57160c2c285cd0b96365e67492891b3d341e2c185851a0e4a246ef4c2f8b0616046174d959b2e37a426b8d949b2f37a46ca804d809a47a265fc6cf0db632fa6c8c5830b0a17342e58cff251237526c7cd6109c2363c6c88d95884636da6c8c4251b1d30060b98c009b1f37a42168da49aff0e9c9424d619916109463f4d5d850608ea6a5c5130e2135162c08585246534b62bf85810add345e07d847e9a27012c26791e89a0715fc2c28c45988a11fa66ed2930d15333e2638c22998b018c91d4cbf8d324a72653c5830b0a2fe262acca718aa32fc7088cc51b7a304c6f6857f0b02161420d8dfb27e602dc2b74cc5899e30347088cbf994e31546098ded258210846de44df8afe160426f8568994f329c7088c131bda108c6de8cb5899e0f12653cc13084a37b264fc5810b0a027c20a4c998d72163a63dc8150d1531be2c1858117f931ae0a781ca98cb0ca419582f118b709542dd4c45840207bca0592c101f930f60ea8590986f0f8400783c6985f046c2534c238b0616046114be797ce3152613c63924f5308e08d84a097fb0ee491c4be797ce307413f8c2697cf308c5fe85bf17ce1e543a282391839308661d92891841308e0208c1c97cf304c5f38c4f181a12a426983c3007e305a609c5810b0a104a606c57f0b0215a25fec5830b0a0fe41f58bd118762fe603183e097cf10842168c3e97cb1ba435a47778d4e064c1ae419da69e3c220ccc22f0529054e03692e881870f14061819d008e0134717810d0c5612a401680110332393420c8511091a1f3439381528333011c0cc4153a40206840a9463188ee18920cec0c3102e06722d5c05b049106762d580c30b8a18ac1e284a9008e01340168011047a1cec3e2848d0a22106471b85130339132e26587cc8b57030c1e284a90c561714016804d008e043411e87411002195471886831c7e133c71e861f085638e20cec4cf1c7906662128153899e394a061c04717fa3acc72b8227009a39040868c0d18220f14254802d002a00441d983b108321444609874f0f8a123424485ab0b46189c5f285bb1d320ac4734808924ae0a8c37f80c317f2054c7638be70e861c94098819d033207943bb863098270f14023804d1c820434016871f0952304c0984bfd808e0f142128bfc8c6318c43198348982706845fec4cf1d892fe62ec85d71cce016c7574be78b8208f25f2c19f23f208f25ebd35104712f4e37986e2977715a40c48572965715a42b98b11831214d2587c2851a252b96004807690370a1411d48098b960fcc02983d48f97172c1f985f28edb48f4152474b844e1f343a288088bf319fc9dc44c98032105a1b7c0390066388219bc2ab031e0d5a175c11305d60dbc11e42e784920b7c3af874a85430a8461442af84ce08e2150c2a1060630ba150c0410b8e08f439d874f020a0a841578c2323ce001c615831304d20b9c17485a90c4e18cc1258c4500b6506c61b42e78462001c0048113049631142e483b917cd0abe003833d055e0c4c61542af85ce0b942d5800b05490a8626684df188a312c319811308420bac19e8bf8810f043c14c82a109520abc02085c70eda0c340438c29182630bc085823d0e761d0c08287250262068c19b8c4b05d613243198c44810f206c2e380410952021c63785f902161cec3a187c50e4a04c425484c509a2363c3e58d90810f01042e3823d0e861c9439d874f1036021c66a8c65067a493463d86d703ea13142688adf8a624892043c105075612a41c8838b021604c40d184d1098a380431982eb05d20cf41b38363010e345a40dc5c7008231ac6a5823d0e861c9440d81a309a2358240dc4a9026204342628d5c8f971524388476d821e0abc15084a905320ad4614876d18251dee1ce822d0d0d0abe150810f0532001c6a68c3118e20abc16dc3131ad50abe0038d95021600f43a48dbf055e361c11a810b09521cec3a181050e4a0ba40988633034636ac2648db2855f00f40858007055e091a150c2db05420b023a4c5c50c5a08e4174836f820a) (q (ReplayFast.packedGroup 6 0x17cc24284dd17aa137c1f98dfa89bb12142f98caf0b82363c6d784dd094e043440d8c3517a22f5e01e91f904712f462bf8581032e06846db84d10ad9206e2f98485195e00f46c78daf081a17a440d8da907de2f5c695481b807a0434113879517da2f4439d881a97a310340298581244a36941d686ff011e2afe1598d0c8f2b15fc2c28d168f1b0434a11477d9aae1ffa242c4d5090a179c60b44dd8be61374141828d195e50545ec45f38be6179c5ee877d157e327c5ee878d0be610341f585bf094e00fc08683c30f2a1c9c3a2823917e11df620685bf0bce00d43be8d6126ba30723bec035081a0fac2df84a70ef92afe20683eb0b7e179c5e88bd91ac200dc55f4bdd97ba0a0c3c685f3081a0fac2df85e7183a358401b84a7021a0f0c3ca872717e304c42bf8581032e15bc60e81a119912f762f9840d07d616fc2f38ca5008230b46b084a707861e543a28e011a412afe253944a8f1b17cc20683eb0b7e363c2f38c491ac200dc25383c30f2a1d146618e011a7917ce2068d8f0be61e34253803f157e34f41f585bf07861e3c38185e9051217c255fc5f31b1e35f23c6c5bf0bce2f546678cc31afa0104141823919de30022f9c40d07d6179c26f840d07d616fc2c084a7007e04341e1878d0f2a1f1439387450262065c9128d2d157e08e465c8cc90be6352c17f8ca0957f2afc64e828919492afe13f82831a4117ce66481a319511376690827f1949129e2548bdd184e17cc2e0840d0afe160c25384b31afa0a0c55f44a7895217cc01e85c109ba15fc2c18d6f050608e4253873d0e0617042f485ee97bb137409485830b022f746e184b51b5e0ee491c830a97bb12a425e84b9181a385255fc4a7289d17ce26e85f3195e12f466945f38be612a46138cc28be713742598cae89bb12a4242c1291afd10362068484894f1a0428744858b06161464b440d890a10342f38cbe890b13745ee80330b82482c25485f318c6103468383b109ba2f7401985e70e861c943c988251846135c6718bd4881b17cc63184dd17ba0a142e085e90bce129c6b08bd517e230841d88bdd0066089c367858303de16042c284d9191648a414e8a9b15822ad455f82390606121439d8cb30e720e542068d451a65129e2f98c630252129c25484b31afe308a253c4dd17ba0a142538c1e8be717cc6c78d068be7160c2c083b9247217cc6628cd9095212f42508cfb1845336626e8bdd050a00cc66c4cc58bce333c5ea4c238b0616146cb4bf18bce35846108bd50afe160c2c085850952308c6318cc52512336c6cf84ab17e2375266dc5e71ac230845ea84a91846318c2c28583198a4a242708d07095a12c46ea8d131b3d33162f38bd50952308c6318d61184215fc2c08cc519d212ac5f88cfe998b12a41e544a7821a042c2538c630c8a17ca659c5830b0a336a634d1f7286d30be14285c1183e0024a2b44dd994e13746e585810b0a30bc07d8c210826502c6e384231b3d30be65384dd1b9615fc2c2847e89bb329c6598ca709ba3634697845f0bd21704617827f184208dc021873d0e0617c45fd83c71b3d137665384dd196634bc22f85e90bce0c0c5ea803d17ae2feca0a8d9e985f31a42d785e70b823584253803d033e08f4095c7430e4a04aa253c5830b02041c08684a718c5137663485b11a0e30bc65384dc985f160c2c0862b0c5a318c91c85f289bb32cc1138d070b7a31a42d785e90bce13746628d6117aa30846178d4518c6371c1d887390c020acc6884cc59966341c2de8129007a322c341828304720c2c3a08c6f1002340c63144dd8b7a1cec26e803d04720a0c6454c798bd6195226ec8070e7616f42f38bd519e2011411c80411b3e322c34184dd0ca931a66628cb319f217cc64582830b82089c6378c63076233142f48c691a2233b46cf8c79184235146e38601282a341c3158d0098f333146768d9f19f217cc64582830b8231bc631803904721d044009415074e341c254868318f133b66628ced184235562118c131b8d33b6662857f0b0216149198dc70836345c6e54c698bce31a464fc17317a931a66628c9f1b8e33e42f98c8b050617046378c630bce00f408682390e861c943c98ced1b3e12cc1e1813117f6065c6aa842318d135560218095241d33b667c85f318de318c6458cc519da50543158d0699db0ecc14185c1007a08e43a0880118de318c676822f0b7618ec68386831a0712d432a4cf9998a33b403086df040207f436d82e30652098c8f88cf902520ac41824cf98bce35841598c2099e309fc6974bd78b8209fc5eb8e048be7160c2c285f299c7043425a812e99bf503411c470b8e161c8266dcd8d2512338a5f8c1c10ad517ce6aa928919b517a62f485f317e1318e2c1858519f24a246e74bf198c62fc42f3830117a9318e2f38c6317aa052465f4c638bd217ce09492848bd32fc463785cb194e373c0b98c6319be33c408685cd1916167c09787230e4a1d043c8880b1a06341ca0a8dab078617a411c85f29a07167c2d48c7699bf12a425983a71b552fc65f88c6319be33c601e85f299bf2fc463181fd0db60ca42e585cd0b921b3c2f39285194e33b46aa927d04ca17cc66c84a9253a1a6461383a71b9e12cc6d54bf183fa1b6c19485cd0b96322c2cf85c90bce17cc141817317ba00cc11c87430e1e2fc46768cf107f20fec66f8daa99e3) (ReplayFast.packedGroup 6 0x25244998939126e220c48986e70ca215f4334946ca79b4f343c0548f8426050c94181cb010201f40c18185005651f61198304a6f3079c9bc546b83e20ca2a0dd41b16b211845a851e389f20ee48f153b9a83625028f1c60d0dc21b7c36c929923c60584a354ccf89a2130466752cf83d251f28edd1db27e939a62bb8e690a7d38be2aa92ce85eb0ddc17a8e2e99bb4ee43348cdca91b1b64129920502ce32fca2c84f89cc3398413e8fe0a73b119c1e7939d0b21522e0a48176a73b4e7498c531d803a0f8a3dec0c508ce1ef264ecc9d2639522609b8176a90f08bc1495485892e191a40ec20f08d61642116c20906d220741169462a9071b9c328946ca6671184999548186fa49020b1c329064e058c12f547f83f2040aa3ec1f9020151ee1318292a8f3098c14d5477a4ea51d60ae850ea8e7061c1bb947185da0d6aa37c22f04660c9aa36d3fd0d3e0d9c41086b0a8d74f7c10154698c2216eaa33c2f506b5518e37386510d0d51760aa8eb2a8b308cc1dc86450b750bc617883289c2b0bc498346b7a05e0fb4813468d846208bc70a46898d1a1adc3444d019a020a1c9df54438dd2510aa2bc1890391514e1b2869f289f1944358544b81b2080aa23c20b1341510e2a98588a86735849afd35f1af950ae29a81f109f150860aa9420a5f703143dec1550f7906a697d81a8a84311843de541b88c611b45a4540588c6336a1a3c69f068d4ffe231846d154d4dee9bd93f48f7b0f3c33687bca25744f489583eb223d4bd60868bd6993b32748cb83ef22f1422e9ff904104ce422a95ed2f525794ffe13f82731fc1496e373865124b54fce2ac93d9877a10d29e6c66b27f94f16306847ea7731bb42c85345a68a03a29dbc2ed24094ed60b3832ca72714d49c3c4c10ae54dde1be925ca6db4dec5f2536b8aaa02ac7a3536182aa13aa9aec2fb06154d667a486831e954d4e7128f4907f23caa9a6c3e9204d4d2e374854f0b191ef63de8440a6931504202917ea687327c820533f8aae0da474d4e3f866238fa99dc3bd0ab63cb2996c24d05294c7664e918a993f327c8105305879e45d275cceb9051609fc72752e983e20cb275cd04104fa3ae2970c3bd0ab610d2969c6f125a61e2a96dc3cf0cd213b20f0c1e108814aee1fc83f3203905960b28262a527119c74c4cf38b9633ca942c3510405496e2ac86b4a4b30484101418b8326062c2525257899e47ac2618fd3021a471a92ac033161e0fcc0299214a49b059c1955249808208e21b5c36b0e7548f623986ed2477083c2c89239a3ca03a22d5c5d10b551d763ae873d047148de10483691039074e0be938d273d06be3ed8d60835b06b40e981aea45f155c412922f035d48868ff806d0c2a32fa1a7c34f0615483e144826f1fc948360348260a417482c74582731cb5482e145827120dd481e143826f1c8547fe036825e8e8f17346f687470be140ae727902b204147e603584f707c9322e7d98c8b1fad47b677580dd1c9d09268f68248a3ef4d243db502b87da40aa8e2c3cf259a13b43e8879c8f431e842c851a78dda395a8cdc39d18f731ec3c250838422395a784c20b1cad3ace1e784ec9d33084474c4ea583f203f274dc3c924421e2a74cc6f125ba1e2a110c221245139a635092549ccf05241874e5799ba1642726c24d239d38fe335868a9c73018c9344e37a5261642717c18706b5385606582c89c23079c0f980fc9bf708540e34445888a48aa6efc06307c506e611781b8989300cc6244bdd8dd62f72175c63305d5373e9fd93869b9716d48ff4c778b7a31da150c29905412f5629c8bd49b5714f49db47d788d21f5a6cfc5bf289d365e10593cc9b2308349824835a80620d229fc20b0a7d363e01c82389b1b00f411c44df8b7e137a675c38919d535fe10e81769afb03149ac4d7386f24cea6b0c1812639151610693428a33151428c4cfb852233ea129c16304a50dbe020836e9aaf0d9c9ec4d4b898e506a69ec209269534be10c9376904b082c99f43ab875620923b0c22b0ec11e2e378878a899b1334a024d21819a4ffa689c1e703e60402688c93108c224b2686cd0d1a22249c1b1889c9a230d941b4887c9a1b24444a383671101341e1f783f5203934069df827b0512395267fc51d083133ee34a929a99f3174c2ea86e299e319ac18f4cef86f233b6153877699d3158c9be4ce3812a02448f84cdb8b1e4e742204cd9831214c2667c6d90daa191c94c4cc580d60f8224dc1f103d207220b0c01b02c2126a65fc5db07c532ce033820284a7094c1954ca9a77e3296143828d278932865ac846916a1325e060846b0879322e25b84bd1fa5318e6508c63192e0fcc6454c639942318c74f83ef1d4932866528c971942322a652cc631d35328664b83fb22e1322e6459188992f0fdc64b4c9f87d60fd48154c9d993a0fac1f491c4993b469c1fa919c992f0fe41f6919a99170fec1f8917698c7318c75c83eb1d51318e1fa83e91d59312613593e485430a846184c278b0a0334101453f8a7e1632611c5770af62eb2610c59d03ce07ac29986d50f45307e04e85230831307610d883127b6305e2c0939298031bdc91f4bf1844611f40804bdd8a8e1a749cf932d1056074c9b64bd982f207cc9704bd5905e4dbc2c54bd1841606a240dc209269917ce37693b489bf0fac95d44dd8f8a122a242c40d0bce))))) (q (q (q (ReplayFast.packedGroup 6 0x4852750cf8b1f3212c47c94e5985023962732c10d0966491a721cfe51cca395472182771c8d3996750828304d23992750cea11d153f96925828d04ea0a047f2524ba4963f6c13c9010a4970a14135906ea28b23144538331115d3b062ee825e9d4309b472d4e3b9c7612f425991449c77449c25a91208453016c114808f249538d67508e351c7612c47204ea19d4212f42598ec09d433a9c25a8ea0a09312cc8244e799cf20a0c722503ba20212d425e90dc8caf18ac32b4f619ec2408e8118f5f096a40a27b0c41b1ec212f481d4e719ce2436ca748e6e9ce35314a7483e91ce15316a628e74a9d30fc41fb90d6a99f2a9c2318aaea98f531c73a90f907f2436aa63d4c707ea0fec73754c79cf20fdc8704c4980a231229e4d3c91cf239c41f58e6ea7934f241f983f921ad52e6287815d09f13a5e1b194b89d27447c74283f922793a3ea638e971d1e0fd474954c7a98e0fec1fc914ea98f454c1fb91668f4308cc3d05475843651d28cec64523391c4e3898234a98b0fb487254c3a17642f41f68e6aa9770d8c49150e9a9764b7c87083e921d152ee86d90e507d643e2a5cc17b0ee151d6a3a8176a95b44aca50c3f507de446a908cfcd09623ec27c0d2111f014b7e1f783f521ad4b7696e921c9e6f0fb479b51618422319637892de98b751bc6324167a8de059c92682f118b52d1e5a38427083a45325a3d1610836454251fcb4706ca0da451f4b47968e0d8c5325491854e061c1bc835c83531a7c0bd81a8a8d7028c15b41a983521aca9aec2fb06194d663d587e68ef320943bc9336987b0634a5642e78ba20b9a30dd35d061d094e36686d90c3648fc129821f187a5314983860d0c32140c2ce85090a6e37349ac86d9239e0954a3786cd247e181470a946b297a16eca689491040e1bbc16b88d1299623ca9acc6d928de52e261ec2530d9a48fc30d86d9298a473c983946f04aa183430b86190a0653641e383df0a123734a6194bb10de216442f86511939094e366923f0c361b64a62946f04a65384a614253987a11c4a6386d9298a473c306815b0c164c1ca2c94a1251251bc61e86190c2e1b3491f82531c2a0a74a3585bb28160094a5b82ad22560adc1bf82ff29a202ac9ac54b9a976530aa46c4930ae530f630b860d0c161b3491f861b0c0a1b64a678e1528de52e494c948d13f652ec42e884910c221643768c3ca26b108c89a54a18db2528427c4e378dda38dc2f9499f933e27a2226c44d01b102860f881f901424782a73c1db069153960ba829c9c5f11c41078e2ea9c719442a7939aa5cb1bac1b28d6125ca4fd2a6ec46310b938be0558e2ea9a3220c16b8876a99702ac97e549b84620ada8edc05b0495267e4cf89a106ce274a2e9d1db266d094e30d86d90c1a174c109949b298a056c12994dd036a18649be54c58c2e533aa4dc5d3042602e4366923f0c1a534430b861b29c2538ca67815b2936532a2e9c61b0c2e174c10f94d10d9a48fca7094c48ba7185c30d85d2a9c7219449f82d711d5538643388ed05ae2502a6fc0430175537637086df2936512a4cfc36506d2267a2e9d4dd2936056c0b685d2a9bb536405d54dba316164c8ca54d981020a72a6bc37506b95346366923f0c2e5344238820f298e1bb405185910fd61c64a6b94d501d1535e30680c1017e2374a6254d580de0a72a68c60d0b0e186c4fd94c70c2e186c37694c529a22154a69c2110b2153463f287b30fd21f54306860b0c0a5314a67885d10b252340f08860a99f0a7414a80612929533640186aca9971b64129930701b21e863d0802aa9930a7414a807d04c5531e30d86170d9a48fca5d94c58db20a7414a819900fa5254a61ce15253152eea5d886aa47348e42c754c1857641aa66ec6ed19b9467609284a49d1b3a341f691269d77462c8ce83ed1d7552fe0a19274a6bb0dd49ae54bd86fe050c187546b8daa1b641ba82ed28d60d6a8cdc66b0662466a66dc6e919b5395e1078e56a1071bbc8414e578dda11cc72b4f098dda119c78454bb928a0b5c47754b990ca219c94c54b791b20b5c49741ad8e5e06b2a5ac015004602eaa59cafd05ae27ca1b6c00f06d930f60628c3c826b0dfc09a548ba916118c236894ca8571b5436c942aa6f710842168f4085cf016c17352598aae4dea3d0c6e10dbe047492c44798446033423c810087ff1e841ff461b8106186a5b6c6ef07392ce65228b3906ce2db251ec365147952c62ed83e6a95b52b429a54af819a115a8cdc6ef233552b629984950ae552ae02994a98066485a90ac033242a08d2a53c2532779529610a80b701f9528e2ed83de9d4b07a475254a180da32fa6e5c2531b9552764b6846112b951fe497846112650be611985bb05f24c4a917c1e928fd478e32891949d67082c91741a782f2069a30dd49d1d6602c430684170c1602d405b821b0daa0a74149861b045e040c9b981f303f2525c1dc91e30a6a143c2b893eaa91725ac23089589d67086c759810303f2522a2e9c1590ba5525637086d50dbe1b34a4a549fa32a47341f591a4a8f3468c1f691928ba7174ca3c4c3d8cd230f2a4ec0ff1d67186c14e4c3d879e11043db87b30faa1f9461e8eb2a3c71b648f1549b8dc21b7ca4cc0930122080aa4bc06707c5078633483cf03c213b2a4ad27904c5524e2a88e9aa9134784a44802a8ba7174c2ee829aa923) (ReplayFast.packedGroup 6 0x15e42bd862b091e00246b3807484db32b460882eb0f2236b46a58c731a521cec3808d1d1b3a50ec6a785e30952339c136864b1ad934a601e85bd047209fc6944d4b898e353c6a5479185d61e44419447581b611d2608c2eb07ea0fbc1fd8ddd1b3a2fac6f78cad1a9e36b460884b51065353ea1d84ef0b5e178c251927324de339c6a78c73020e09b401e8749062635b26f7c3f507de0fec6ee8d9d17d60bac2de84a91bde36b4263943b18e6178c6738d6d04ee192c6828cac8c971a0c2de87410e7a20043818c770cb217242de864b0bdd37be2548cad1823121c3e288070f9a1d1431585bd182220ca6eec3c72582502c1e28bcf0186130c5ff4ddb89de380a608c03d18211f0e2be85770f85370622894969b330ad46c447c18afa15dc13f87c108e9359e0728d288f831f0411b4cd1895a12ec6688dac8f87039423a954d0f85352e6ce85cb1a3a1c043fc8e051a5133466a58c72992701046e98d1d0f361d142078d3e98f331f4a098c8698b315e45bc4c2789620f0c95084878af215ec31584868e4f15ec31585790962121c3e6872702e6323c01f8dda982331e411d40f98086489422880970a46080c07c80ba9797086c613483382e631ca3c8c4b50e971d2c4194705812e00aa244c173190d0bae1758d671b810bae1758bcb0aea0fdc1fa83e90852109c20d8c111c32377462c8e131bde175ca1c922509ea148490142eb85d6324c2bc857b1ace370401f8429084e106c62c8e131bde504c705810d09661224382879119a20f0a6b3c3c52582133c62c842b1c25351e04880970f4534762be857b289134161418d8c99a3171c66848338af215ec086848885d70bac6e0804d05d6135c6e042eb99a2171c0b98c112aa60bac6ee80530852109c20d8c591c2637bc6a380490382025c13e921685d733440b98c111066341403683b5045e01042e38429084e106c62c8e131bde012404b92250056147415a82b30232382c6cc8d1d05d6359a3e0c7c10e7d20ce6a385c72aa60394419555387ee47ac6e055518c660ba2157c5c7055d553e0178074a42f00cc05d80db242d55363a28b0ea5a70844969554b871e19d437155498c1e1e32aa3c09f083155160ae8c1d25714aee0369544a3ab17d42dd4e55a3aa098a35bce5525761adaaa2c5e307c5395672a8e4907d6392a97fc69d080a05f440792ff27d94e2e0bd933727164fb2a07c5c5281d18f6320863d0dc5550e33b86e30c8213e2aa0c417022e033c8f8553f9e863d542108f3085bb380413f873f0ebe0b72a9ed2690bae525c03691f48ebb1d7416e553b8bb20982a9cc6370c6a1b8a0a5c13b02964aba5a1cbaf06ca2d0a961c0c5258543fe96b82b321fd19be338866f0b7554de1b0830eaa6b1bdc10b55338cea3932a98c4770c1a54be37c8624aa5b17ec14e552b804610626bbcd77185610a46b555298392028c043449d893a14d287fc0cb17e1418687f9061050609dc7ec54a387be528c899c5df0dc53a367469132aa4f054c1678615294554969fd802b255e01841674c8ba092463c645506f84ce09ec8375523802a0074042439f841a0e7aa90c37f2a3f050c0e7475b8afa0e24304875b05893ede7db8fc8825700f40958238a7e316d42db93f10055547686d90f709723dfa824d049232d4c762d9931caa3716bca4b54ffa9fe437c88284bd1f05546618783050c760beaa84c08500ba018c22d50ffa18e54247f7406787ca019c3d14f8580c6021263dd0ff21c212cc7c243a198f60e82a8bd0df21fa12cc7c14dfb83d607cc05b8dfb026a052c9ef54e78f0a1e043b5877329ce0c7aa8ac24120ad544e37792dd84224b72242c48518a91e362fd81338de61892096c5c709661e32001c133000604b266bccd70469286e1b28a1aaa232eec6fd8572aa1f06840d28f7a9f6f3eb41f58fb6aa1b2a2c50f8363152d2ce650e8aa506ce2a2251fca3f1671542e5678ad50a962892511c551144553d688190e707d6437a9eed1e1183943c610d814327ba071a785d0e11e16108c87850bf9dfe42ec21190bea25744aca56912507d244c28efc53923bd0bc633c82f0a633182498c41618cee058270ac6791c290bd635282f4a49b19fc92651ff8bc647fa399c57d0e65488686390bb07d642f2599cb1f08c211b4a0d8b331571418683082691ffd2c7ea7a8b1f06660cd458945dd8bba488258fcb1f065e2d4aa84c26d20a9541e21684271e2d53f6213841d21b1422e84594fcaa0b018c65f55038836432a8aec3e907ea45728e5c0611d8145b62108f3aa20302742948194a0f33bac20d8ee8a093472c2598fd6a07740ec8248f6aa07712c425e8f64a03745b483c826d20353e0681d8f81220153eea7d90d4aa0310ac21690daa9ff53fc7c384b71ef953fe25d84b921c553f67fc90f904da4172a7dcff104da415aa74c61901fd2a061988a80962f2c5c599c32f066a2ccaa62c0cb01f9423ea7494c5050a09ac84754f98bba0972a7bc2a729ad53d654b8ab1066229f2a79ce6b218e09e482a54f1a51a2aba5b5ce1f07f23c4258bcb6b06662c5aa77caa115060cc456954ed8422082c50e54eba18e42ec1fc8e6a9c47388c1f58e2a85d70cf417554e99cc6394c1368ec2944714e451154c5a09609e47f15323a3c24a7a925c7630b8e01049915247821a170c2589246a42b170c8274f9384fa)) (q (ReplayFast.packedGroup 6 0x27e622a84570db225460fc84f8900f281c2378b8085d718341754497892e0baa402c45508ae1b549c1474b8a5a14bc36a938e85d715f42bb849905d61d2c5ce8651173615dc24c87c78afa15ec2828b928f83064c98b474b893215e42bb874b0f8213fc5d047c189321d2c2be85770f8e125e22f804d09321d2c2bb860d0f46115406683b5092e1efe4ab846f10c91d2e2bd85770932117c026857d17262e043a587a3019a11bc503474b8af615dc2be860d1725126628684988d57368c2138de68c97106c20e8db48933140c026857d0af6126435585610e962e343258b788e971efc17586510e951efe2be857b172a2e0c306846f08b228223a5c2eb0afa15ec5c28b9708de183422c8a0a8d5715e42bd8b7f0af615e42be8b9108de192c50244998a0615e42bd849916fe11bc9f58a048933013422f84992722308224cc5031065125e22a87a309de0f640f984870a691226a158454890f1a8c2dd426d8c1a1e8a026c04d0a06122413684871c1e125c2138dba892f121c1368bff091209b4243842b1c1d121e02682eb0aea125c213842b09324b045e29225090e13c42939202890f36b425684870f8a201c6568d990997171425686ab0cad126661983c7078a00b425484c31836311c2e284cb090d125e24482eb092e47ac64483c50952130c663874b1c05125e24482eb1b6a10a4626849905d6170c244804d08be380c6ed84971ba601241f48c89097a1efa24cc4b1090e1f343a28cc70082201224bd22b244a0edc2bb84ef0932125c9d487c1056608bc47586979a3233f415d8d3e809b2ed42bb857b17ea2e7c4fc8579174e260424483b704da0bac2ba850f170225441e2804d0cde0ef42278db5178a1a5c5de8cd097eb15e42bb857b176a2e9c4c08489076e09b422f8b8112a211bc5038bf50b76175c7078427085636ec5ffd2c118a52fd62d7922328724de25e9c21f0b392ed62448bb4977b1a8c3714bb588be087c99a49f9891220ce2be857b16de15ec2bb857d172611bc9f589f88e4f37641f48dba809b383c25b84bb1b7601346474489891215f42bc857b0e4e25444198b9116fe11bc6908a0492a315f42bd857717262e042378d21140d20ce28e872709120bac2be857b0ac20f144a88b8d16de0ef46ce8dad07e212d44198bea92a31224393851d0ac20f144a882eb0a42165430685750af6117c22d81ff019a1b8c3488b79141611bc5c286511705282e505865114112de65bb846f13f9254613682eb0af6381c6ec8dbb09620fa45bb472789120edc136857d0aea15ec2bb89510a3a14842918b7917262e04228844f08de281c5da8bf51c0e15ec2bb89810aea1c9c3378bd28e4f09b4175850f099e36ec3938bbc97eb175c8fc821b04052ef62bb857b170211bc503845f25712ed613682eb0da22fd465a943917692de629185210a3a122413682eb0aea15842cb8595078a2de4228844f17ea47e4a1c8203176b2f145de803517692fd62ba85d70bbe2f243714b798aea0f7ca5185d71791254624485790af62dfc2378a050af615e42be8b9108a215dc5d3922517e112262bc85750aee117c4a8848916f2104c20c801101320f1c5e2860d08b630142cb8b8708de283410a856e96f325445db448992a212245bc8bb7813a1062244c95105d615e42bb8597176e2e1c1fb84ff174212f4258848917fd2f0e36c844f09f12ede4a8857d0af215dc2cb8b9903d6117c277923496f325442098b7909de117c5db81ff0dc2116a5dbcb7909e615d4101809919fd2de64a882eb0af215d45fa84d3244a104c5e184b108522de45db83e91872301627b845104052fd61758951244a106404c8bc30852170c2ba8c15176e00fc1018c2709ee0fa461c49518a0625425e7c3f718152ef62e18bc7176a0fdc613495189fe0bac4a8851d177a12f42588c87285e2f0e2148c46977b0bac1368951077614742148bbd179e381c24387cd0e8a1d8c6664bbd8aee0e345db8cd505322ef45df8b3f056a0cf45e14bcf876e14842bb8977179615d490149518a06254425485230a42147413682eb078a36ec6d684b518e62f3c5e283b70aee14140b881730f922fac22894b91b3a2f2c1f88956979f2f141db857d0aea15dc4b48bcb24052546291850309fe25425e5c5d50cee16ea4a8c5770afa2e3c1e28b7b02ba2f142378bcb13fd1f1e27f8b8e8f8711bc5064475820e508a136c47504d91f06a34845508b6025c06a802a88eb509c1758475078e011c1e284cf098630146638e03161e33942434475878e0bac0258475090e10ac623879189860f1223ac04b1bba1f343a28b0f0856306a136cc1104da0bac2de841b0f2210a42138bcf012e11d43df84bd0b7a106c3c8809708ea0edc3e1941318f2330469d8049038202ec06d87c08f8715ec7018c891a7e331c024811b0f86324c602806309de254401547bf8f7e50f466347bfa82650f466044758b7a15f42bb84b1184e121c0168041007e1f1c6638c5d0f7e070423a80ba979f106c3c885bd189a2fd46238c27006a00fc5e7817318292fd628e8cff0042026404e8bb70aea130462c84a1097a13cc60a817104051e4665b8d310f86492c25e8bf502e631f2325c60d08b109b66088cad04da2fac5878cad050a00cc17585bd0e761cf438087031a3a36743258dad09de054c7068ce68c971d0c387873b0f8a) (q (ReplayFast.packedGroup 6 0x2dc013845f1866107c6d1925f0923026420b4453804e15f42bc8577173207242b283c48393114c0268be3009a114c270857d0aee009c2bc8b99031212640e44453809a009c2be85790aee2e640c4845309220c0c0e68499842a27ea248c2130391114e013864b24561aaa0f1d38d0d61077e3798660804f013401381df0d92078c26284d127c2336427f85770932009c37d8a3f095201342bd8a5f0eca2eba0f1c04d004e1a4c229866083bf12642bb85790af62e9c27f85770af2009c24881e30af62e9c34086cb009a1b1435f81df0aea2cc4902924d05c608fc2918b69066a2b3c72693b706022c1c5a28697141a0b5c411875717661dd41b283488d2f020ca3a45758aee15e424881e306622da4291c6fb004d078e24885750932009c02686490d7e15e40f186bb0aee1bec5d9852316d115d602686490d861aec34345238d922044409876910061abc1b0836906ca29845a2916328e60b8c6788b3089231264013804d0af215dc3498bb088a712440268649004e18ec22986f50dfa140c36586c30af2076435d857b17562d8c5d485230ef615ec2bc8b6306624c1c59645238af215ec1b0836906ca29748b18b4089b71ac49958b6c892315dc229857908be009c36586cd009a18e42bd8ba709122e1c368857508de283406687a30832027410d8c0488a7126401386c9009a18e42298cd90a6212440f986d10d261bec2db85b50d8615dc22f850f1c2a551426d846f16f629345c58b1d171208b45a844db8d8615dc4ff8a11142626944e7822d13c9126637c8026892319740264453809a1344013804d0d7e076435d857b0aee114c2488573175e2e7c32486f30df62eb45b282f516862fd4416878916da0cc470a8b2e892316540134453804e013431c86cd0d921b2c2ba845f091212643d185230da2165422985728913254422d445384263012013c04d08a61344026848913fa009c306863b0aea15dca9c838f000e2efc5c28b268913114c26d89fd004e01342bb845f09221224268897728d216ec33d8bb5178112261dc83b7076a1222248c45313fa009c02685790aee13445d0445389b627f4013804d0af215dc2298ba113121a5c24883d90cba4a2a248c579004e15dc4fe84531742013432e89fd08a615e42bb89891316117ca34849108b51a5e4fe84530af2009c2bb8ba1009a19744fe84530aee15e44c4898b28d215dc22989fd0af22e1c22f8a0489231f0c5c3445389b6117c229874b09de2012229c4db13fa12440f98453176a1b4c27885308923136c4fe804d0aee117c5e084910c6e4a2c118822f0f7e265496b88eb24be225c2af8696892315d402684db100e117c5e089fd004e15dc945849112ed201e31c853103e207d45e195388923136c2ba845f092214c40f881f517861b8c27a845a89b727f42bd8577175e136c01389fd0aee15ec5cf8579174e281c52f8189029e201c5bcc37f0395201e2bb857b042a201a503c04d09b6009c4fe85770af6281c3b2c7650abe364a3b2c2ff060615ec2bb8b9f0cbe2eb41bd8b650abe32246c08cc71ac60cd49f7803d0ec9136e01389fd0aee15ec5cf8579174e15945d78a5f09b6281e1b08c0a89b701344fe80270aee15ec5cf8579174e159432e8a5f175e136c29b89810c921afc0ef81d90d76117c358882b0e5e4fb40d58a070852107c690921f1b46175c94549fd809a2e0c2688503004e15ec22f8b7913fa03341118d21243e175ca1c810296f315ec013850301b62de23e6d453091f0cc4413881528c5009e02684a9004e1a0433086350c7218dc3138dcd0af215d42bd860d0dc6001c5e38bbf0226123c3e68767170a0ba2116c33104592e0e22f8bd29703064c353835a804f2e0c2bd80270aee2e0452f8c23175e15745e78bff18170da495b8b6497ff009c5c18c230aee15ec5c08a5f175e15745e784a90ae6364a5e7c57b0aee01345d786490d7e077c0ec86bb06c20bfc35892ab105620b4597872f0f1206ac5e7837b16c92f3e05181d90d7615ec2bb8d3d073a038c1978a07159203349854b81970615dc013857b184626044c1804d0cb6050ca9a946916ca2f3c1bf82130af215dc2bd8ba70312072c0e3943f1b120ef45c04bf58ab21ac25e7c57b0aee26044c18579174e2f3c5a14beba7124fb25e7c66f03a12e0e01384a9009a15d41e28b830a1a0ef45e2860d2a7219825c1c57b0a1a2e0a5dec5d72871009e2bb8579177a140c5c38bbd004e140c2bc85770f852dfe5bf8bcf1b752ef6281860d004e2ed433981ff0aea0134a9c8bb9895219825dac0cd03fe07e42ba845f0dc62ed41da83d90aee1efc2434bb589f2149c22a4b7f87ea0fec5f5426d8b6e1982013c45f009a009c34a921e804f12a41e2860d004e2dfc20883b70a0612a4026857508be116c27783db0cc216dc31b953903ea2f1c5e28531096615cc0a08bb8804f117c13683b7176a117c2548bbd094a13bc013946908b52ef62818bbc978318441ec845a8e4f1c9c1fa83ef1b392ef65da85770af2262422f815d1786116c1ec928a976b2dfc02686390c7615e42ba85770a0605745e19539071e001c5df8b31170b0c4c5e04b7f88be09b2505c18d0055282637985fb0dc6548c243449983e6114429a4497aa5616ea175d40b01fd013622f804d093215f42bc8577092e2e645c382eb140b1e8c3e1c0cd0f85) (ReplayFast.packedGroup 6 0x2e1610d810094bb155c10592f28ce7177c339943894ab29549078a5c96ff147c3544b6f96fe11ec5b7418f8f921b8c0c792429707154c2a68ac687fb0ef41fe4b7f8de62da431285d716f71414a1c4b738a4e138a5b7c50517f12da6306950496cb0314304940496c729dc16b8aa495832b1c6d58ac096b34cfc4ce48a1915a210c16b88a096af5264a254b45a67e285a1f3d395249a52c41f382cf0bbe4dfa5a1caa315260d9456b4765854e1d925a0c37f039d0c8e191928496634e5420b4b2fa72a045a596c391019e02741014b29a6a23802576c6f30099270e4e182d505a627824e1caed05b2270a593cc3d0add2c8e5918fdf04e6409a591c27f04ce4202590cdcd06092b6606680c7082d29be89e84291e39297e7718429201528b61da822f0bc628b48ee4a5d94aa3f6c139901094ab09fc8374a538c1e094a4d6c9b1066226b251fc6cb0db21892516c2f10b7528ae2e38be694231834a5846c5819a18343624a0b8cd61fd2503c15b2419281633f93b493ff148420c49fd88864aea4e7c521082526fe22183c70022105a4dec62b281d25de21b88089067147425248078cea473a402c2ed255506ae0bd83670355074e2a581d28fa718341ed845a8def1bdc95b47cb8a0650e23e3c28524a91aee00486ba8f870aec6f647bf890a54e23d3c58326b51dee238855325e51dd60518d968ed34d5417d476586ea0ada3abc62b021a4ad224ac18d092a14ba0ebd09521660cf485c40f186ea33b2075c0eb03ae03c20bec6eb02fa152c3b8451b8a7610142c7936f0a351d4e05f80ec8ea31a94a33474ba9f24994312472785b20cd490e470584d209ac73546fd9cb2415237ac51f093d1b0e71d8ea08d2f044caa845ff8bfe49fc81945ff883e10a480f44cd8db2472c19543ef85a61a5a1c0d153229e0fbc8a542a18542306216dc42908463782160c2c11e223c5c20d8f1485830b0488f841f22390b062149134854709b41834249a33a133418341a58b7e4852071c3910df2183c371408b8cea0ca2039c47726f901560198072800b0e341c88d2700aa1b0c1568021056630c40028361071e546469380071956099c01c80051ad608d43a18715072a0e341c886c3274a3684045838f0716038c0578197034a107c6d98da7054635341898d7b04910a8e36b838d03ea0e3c59b853509a65102124c007071e0e2c1898b1881c7349c06e8b2880ab349c0038cab04ce001411f838d07220e2c02a8d0b05660ab461880e31ad60e54a0e8a6a81c70d841c681ed07220e2c638908d033e28b402bca2b06ca28ca02ac00706c20e341c78391053e0adc05182991a9a0cf416d8ad8800b349c0038d870562342c361800517d2014413882b518622f342cf8caa800b349c6c3800505621b0c6858007056a30c465580e30072099c6d087610e9e1cec11a4005800e08fc14a8d870582349c0038db904e6361c15886c31a1601546d087610ea21d3c3d3873b1956001420740559806028c69380071b7209cc2e68bc5071a07fc1c081ed071e0e441c58403280e342c3618a6914ce29ac65587530072103c2cf873b0e861cf402d805700aa1d3c38a87031b360a8c2ff824901b60404057845f088608240bd873314dd092653589ab01c217bc53b83310dde4f345b640e3a80e32ac01c8c03000e349c124805b1b36038c6b542499a16001c36182670491038ea0386c3071e0e4471c85d700c6110c1f28da70dea1bf41ca8d870582038c4de83310a0a271a37ec007071e0e441c58adb137e0c4c07182991a991bd637a8e39088607fc0f68101014605cc04346f59c721b840ff86c588f61e8a361c0070576342a35fc6950bf91abe30492fa8d2f0cbc12090548347543c76681a31e0108061008cc8845708ac04486fe8403080434b92c11b6d1a5e10086970d86187c6fc46978d7e301c35785c718aa1a5c2f48ce1161d1b0e2c0858508361b0a35fc2010afe161468b85850402160435f86c3a46637a235fc41b1bf108061008c070d7e502c6db46bf989e108c6098de8840301bc62782010afe07bc2c280fd182637a420f847f1bf11aee15d859e8d5f160c2c283f907da31540ec8dd48d57171466f86568d2f315413f8d408c971ba49b645a7821a12d42d0c62b0919167e04482498b4e16842cf82490545169e11c836b0e76169c3a782a28c6b17041428b0f26a21f2a1b5c36b047115d68ff80d7257515762ab820b2735148e0c482190ac6072a27ac543105d07263ee87d2809b4a6431240278af615e42be8027039201342818b9087bf37ec92f41d98bae0f7a026c04d0392140c0138832809b0724013804d0afa15ec2b083c503b2140434a8b6f0e4e2fe45bf41d9839215842b18503009a15ec35d81d90afa1afc01381c90b2e1654529866109ea48a45ab44f5972e2e34324855d06d214345ca8e1509b60cc459044998322282a229c0430e0907262bd85770afa009c5c984ff08a615ec2bb857d004e2e4c27a92bb0392295402686c3171e126434a8b9b239e4fdc5918b59045a2e7224cc02708a612642bb857d16e62dfc6ef85af009a198401385770f8d12661e284d50099114e2be8577004e0134229857b172613fc282866088a715dc2be857b172615e45cc86370c7218d427c81f10a62134432d94b88393114c2be8577004e15e45cc81c90aca2e3c4fd8b73077a)))) (q (q (ReplayFast.packedGroup 6 0x17e4282887b113652e4376866b0da61fcc296851511292e5644c83b3076a0edc1dc8d21111215341de917522fe0f3c2028891112a14142968b918da652e25c7c34d16de2e3c2818890971f221c9f586f9004a0ecc00b83b5076e087c2ce8477017622241de83cf1e4e45d4212916e970f0ecc1dc83bd170e2e3c4b389650a82120c8c64b8f877a0ecc1db83cf269225fa5c3c3b3076a0ee48ba9173095e3eaa5b7cb6300e62dbc1de8b8712ce2d141d983b522ea0f3c281897e970f0ef41d983b7077215048c6917f090610145bdc50312c92dbe1db83b9129a25542a084052362120c281895296c706249cb4b458ab215044c84b0387660ed48c98ea30e6b0fcc8ba434d911a547c586818912ea061c48d81f302f20d344bc925d126e1cd405b885e8e6b1bc410886a10e2e258c235851a8e2f0ed41db860d08b90d3605b8b0d0362028c0c489750af2061c48d86a1070a07cc0f38179076a0edc42f8b03248224dc106937d08be1cd4281850d12e625ec33481550dde23fc8f7806f01d21c5c18287730f661fcc1718605069a117414f8963258e10149ab88e08e6b05e4106818712360e140f98b03031225d42bc87350e32028c2a288e105664b1a581c3b5076e02fc0608b029667035c8e94b0d8426050c0e54b0b85da022a583c8ff0bf225ca581c96323a6238257ec641093d2b068ee939494d30d9434f8bd8869f0d3c1874a2d8fca1dcc1a34a2384264eb22bac57523e1282614483952031281e10994568d6b0d94a7143e7a74e48da0dfc1bf07ce4e542f18a0714590f9e0df8ca700c62fe41f192bb197e1ad416581f303d6032c1f382a707224b2c0228505002616bc17d8b908ef7288ca8546b5a72a32fc16743cd8646022a0dfc1bf23fe0f3452a46738886105a1e6c3cd022a175c5b49523194e0ed42fe8673240628249d586b4879b06fc003826f04ce328a0dfc115079a2da4379867300c6021402280430022329c3bd81bf284a0adc37187cb86a60c123bdc115079a30045608063010a011c02287cb071a00140438a6908521a7c1b08c0115820dfc3bd47cb86c204541e68c0115822da437986732a46329c371869b06fe0dd435a8b030bae189422f877b8a1a2c1ca768a5d0ef6267235ad24316f50f3608a83cd14ea26e416b93f715450f3608a806f079a4fdc57e87cb0d6a2c1a584ca9705ae29b235ad4ed0dda2b0458484710aa6163c3f5871916661ad4585839516192c2e23886ed16152c363f08b448d6b154ca7686ed08e2163c3f887890fce200c58686b496672a5c3f08a6c961b11c4a7686ed07fe1a0c3c58b0b94d6287405f80ab24752c26a7686ed136626744d883690aae4cfc236864b0d060ffa534ca69135d2c1e57389b696072da41da94390b76121c3d347dda54a18923e5cb690df21f2c2eb862508ee1f7257ec11500c6021402280430022084c9d7837f28492b9e53982d7154129a654482d714d12b065b189ba9523077c19547b7a67e287a2efc2ed0659077e2ef867f2871063e8fb9318822b0454653806300de0f341da8b6903be117c07b847b263a2fe41f185df031e2a445358a9715324c643db879f07fa13fc54d418f87161bec0c74a9180c6077c23d83e30bbe2fe498e8b69170e329c1da80f70c42063c003826f1611063e0ae807f04361b8c3e48c1d2486063c90d41df96d2045410d8b8723fe0ed4312932f0da21be40ef80cd0d8a040404b9225171a24b449f88ad08da422a0efcb87022a2dbc8ff806307c616bc5fc8b690c4a1be4997817309de13fc1d381df14aa2a845518aa5152e2a6c54c865108ce282e8c58fcb096646fa08acb87022a2da4407c47d2a5d1f762818bf8822b04541c1821b170e2dbc6538063079a0ed45b4862508be03dc23d931d17f20f8c0ae85df15822bf45738a7315a62ae4377857d2632182456a87b50f761f744078acf03a23074548838f0d3e282c541480f880a151c34e8d61101e2a449d68a2495cf057403f821b05a62c2c58183350bd62c243e48c1d26c6104c583856f146210142a491b69583018c5b48115170e189423d83e30bbe2fe40ae931d01ee117c10d8b6f194e01bc1e683b504221bc459982d315ce0cd458487c9183a1b8c0bc869b15822bd428d8afa9613001c1398d8295cf1bc41088b05161a154c2c787e710062c241c68ae716cb0d949fa4b0982ba086c3e48c1d0dc605e4584869b0a352cce0318b69170e189423d83e30bbe2fe40ae931d00fe0f1c07b845f0436329c1e683b516ca1f2460e86e302f21a6c5998aa70a362ab2599c06f079a16443f487e50f3e1ecc1fe84ff16652d960028b650b221f9427f87b316652d961de854d14da2d945534b33956a4c645384ac18bd60ffa08ac21b16de0454560931d164f033423d810095fb2bf41698aae95831b241da807f043647fc5b781150c4204049ef8b8f019a2b645938bf91a264c4436591cf04360404066940b15b22fe40b08b8716de47fc0b984ff09de198452a82c107262c7c1ca839716662b0464583bd172630248c54ac195822b0a5c9c559077a461a5c7c21b16de04543108101076a01fc9ef8d130269045607986d100fe086c6538063076a2e3c362931d17f20f8c0ae87c90b5e5264015811502422e4627f866106152e3e07986d1076a025c91282b5171a05cca3e4b8d80fe4f725c3cb6f2549) (ReplayFast.packedGroup 6 0x35f4359893306c21c5c49781f303d631ac5c3472d876a0edc5cb4431815210c428885690e5a1de43efc0a9288625023bcc0a91282154c374817f11061ca400688d50fca1f9c3d988031afa1acc49983610e2e07cc0f593b08e5b10c40bf88830146070439680b710a91cb605489410aa61ba40bf8883001a235405f820f2472163c03787e50f6635f4499871703f249d2218c0a91282154c374817f11061ca41db83b9127a1f042b289370862163c97987e706c2200c35686490e5a0704187472d801a0094a124431815225042a986e90e52081449785890fce1eac40193f30d66028c0bf888303120d840a181c6815305fc4418baf127a10c42b38937042a24cc20280a8886305fc4418431042a24ca394c3b707721a7c5d545198aae082c374851926de16320bfc7df02fe14344a2417f8fbe085449987790e5221549f58561126e0ee41db87c11226003446a86090afa157c0bf94828e530ee41db87df042a24cc3bc87c11226003446a80c50abe081c055846507a21ca439687b30e321ebc98c80e9176210d23efc55f001a23541da83b712821f7c374820b1a42183438b885508aa02f405584710c3e4e8c91c82d500de0a7445747df9282082c374855f001a23541db83b912664ee42c787e50fce1ecc4018d7d127a1f045d689128ef324f42af800d11aa10dc20292270fbe1ee4a3f8d7c842b0ed41db860d08ee1152006c215001a4eec44190ff12824b5c14f894910821de49648912908300349dd90ff174e4ee21fec53725f902a61d983b7125e51fc0544215801a4eec4a4800d2776032c6b98913042a02dca62806f25ee117c5d38933072243fc4a0892f0aa6510c3f487e50f3e1f6c6b0893d0b022d8c2b28189040624dc1fe83cf02ba24e2006d3f7001920ee2bb857b0afa2dec4b547f991561f0445e47a9876e0ee448b87c112a91ce648485f913051cde20289628c9b07ac1d14607974e53722f6c3b3076a0ee48d19177095646822e7c5510a72145e4208b6310c50df61be83a2887f21ec2fc8890887b0edc1dc93970a5a07cc36a91f088771a7c52e40a59eaa3b1406e9104801b183c5d3893310aa0edc1dc8465001a250405289130f8224f4202843b087e10f4055888306f22ed221fcba7126600344a080a5122610ec1dc83b70f8224f420280250766005c1da80bb2602159ca4881f9126e1b4c27c8939090645f41de892e887b0edc2c98f3a88770ee41db87c1127a101442a8465087a10fc79d843b125d10fe0128017017610c44a4443d814602ac441821924c10296052894888770ecc1da83b71e663ca430f83eb1e810296052800d128221545d38933004a005c1db869f0862220c05d82070156157c1b383d11e7e1ca4202877317b24e5c49e443187660ed41db8baf127a24bc202854722fe46641de83cf126e13ec49c40a5801a250442a8ba7126611941d983b7129202941038883175e159c49e8937125e1014054c3bd0b2645ea052c537070a2e9c4998465018215f41da83b707721a7c0528883015605ec1b3938b07a20a7c394872d0ee61f6c38387191ac20544074893d17b20b2c29a86d309f224e40aa88f9049a22bc038892e814b1a7c29b8ba712661194060883b175e159c49e8937080a35843ef87db0f5e1ee4410843d087e1ae4052400d90aa2e9c4998465076e0ee41078bbf0a6e003449e87c112262524374869f0b1e1f9c3958803015225141e888830aca24dc32886ac87a302ac0d540a981522e9c49983d10876161c42a8465003e005c1da84310bf624bc23f88af010a01c475444318de62e9c2c3847f0c490f465df853710aa2e9c4998465041e2524374858f0fca0ee41db800d127a1f0448980c10afa336c9fe83d112720f3c49743d182fe14144a2417f876a0ee4335866911f217e449c40a9977e14dc42a820f174e24cc23280c101521ae421f87b3268102a642a8ba7126611945df85370182083c3d480a90862163c91c87e50f662ec464b40a9974e24cc42a80c108ca083c5df85370f52003449e883b076e0ee405588830aca2c444a489370d361ba42c787e50fce1ecc4018c97087e02962e7860707520edc1dc842f0d5a0ef41df84b10ca2193439c91a90ff2187c2f691b2801b2efc29b8855041e161c5d3893308ca030441d83a90a2210143d48433085e029405489490ad21ba49eb869d09521f943f3851b0f661f6c401817f192e10fc28b86ad0b9e181c31585c30e6e1e4c00683d107851ea63d487af0f661fac64c843e977f161c5d3893308fe21542328025002e0edc9ea893d16c6220c05d936a976b0a9c15b4bb187da24ba5d7c56316c52eb61b393f4974f18545d34bab92261a743e0893c97530f3c3eb930e974f0ed41db80d708b92e768919141096245225cacb9505b20b4c4244b95908a0b5c4514b87869a2e545ce8b8697430ecc1dc8b9f231a12d47d84b8796c6050c58681f30e2e2e1a5cfc3b507722e7c1f5919f09663ee25cfd1c709663f4a5cec50517312e6e8a383f91d112e662da8661076a0ee42fc80290426050c0e5818726b92e565c7834d11322e542a7889e972f183422a4b95869a0ef45c78899069a2e54420820f08e6162c3f280250766005c1da83b7077246348ba917f1b622e5c444860d08ba02ec0f580d71e5a4d3c1d194d0972f22642bb83b5076e0ee41e7843b1122)) (q (ReplayFast.packedGroup 6 0x2a432495371d311376102899b0dda08740a4868510de2f0c198890f09ba1f7c23f806f0e2e07ac8f746859336086c04191ef121e0cc45e1451b81064a7a26ec96110de4f443f5871908e21f8444188f2843b13744b084dd133613fc4c38669040a1bb446481490bd61a1444f820b0e3a0cd400680a911e6087428d893712e21c7e304939c8e3b082c33483b5076e3c2472b8cdd12e221bc22f94ae8d0b052427f89870cd2084c28d88c90bd60dfc94880b709a24ebc236875b066a420a28dc8c90bd6007c00b886f010a395c8f78333121d137610284ff0292007c00b86e90d0a084c60484dd1172231445e869d0a7a22cc28d8085108a47bc23988a7175222d45e18ba706622e54a89451b91660ed41db851b0fca162422f8467295e22d228dc8b311721f4449b88b508ce4b6c0ea81db0a35137660484ff029213744c2898d0a7a25749bb80a907921fa43f287f10f3e1ecc3c4871d1d3636541b282d905a6249443592c911dd1c76109801f002e0ed4197890b23de01bc0428d2112da119c1e787f726320a2447792d901960d9460144dd8b621c742f585fd09ba0cd449c44dd832e05242549377015208441d983b5077244ac8a18f9708be0434001908319ba1c7c33284dc8e3b084c3bf871d04220df61be80a88eff0cd4199800d01524ab410b86cb239e23ea38ecc0904261ba40a489550a7a16343f8878906fe0e8c0548727073a21641b280b7275e245a342c2050d0a221c439889b09fe22445e185eb04220cd466e845f08ce1cb444446858e3a08142ab84ff0d0a25744c288c50efe25b45d388ef17861e76169928c8eff155c374820b0b1a1f943d987e90f3e119c1e7931911de003499f928d05120a1c3fb468589fe08140a486850aae1ba4105858d0fce200c3f287b30fd21f543cf877f117222cc5e18393267e4a348a2815b0f3a211494f806f126e22d423381e10fee1af434186b08fef119c966479d8aae1ba4105858d003e005c06d8085172a4c340bb860f115607ac980477f876605241dc84e30b7215bc0a483b9076e1f043adc5b50052003405492ad043a0dec1d283090d96473c17d46858aae1ba4105858d0fd220541db83b90c9213449cd869b0d3e1a7429687a912fe263445e85eb27d116e619a933e840b1a1444c84ff1306265c0a485b9040a1c761b48bc28b73264c2d885fd12b223042f58899004a0ecc00b83b50e3a318c22f85b910ce01c475683cf12d62efc05d8e2a8b730edc10d86c523de25ac48485b90d5e4aa4476471d92b223042f5801f002e0ed41db80850d8a25ac1e79131066a1a1e9dd80a8840b25643428899132e264c37384ff13060524343820527ee02a4104919b0e3a24244b591ef079e01bc041886708d2063c96688ed0f3a1dfc9c0877326ca248a102c9590d0e08140f5821b043a05d4054919b1212265c27f898302921c5c4b583cf0eb61dfc491475b90ce2f3439c86e70d3e235414988ed29c208fc3ad46879132265c37384ff130605242f393f701521c744b583cf0efe5394343477f84ca0ecc1da83b906ea40548ac8f9d025a452a343c5e7132e1b9c44c892306ce4fdc054871d107625ac132817b0d3e0ecc1da83b9079e1a1c3418f8d223644b409690068e3b0ed45d38d21177e1cb4476886708be3642342c99713261b9c0a483b30772084c604898b0af21a7460584e306ee13fc3248923130625640c086850bce17ac46093f701520d94343896b0e2e07cc5bc4687a7ee02a44918739179e1dfc3438331121247bc037808310ce11a499688ed0c121f8438e87f68eff1ce45e7881910221f643b987f325b651741a4860902a2242417188ed049a0c92342c9970dce084c1bb89230e721a14409880310321dfc4cb898b0d3a25446b086b112d60d8438b81f31619302e26894bc981315945b14739876a0ee4334866b0e710dde1bb9326980f15ec2bc897e979b030405f8bcc980b0ed41dc88fd0bf22592420c66b108110fe1da83b90cd219ac21f4c039ae624925ffc97f0bf224125fad4cd0fcd2fa6395881a97cf52ec44c4be3819a11725ecc69f0d3a247a5e7c383071200344764bcd92d62e9c4764bc782920c125e2c143275d2f0e9fb80a8978302ac43749bd807226f25dfc3b51a4202ac4334bb5880a489a5d8c69d0dd61ac20fbc1f70dc520362e392488ecf170c31686970ece20346424bab8cea0c9a5bdc32f119929560c3835692830d844a04951932e151c4c5494988e2083c9a24945980202a24a0c39527ce02a249ed4b710b1167e01c859e92734ddc0544937876a3482499c2d905aa003446c492f86c20e5437b80a8922722e41e788b491f317448ed48838fbe161c5d3847e90ab028c07447df841e1bc423885910fd61c643f488150f3e215403788830c1e1e343ef899b0bce38fc48788d5849a0a4a441c72d11aa220c16b88f291ab0ecc1da88dd129a0b5c73848af87da3cd2441c3b3076e4da4875842321b521563f0872d076a0ee4479897112c2183c3c6899b0fbe179c71f92cd1083243c2fc89868fbf183c3c6899b12c20ecc1da86250d9639348958331121d1de622f872d29b9145e29b85570a7a145a394ca5520c110c61c38389119905fe4a8845c81532524054817f08be1cb49dc417f815225042a986e902fe220c394800d11aa10c45b1893d0fbe1f943f387b31006) (q (ReplayFast.packedGroup 6 0x156c4be40e3918a15141db83b90bda038c36986d90a6a14b429b843d0b26206c68945ed876e0ee436485950a59038e46283b70772038c9cb85350daa10f429b85930a8a17b440dc0a3068e0e1487f82b5248202a4377820910364bf4397820512e223cc2be86090fe917b62d880ff11aa189221ec1970b6a07843308545004a0ecc00b83b5076e02ec10a843d10be21bc42e86510b263ce49338423085246ba21ec2150b2602ac29b817b0b6a078433085450b2e226c9f6872f105610f44be86e7175910f61db83b3076a0ee492d897108ca3ce47a284b11e55038e46281e7113623a4071859d08be009400b8197017616d40f086610a8a0ecc1db819d0c3e089405486ef0bda02ac477843d05623c9479084211e4517b642f88590ab617b2477c0a9076602ac6c894b726762382071c8e903ce226c0fa88c50b0205ec29b85250dc6038c4778225015123be2a286ef041223bc3b89331178123be5298b9491d30ed41dc81f109f207d40f988c50b020e142a293eb17e214dc29280a3056a1b8c920860501521bbc104881b27961cbc10289870af61fd246ac0830bf923160f083b5077221aa44dc36106c60e961d280a8913305ec2a281e1113225e44cb88670ab61b9c3288bea913305ec376820b1c5e4964437488387660ee41de8685231a120c10a896490ff0ef4443477f8a8a07841da83b90efd1f7e79587df1e8921de5b780ba90e7120c9b0477f8cd219ac5834779876a0ee4334866b17fd15163bf83b510e60ee42a2898d076e2c4436981e1297115163bf81e10a2215a41da85451a421de44b648738efe264c44d820b0a8a07844bd854d076a0ee44cd934b0fca34843ed896d176a2634435cb910fed15163bf899303c225ec2a685b5004a0ecc00b83b910d619842a2889b017615cc0558f2d1e9a12c47aa4545927221ac3bf899308e207844bd854d041e162c3f5887311de266c37487190fce200c1d983b707720b5c2a28b65124a1f042b4934e90e721ac3bf899308e207844bd854d041e162c3f388030f560edc1dc8ba7001a25b43788873086610144c687c1124a2d944cd487390d602ac44d80a3001a183c3bf89930de211c40f0897b0a9a083c2c587e710060edc1dc899b16ca24943e08379260215a48b547f7876e0ee429a8bbb0a591dfe0f0897b0efe1fda420c4bd1e7a07047df47f78fee11f410a896d07660ed44ae949d22e20f3c28189848fef08544b681e112f61fdc4ae8841175e26342c98684908307844bd87f712ba21ac01283b3002e226c05d88138156164c99d47f78fee08544b6886b08ca00941d98017076e45ec202898d175e226c05d881181563caa3fbc1e10efe25ea3efc4b11e951dfe1de895c8bdb0ecc1da83b9293e2e840b9924516060fe41f685ec8ef325740f0897b0d0b0ecc1db8541080a0ef48bf45f39d463aac1f58ec28bd711fc895453f8f8a505a28bc5eb0666395a0bfc3b5076e0ee436986d502fd0df62388858868f0ed41db8be2843b1bb429f4205876a0ee4334884083c31424102821d06fa2f0c28b82110dd2099427f814907660ee42f9834703c20d8418784d10aa61a144a08ffd21fa437c0968f828d0b0ecc1dc912322823e54096900e868f2e9c4c2896d08ce16443f487e50f3e1f543b9930f0d0a242a0f0c21107660ed40f083312336528474c41e18dd2154c2c687e50fd21dcc0f08901102209349c08347123907863ea879f174e1ba42c687e50fce1dcc3d988030d0a23f423381e10d7a1aca342cba7076e0ee44088e4d049a4cb446a93810da61b6494b82cf0bce01bc14f82e303e61fdc29a93f88be70844374895d12a61a142c687e90fca20543b987790be63a6c19888fb102209349c08917068f4a5c14f82e3068d17ce1b08941061e19242f945178726052443b851710b22574a5b87798d0a3654946833106ca23ec40889168a2f052443b87790efe145c4358d95251a0cc41b2884d102221423bfc14910ee1de43bf86e9003e16c49e884730fd61fc438c87890a8a1f8469e839f014601bc1b08365061e0c14268952110fe0bb4a3d477f91de212437493d108e61fc4a89878906620e7c466836510e51de60a486e909fe204c2f388770ef223bc47288490cd24f4472b877f066223a446687df10e72044468477990ee084416b88610ef221ac334908306622504426881110a21a7c4394877803e16c410d808323de51ea439c5170ef24bca409c149042216c414e94c90106204440982d70a2e1de4428869f06ca4bca409c1490b625324408829d01061ba442488d127a21f7c3bf88e890230dd417683048fbf14f43f3880307264c341b294d117621f4632494bc8eff0edc1dc87c11812234498688768e3b23443e088e88d0b14dc29e855712aa2d8c44344dd81064f221bec20506fa084410580a926ee227a1bec4dd113e084c1be84dd113e084c4cd84ff130e19a410286ed043a25840a4871d0eb6420c2c8868506621fa43f5886f121e1e7c38c91ef00de4b343f08971174e23ca3adc45f08ce1cb44b8471d89ba227c4b084ff130e266c10283b3076a179c38e86490eb652b422f8e368eb7084c102899b0dda08744b081490d0a0cc44378471121e4f448f787eb00de1c643f0932d11e51c7626e94bd113d13764b084ff130e266c102814907660ed426e871d0bce52b422f93f71c6e) (ReplayFast.packedGroup 6 0x19842b491e3132d03b62bc81810e2e07cc05e83b51a422e9c07180290a8a07842da801f004a16c400b83b90dda16243f287eb0e3219842b494b90a1e198c2fc826308620d2c05180bb074a24a45ec8851055a234432887f3041e03b415e90ae869715e45d383b3076e0d2c28a87f3033a0e8c32884b111e60afc83f43a3a32a108c7aa418183c20e8c1d489670ad2151437680e303c216d41d9866112e2194434e818123290ea62028541120a0f041d488950a8a1de407181e10b6a0ee433089910ca208b48e480a927760efa1d4c0290752247a1e0c1e10ad10efe2a286ed0b121fac38c88630182083c014891f01c607842da80250766005c1d48895017602ac0748f2d00de12c433080a48753061c1d2c37916190e8e4c5840512d50e16211918a86e70ecc1dc87de868f10f42ac8347113d0d3689b8f1a86970ecc1db83b9236246342118f4c84530ecc1dc910521fa12c486f421d8d0a25820bfd1931e5e10948c040e383c225f40f08029123605fc10e888d0432038c05483730745038e0f083b9076e00a448d87c112ea05fc3bf85450dce16d4330821d01c608544b18405111a08a442f84650b2646bc8d4864f069607047de903321d6043416c8bd686970784014891b02fe08744468219178908a61c1821512c60ee41db87c112ea1a742bc90ff11c218243fa87bb1afa11844a7421d82fe0784014891b07720edc3e089750a8e009400b81970ae21cda0bfc1e10052246c2a286e707720edc3e089750a8e1a742bc877f076a25e42b480e3043a1f943f387db10062ed49cf896306c20da45d380a911c20e243f986050c9a1172071c1e10052246c4468379069900a60bf802903c2038c114888d175e25d42a3834b0b2a085c10a80a925ca258a1a5c88d06fe0d32114c1e101c600a444683b507720dfc1a6886b0ad108165b2926b079106be356882b042e1fb41e480a88303154c20d8bf5288500a60bf85b503c2198419d85450052007c01283a9076616c41da83b7077219442ac838505f60604102800d055a098c0d7854502fe15641c28181040a02a40f085690ae613d43fb4205835a1ce437381ad28a6123c48441818a8a038c0bf8385074a2ebc0c08205069506be8dc91c9232a469488790af212218cc08983bf0782174430082288303156432886e70d3e19a43358779030206ba102c5590ca21b9ca298827102a518c19889050a06081448043a58ab21b9c21f887b044a1f34054438582fe15642a2865101c616d40f0866107660f4c1c28b6310fe46521c2c53907a60ed41dc85f902fe15642a286510dce1a7c07185b503c219841c28541175e22442bd83a50fe618141d983b5076e164c22a888910fe499a2a0c3b5077217e40f0850e8a730f4c1dc817f0a8a038c1db843f175e2c4439c81ad015213d6364821687a70ed41dc85f9062205fc2ac85450ca21b9c34f85b503c2198427a86690cca199c3bc883d03020f4c2b481af8a7206bc9734539880a085460243d387520ecc1da83b7237246548d2840508120efc1de879907a513d61da83b90bf2301c0bf85590a8a1944373869f0b6a0784330838507660edc27a928f2372465421183bf0782106ca9f86ad23860acc15a861f104205cc8579155239a441482687f3248a0d9415e828b0eb913d62da81e10cc252f42b843a58ca21b9c34f882128a61ac40548361248108162ac869f09ea06be3ed88210d5906b634f82110d6905fe1da83b9035e17e44c380e3113e15140f0897d068e05fc4c891df132e17b440d417f83c225f4071889f068e0ed41dc81af0bf2261c2bd838f035a15141028385076e16045d78b11031205fc4cb86d312e21bb423185890fca1fc43f987890c1223cc006821302b6393410188c901961c9c43743478a6e2d8c5a241af81c6227c1a38997175e26440f0897d042a25c420281af06c20ecc1db8b8f12c2164c9994347835e0d84071889f0a8a07844be8587068e26448ef89870ad22e621a3c58701c6227c0f083b5076e0ee45c88b10835f243c071889f035a15141028385035e2ebc5b189970a6e15dc376817f12e2118c2c487e50fe21fcc3c486090d4223ca0bfc0e3113e2ebc1db83b9162207840bf850e835f243c071889f03c225f42a28991068e265c2a08991035e1bbc1a5d481015106be0d788f30696182410a8970869715e40d68205070a1fd43ec88730a06261a0d7cba7001a25c419881af0f020e7410690ff10dd0d1e4c881810af2243c071889f035a151410281e112fa0e142c386ed0a720d1c3f287f10ee61fcc1a583a50f121a8600683310f150e9600f85b111e6098c161856906fe41da1a3c6ed0b121d6c4b041ad876e0ee434d86a116222642071c34706ce1a7c0cb81e101c615c421e85b50cc215140128017035a25d41d2873791061cdc9f580ba8e6f0edc79f82150e6d220e05593eb10bd0e961a383670a8a1b9c0f08979041649620d6c6e707660edc1dc8651237247248ca86b1084612cc0d6882a868f065c0f080e30ae210f41c28545076a0edc1dc897d040a2644350881b132e1bb410e91df1cd21f944c386050fb635844b889f9068e117444c81eb06c20d8c31083a4903707844be89910a06220c4b040e381c61a7c46283b70772038c34d852d03c225f42f6c503130e0ecc1da821512e2258423083bd079e164c8b8443d8abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xecc0b9822916160bf41808e8d01c6068e4bc8963111a246c1b1929281c7038c04683b3096212b40d191111b2a2f9a114c17303c3056ca5f41a3811a0ecc1da911b1cfe401413e8912804b00a4955867506e60c04014953302b62f0c1c9851b004a24f41a34025811a0ed41d980290bf644ac22f86752556201c5e183930a1a54cc91094e10de2534c3f388031d320d84108823f06e61214324850b0de60e3c14e806f02ea009415b81a3014618640cb847f0dc62e1c38b869b0a6e02f491c86ad10dd00960148675071e007c01282ad06a60c8c22686e28347009400b80bb056d05e6046949281c702341d983b5077244b489083ed1d0d03063368872811b00a4285850d0772141406083a307660ed4046872d1ce243a40b986951f0225e44b18973079e119c872408d81c6117c014850b0a1a2f0c06083a307660ed423f8ba70e2e07cc0bc86f129a61fac38c808d10be23843f0806f00e24f242fd88b6811b117c07180290a1a0e8c23f8ba717861c5c05e81f302f21bc4a6987eb0e3210dc28280c107660ed4046886111ca1f8403781a2811b2f0c37894d30fca08440608c650aee00a4285850d07060e8c01283b3076a0edc1dc83bd0a9a435c86c90dd21be139c2418707011a426415681db8f8215a2046c08d0c020d041528709075d05e6014850b0a1a0ee42828bc301820e8c1d983b7130625e443383bd041a4374241898b0f824e5c29a89230a6e265c34d83652661038e014850b0a1a141406083a307660ed469080e3130625e44b583cf077a435a071c0e308be00a42858bc301820e8c1d983b5042231941b08179016e03ec9e4869503b622dc446832f06c623fc402891a83b700a4285850d0ae600a428580c107462e1c2a8822882f3117c06083a307660ed40bc81a38c3e4f220bccbc30de2534c3f4879f042203046328361076a3484014850b077214141d183b300de05cc0bc85e70d2a3e044b192cd12e505e6014850b0a1a5444014850b01820e8c1d983b529ea068c5c340e3805217ec06083a307660ed426e40c1978605e41d181e101c62e9c41d8399072e00a449783b707720b6445a85050a1a142c23480c1122622e446088b70fae2ea42c888a70fca19d43d984410d821af427684e903b6120c9c287f882f300a40bc83a303c2038c5d38399072e211442e85050a1a0a24143886110ce0f3c30383fe83c307841a2c50d005107860718ba702f2078401440e382f20e641cb8393005224bc07188490a1a142ca7088e1035e0edc1dc854d11e608146d5871c81c705e41cc8397005224bc1d182d70a0a1434285886110ce217c38f885d0e5a117c2a6886f040a36ac071417987320e5c1d18029075224dc0bc85050a1a0d1445c88b511821c7c4514345875205e49568029100e0b4c5bd41798052143449b948b25ae0ea41df89370052141410d850b01960e441cc8397125e0e8c14f82a7078222e445a88c1116e22ac2c88bd50fd21f9445e87d50ee6160498788a72556056c171820302f20d121e0c27b056228221dfd2d70436032c30f82b302010ea6041952d00510e8e1d480290746020ca9643a9874600a442c850d17860e4c1a394b7174e07821a3c0290a1a25642858859041e06bc6328361068e01bc1dc83b712c20d941b48917110e050c3e0856925050d1e42c820d035e1bc42c883470fd6253438c8ba70fc223621d1c0290a1a0e8c014801f002e216404288b312b224cc4a280290a16253c19788fb2556056c17694bf122e3dc444343a3875200a445988fb065e0e8a1d4c0290a1a1a1c01489592556201c17192ad0a160bb44a783a5922e4b5c14f896104224d2c1b28a2c87474f3c05443738de617ec34c434b85620c1a1a3c0c108d6498c40e421d9ff2367c86d42178e0a1bf210ad1e50fc10786307847f0f1906be239837c83031ba42c640eda79e00a2071c3b70772218c3e08850805300a41db83b901da117c39680e30a221f0448c84610f51038e07180ed0b6a07843308347030206bc22f872d0a8a0edc1dc8571042a085c214834b236a08747a1434b876e0ee42588840842f0ecc1db91830ca225c42308960842b078407180ed0b6a19841a38181035e15c437c845f0e5a00a42a283b3076a0edc1dc841b083e0e943288f3124ce085c0e08967016e0acc7b08f8101523ed4205840910ba429c16c876d27dd06be22f80250766005c1db9253042a4fac9be841b01763cb20c0c0ed08be1cb4a4540ed81c607841a3818101da038c014854503c216d41db83b90cc208542b485730f821fdc49189290d361b243768651035d087625981c11f8508561d983b7077245fc8d884b1237106061a580ed01c600a42a281e10b6a0ecc1db83b90cc2060432889290f82264410a917b096246a210ac21512e2164c10e4181876e46bc2c991b881db038c014854503c216d401283b3002e0edc1dc80ed06960e8c28887c1175e1984494865106e602ec23e818123150e8e076834b042a038c2a281e10b6a19841d2865106e6009400b83a327d621da1d1c3b3077215c42c981c114150dce1d983a30b260e141b943a5932210144b8434b81c607841a340ed81c607841a380ec83030ef43d440ed877203b40f083b510d503b607180290a8a07842da83b301da1ea41de86610ad2478c4c840ed81c603b44ac83bd01c615140f085b50766) (ReplayFast.packedGroup 6 0xd6436a80ed06d224ec2a582b701da24ec1ce822f244a1104843905f05aa214c362840512611106912822f0b6615bca5a857108b211f42838d110bfa422a21fc8f706d221e2190c8ad06d221c20e9c3df073a10fc190824103a510fe119823106ae061c1ac869b087a03b41ce88f71206229443c82d30412152c998432187be0c840e9c23304620d5c0c380ed115a22ec43886eb0412074a190c3df01da08cc11883590d360d5c0c3839d087e220444982d30dd60cbc1cd87850f061dac4018321111e1acc29e8543112e13ec445443f801a08bc118823306ae061c0f983590daa1a6c07683df073a16dc2d9855f20ee10fc49d856f092e41cc202893108ee1e8a21fc2d304124cc221ec233045e08c41ac83570da64ba2218c233081708bc94b44098dd216421efc6f705450f4e0a88324879b0cbc94b8906854708cc5e382a287931a7c10883870aee05ec41285570fca4b4c3b98707062a0d221dfc22f046248221dcc365073d07260e4882e873b08c4117920927ee234c11883b910ea08241ce88f10dd60da415b81d30146239c07693cb119d074e11882b70146074a1cec36127ee234c1dc887504120e0c119822f077e0f241e688eb08fa23c43758375119e05ec15a8bad17e211e49678821105a02f446d87730f1215f46ab839d0e0e0c5419288ca879b23c41b08375119e1a7c1dc887514ba11b446b43c9877e4fdc46983b910ea082442380ab11e21bac1ba92fd119d0efe1dc88750abe23c21dcc37f077e23ac01183b90a6e01cc20b88f10ab2151c46f88e70312148c263852e877f0ee42a988f087730dfc1dc88cf27ee234c1d98847041a0efc47586f108e2163c3f3880316ca23c21e0c69f26610efe00693f711a616dc2d98015077e159c2b188df23d223c4473849706ca235c23783bd229e453423b840511b50efe00a807311b6235c1e3931d0a12140c46f88e3077a4c121dcc23304620de452a43b78aaa4b521dac14306090ece05b949a8753052418540ed832603b21d2c00d04360e9403c93db26264dd21d2c00d01fe4ae40649312842b08549e943a3801a0f7a1bec5d9052249f21afc4ef02a50d4e0669434868f1a3c34986e2868b025c98143418c321884a9c41df82a6077c8e7433f8c1e1332191c5c70b7e3ffa18fc6710bc90b162858568854b011c042428f851e53f4877841b21bd0a3e87590f70842436a110c00d0d4a4752038c83f10e201c44424155918e21b4038895e81db08cc11886a706bd038e104820710a502a6105855508e202ac91c408d8aae1aca014d4b5293500962b9852e803f2b0c5108a9b267e2b1a00bc3f32235003600680250052005c14a829d23ae2e9caa4808301d9005e01485fb001b00940068155063e02340548bc3054a216400b801f010a038c076c34508fd02a601486f3003e16c413083b51a424aa411080a905a6236446688dd068a23b410886f108ce16443f487d50a0a4c3c472408d863e0554006801f004a16c4130801701da0b14191801f0b6209841da8d2125520d140468909051e23f2046c33f0482023219fc8ed11ba0a3e2338340811b023419f88ec811b02341d983b5068248743c2874d25be0a3a19fc08d005225ac96187590ed60c842828982858b023401483b511f6216469092a9129a2364062860904820b143ac87550ed61e0419087ef12a614044ac40ed8152007c00b80ed064702140468e6a863f005c00f80db010a0554006808d063e24cc735431f801a005c00f80db010a038c04683b3076a39fc74083eb0c3e3a2a071c08d07660ed473f80e31d01055600f80250b6209844538155108a22cc18f845f08d21cb445a431f80520c7c1a2835311810c7e45980290a0a0d1460088b9118202a45d482a51169055695488a311660ed469088b50c1200a4282850d11721ef4460400d803e00942d8826100520ed4282850d0a16003445988a7117222dc46081551a424aa445a88a3035f18243de415582aa19b42bd8387116602341db83b9108a2ea410781af116a1c5c05e81f30a9a162c3f487e50fce1f543b58707100621cc18f88bd0f8214d4455869b11920cfc37486b2801b007c01285b104c20c8c1a380290a161434006895910b20df44998353928a0d060468228801b0234038834110ce217c1388241109200346ca85370b9d0d1e47d807110990c8e012801f0b6209841da806f011a0ecc191834104e2530a1a0c08d07660ed483483ed20cd0c8e01486f3044202a400f85b104c24aa445988fb07de2362152c3b7174e1b145ca42298de24b720d1ce8107d63a2a0bcc3ed07f244c2071c3e91d090096014850d0a16038c4ac894f004a00a40ad8bc3161652fc48b888706c605e2012c0290a16038c4a7850d12b20ee44038025255a4aac0ad8bc3047e0b8c1c7808d003e0ecc00b817502e6021436192d701961a5424283cd0749038e0148807004a4ab45d3850b0a1a4aac0ad8bc3047e0ed41dc85f9071e023400f83b3002e038c1148175010a032c58581a30d861a5424282ff04062eec5c3843d173e448a0d1c08d07660ed41db896312e6068c1e780b71e26446c21191288453038c0148807004a4ab4285850d02b62f0c94f9275174e00a404683b3076a0ee458581a30d861a542f541a3811a068a071c029100e00949568ba70a161434955815b17860ed41dc85f9011a)) (q (ReplayFast.packedGroup 6 0xa922a2c5d7078e003c00883e50832151424392028b6b17141418bf318ed00060008009025d0f563cc83d4891b043424645b18442121c0ca45918106187c9bc458d8db21b3434c4589844e335a0e4c5db226503060e480c0801b00345764579801a2e322a8c00d2731114e0068452890f00342434545801a2f2a24cc00d09310136006804c8a870034a924541801a4d8a29ec00d1bf514e6006866e829700340a5451b801a4c6a28bc00d23a9145600690f08a0f00349914501801a1e82050c00d014113d60068c5a82cf00340b344ed801a529a274c00d29110be600682f889cf0034a4744dd801a51a224ec00d199d125e0068c1c891f00349ed4485801a373a241c00d27bd11e600693bc828300340a04139801a04e2235c00d0c25119e00693aa88b30034989444d801a4dca220c00d253110fe006907c837300340dc4439801a48c20afc00d02bd0ff600691e08057003401543df801a16ea1e6c02906f6214a1dcc43112190ed636a862483ef07d40fb43b38b6617f2102c6eb0409075e10581d68737151c5da43538cd6145a0bec36902f90d0e00387be867b099c38242af80820aba18ec06f1951074e2db81d28637190437a42c381aa1f4a0d2c5c703490a8e2e08d0484db13541e2418d831a1272013c0271a6d08c600682b9073a4aba0d4c3670351075e374925883a719e46e541558dd6514a0a8cd07193d04d60c18134828f085c7ec8fef04ea391208ac37f0051033606687a281cf04542ab80e6822b224c29e889681cf152c4c4408d8f021d543c38389017e0834411831d03c901ce375839f1a7a20fa014c029054617ec0cc402987be0e74119823103a600a403988ad1222526c0468d0d016e214c16a80e7028e0cf408a8fe6828f08cc1188fed022b09a40eb40e7846608bc1189051067a414a046d49b07be22b4201839d05720074117808d05aa214c362893101ce3f7413e8e5d022a1f8c838843920e9039e1ce82310576099c7f4408da9360f7c456822f01cd01ce01481d307be0e74117808d05a601cca4d80b71a1a039ea7d861f219e4b04a814073811a074c1ce82d301ce0f7c0398d0c81cf0074117801520ae3fc413580851cd902360e983df073a0e2415c8233045e08c446388a904da1bac04688a11086415c6929097216a02fc10683b905860d0c3c3878103ca4ff40a8831b0cc60cb4452408da936028c37580b710e208249e5407384660ed2014c1d307be00a4046807311020f7c456839d0766214c16a822f01cd01ce1ef822f073601cc686826d0766039ea4d95231c86187c674952b089a3fdc1358e7280e70f7c1cd857f004616cc03982232936348c86680b7082e34841a9846727d501ce1ef839b293643349159225296a158c039408d8052074c1ef80e702aa0e6c046899506ca2482046c08d0a6e0f7c686853b0aa6263c0c48b0c811b05541ef8d0d04620ecc15b86f104220e74051814706ca02349b8884e828f0e7443680bf028d09b64638365115105561ef8d0d046222b44a3893f0dd2154c15b839d016e055416a885281cf00a41ef839d01ce22b44a38881127e154c13682d5293602dc429426d87be251c3748231056e05561ce80a3016e214c05f820f028f11c40a3858e81cf00a4073889d132a526c05186f1073a02dc43684711b21039e1ef802907360e7411786eb04da1e1c3c1871b100605541e6949b01460ff405b855310ca02fc10680e720ae09ac7f8443d8312084c63543fd8aa6225a1e6c553117d0e6e1ce82b905a62284a4d80b710e109b6119822f07364b641e688be82ab1bac01481d30d660e74118869f1152248443e82d325aa0adc046c0b708e2213a014c1d307be0e740cb8d0d02aa00a4046817b122222a449085570f3902361ef81d3032e34340aa802904da1e1c415808d073a1bac1048d3d05a6526c45488bf01464f0a046c911127e1a7c374808c84db1cbc1ef81d3032e34340aa8029046209b449f946b1b2d09b6397823307fa34f43c1880304da24842ab8bd102524f1c5f2426d8e5e09b41fec39d05a6526c3ba88be84db157c21e402982aa074c2bf83df032e34341ce85b304da244445482d30abe11040148223087e526c69190cd1a42119c1a9426d87fa0f7c456822f0b6614242868935128609b42fe8651203511061179077202e4fac13595231d290ff61ef839d05721bac104844105a62284a4d93eb01460ff2220c197087a14dc9f58028887b34f43c1880306431bac5b2415587be074c0cb8d0d073a008c4a388c7124e0b4c190843d08be4b544ca847708fa548c20b81551d2110f6190817b07be251c463839d05a608c4220843d132911062208585118e0e741ef894705a6065c2d98459019a088c9f586c51a42348ca4d810308cf47e407c4459918e0e741ef894705a6548c0aa8e6c8883231c1ce83df128e0b4c21fd49b2456433221ec6f128d61dc2190c17b0a6e0c84486843d0aaa265221ec3df128e10fc4b78477087910fe104843f08be10f610f843c887f0e740628609071208cc11783d30e6510f6119839d057216cc2ce86cb02c50c861ef8947118e0e74169822f2a29074e0e988c7087a24341ce83df128e08bc1f741d3846608c41ab8187087a0f7c1ce822f03a60c8421f844107de2202226d22520b511061ce83df046608c41ab818703a60c8421e843f0482) (ReplayFast.packedGroup 6 0x8040e28a2b09523032088c111038a0f3462a8bfb0b1216142c1840f17f20fac6aa8c3a8223187c0f78c8300ea080408884c11bea0dc46ff8817197904460e281ef1906103c1b88dff097a170c01f8d7903fa1b6c94e86810eae37d46378d5b06520c84088837d062633d21e6c3cd081e15fc2c181730a1e12a403a820109a213040e2840d2496317a206c1c5081a492c0e243cd80ea08042858c0c877335d46a28c2c8483018414892f0838b071420780750402133c1d341c5838a162461a81ef18ea00dc1e68dc300ea080460684c11b5e090440587252402065c1dc4241838a01d41008c0d0952187c62a83cd1b86090463b8d6e83df05cc20741c5982636946d481c5083e30d20e2cda900ea0804367857f03de16146958d6f2452506c1ca81c51b150f3603a8201079a30322c4c795081f01d410081fd03de103c2698176881f01d410081fd0afe1604a5f856a881b334c9238cc2838b07141dc43ef8e7a1c0ca2f43d7806609ac70443d38b86516a1e8d21307810f3603a84d104010f06019805104d601da1dcc0751a5a08021b8c075040213441b843b786261a5a1d1c5830b0235645fe8de4822b0454528439f866a0f5a1b8c69525390c86313862b0c5a49ec6af43198032021203ac3210dbe1b3c31283190b0a1604209857f00ea31146d24075863216142c084131a660c8462a85e90afe10b42df8c3f08fe036c07d8bf707f200d414585f10ffa1c3c03a805100a61032190c3190b0a1604209832125823694213861f1bc50c8661f861f0856378a18cc41d084a1084190861f06310c862108425083a31542bf8585064230d46d4847f195e34ac07d8bed01b62afc019840f0f8e1cec18a840c864315fc2c292c1188a310a18ccda92582310a18ad1e70f850906315862d1b5e31bc6a841e58a422dca0ccc04d0bee0f7a08aca3d14810426336936081df154c96940ed8cb60f7a073c37f074502b616b82d914e501c65828b5b15760fbc5924059821a12cc245402785f60bfc3bb402380460e74014822f004e0dec1ba891108620fbc47a4027804600a41bd837f004e22041ce822f08620fbc43c402780520dfca5a80ad01de01c4014837b06fe0164011839d05aa02fc11780ab011a4a8c01340ad80e200a41bd837f00b2008c1ce82d506c202b434f855f266102b601180ad073a01c416a822f01563bcc12083b8815b00a41bf94b480e3008c13280ad01da21b2013cee125f23bca011c023004e21b202cc20d040e2202013c02302120e7405f807100b200a41b0838904660dfc1ba80ef124e2274106817b0c1a039c013878d13321bbc1cf878703ca0ee408a833121650456117831506324152084c39d05ae03be014837b128d008e0388023073a03bc16b811500b200a41bd837512221834073878d12861b9c44082070abe532a077c02906fe00a441f855f079a0dd4375884f175a20b43c49237033217ec43484310662212a011c02301db4fdc429802906c20dfc1ba883f109e157c10483c0804701c402c80e70c1a1e34014802308de256c1bf837b06ea1b9c442892d122a02ac2af8e96804700541e380e700520d84011801506fe0dec1ba80bb1e0e02aca80888110fa08341e040e78c3e0662071c6eb1b2101c6421802906fe0dec1ba8871118e01c445688a91a7a1e1c397808c80e30e7415c807080e711c42a992d480b30164039846508de252a046c2070abe0f42039c85b00b2118442b40598052016408a8073011a038c1ba892081c700a407180e706f600a41ba891081cf00a41b0839d05ae0eda071c02906c20e7443e80ed06e2227444080e705ae4b52046c073109e0dd4014407380b200a41b083d300e62194190810880e700a41bd8073041e0e7405f83d3067604540148361045e023496c87870e3603bc03794870bf217ac7f2408d8b122202039c059132a01641e98969022a225c302893f02f60e74304857d00520d8403980e30dd61e0404693fc87a7045402c839d00520f4c16b85ed0ba60dec49f45ed80520dec44045d380520dec1ce83d305ae16269a3894687a7045402c839d10b621942be80c5064221b4429883f02f6082c0148361073a0e24119822f104a0f243f2884b07a61c1a190c393079904268b0885281c700a41b0839d046608bc49f8969120e1bac502839f13021e1c3dd9319079e255a038c5ed11420b4c4294059845e01c402c95231086390c2f580ad90860e7416983cc80b301c4436885b022a20fc014822f044a214c071860706ea213c309883f02f61bac132883900520d841ce822f0abe0c8497e81a90ba620ac05680a705761eec6758fe126320164084858880e304543028029073a01c416b837512220e7416b8881128e00a41b0822f296a157c055938b05763be42c98ef680e304540388607822a08bca5a94870c0e184e30f82948c0f0994119822f1e0e417485b8ff9007208d439d91e7218206641898e3911f243922fcc39d017e22a44638871115a02ac57045ed873a0ae416a88a080e318140148361073a17e416b85ed0dd601cc6c887870e361f8405580708c0b0dec014417d815605f21cdd35f073517e61ce822f115a548c72182d50bd517b61179523118e390c2f5c61f2459176e0fa81ed2a5101ae0358cb28ba3064c353837528e1173e1099287038d16ee06a802a887b159421e42a580c6))) (q (q (ReplayFast.packedGroup 6 0xc82303c6630c0e212a3edc7db1cc6099c7294887831207dc0c386a8910b004420c4883828a04dc015488189ae1354187487f87e2407243ed1ff15211636305858c84bb08fc12e8371800e0dc2116c669045903065458a7d155a2aac0608aa890f7461c9298f2c839f2acc5578557143d073601481cd039e01142a045258a4a490a337c1f50cdd21762a9885c90f3109c888487786aa048417d4857a22639f480187c722310a8615080868a671a9c299432d871e057c01581fd02420cb20c6c02b082e063224cc499176d17fe2ff88571dc921d620d8f4090e73a248a38285201d21be5aa8b5d16322d9c0d78af290db1ba493b486ba8a208ea434c42b083a109c794486785da4c1a432c54d2a15218e8f5929e8d5f2a0c5398ac915721184357454d8aaa1534510486183de4efa42fc4a70cc121762af8a2490b710b42148df690b300fc764467b8cf61792299c5330a6a130493748578bfe41e2429d507227610a478d48518c1e472a427ceff218210a485d484d8a7206c2425cff920ba09a486048499b920c2a423c03327c921165138a1906622872421ce9310860fec1fb9124908739fc1fa8e8a908316bc330475780621d5a41fc1490a0d20f679588af1c4920ee1c783df0cfa0ee40b14839952e45845574835952e08a4557482f95aa458455244f780d613dc0fe482d950e2a941988ad69047435473683f9219503be58f8a97156603bc557481d843613a494f47518ea24ac240dcfff1fea0fac7f948158c860c1a405c64f0852106c7824807807e3d62402c3b90a2d1fee33e83288ff319f498347f787be1fd61dc84a706151fbea6d92eb1f591f8e71a83f71c6a0fc48bc8fab096a45ca3e0d28723de1f021ffd1c5079e07541ff47e18dda4a549e8474d894e1d323efc7c105251f6e13e82711fc51f5ea46856e8fa722a446388bf03ae21c23e6c0c9018e13a23e1c09708b91f062ec840e8f7f020c10d930b018e0324a43932109d3051427447bd896e3e2a276c67f09d91eee1c6846704011ede20d8f3e82a305449a1934d205d1ea690281528f4315fc93740fd83da07fc07e43b58d920ed23cec06904b51e661b8840e8f2b19ac116478f8b8204aa3c5c67d04011e1603282608a8700642a147718ee2388c1fc8f368f0715cc2b784c10f811e0654b8ab30f6e2aba167c2b9073a0e4410082cf0cfa1784130477fa5c64e1c3e047798416081c4db477584020dc433e82608eb71d6c77247719e4e3cbc1f98e208edb05cc18544b9897212aa3b5c4ab097a4a3a2a1c00f0a851da63d3867b07bd07760ee80a88eb73b9c1f58ef08eb3108c81c475593c2280419889cc8e9b15fc2714739890e52121d1c3a324dd1cde39b84b90976449a39bd123097a4522399c4b71f2919f633e867907bd1cb61c883fd019518b60f581f90c5a05da393c1ed03fe040a38fc213038d0e061c0915d22ce0fac8ab471d8de603b438dc5390d311c5e0b5817103f91c265b58f1c8e0f027420b414b805207cc0f5814b038d1c1611f800707720f7a2b5d111222a108488b4025804a15aa360cb470d82453a37ec23f000e07f40af840e8a87006c2a146f583e607ac0e546e38da61b2434c46df837606d40fe46db83a215a2186c4a707720c3236ac2130f911b065a386c08d9f197418746c1a2ca10848af44f789ee0f8235ec61f01fd1ad60b6817503f91636076858c8d6315040fe46a5823200aa20ac48708291a861c682f30b0200aa343c9cb13ea0cc44ee468598d24fba080c1ed03fe040233ac4870a5919c64e282d313c919be36b85328cdb17146c6466793de0b5c5a6466596a20cc458e4663a0164304133906a8c0f09bc13d8fe08b6327044ee82d31365007600d801d003217d42d84221900e17f42ea91ce83630e34110820082df04046898127090505a6024816902de160430380bb0362017a327cf0321b6107c86c464da1d25414a6342eba5820baa31ec1eb263d18ce1c7815b03f918b609b81450461032e10d80cb03f90d6e1ad827d04fe3b1a303c0230b0201240a080ba80d301a403281fc8c0b0fe41428a2a8bbb014c14683f3006201da2bac5dd0aea47fa255c60509563f4425b8fae895712ac2568fb48c0b48447ea45f9a40a31822f6c69f06ce15721add001220e0a1473d407583260d741ad811728b21f02035c07500d5072603a81c88a8b01d42a2434180ea0d021a3c075068d17ae03a8b2c8bd301d45ab45d380ea288a2c4c0750ff5161603a876881f301d407c458380ea550a2c0c075293115fe03a863c894f01d4a9c440f80ea3952206c07525950f4e03a954a879b01d467c43b980ea4d521d1c0752765017e03a805e86e301d493c432180ea20d20dcc0750371080e03a9202840301d437141fd80ea080a0f7cca51a0239e20e2c6e7289d044603a806b07c501d603a81c50852044203ac1fd1a8a07bc0e280750222106c63f41fd822207142c085850826106c61f4075982607140fe811100ea106c6f8407586e201d20fec111038a080420d8c13074607140fe83d2840307142e181fd1cc901d60e28c550b7e17a40fe803f0222106c03a83c30f1e1c0c60982011c0a34ca03ac111038a106c2148075094e09dc1dc407580ea080608881c5083616042c28413197101d603a81fd8b0a160c2078bf9022207141f485810836104c6e3407580ea) (ReplayFast.packedGroup 6 0x8b453f424984920b02205c2fb06ea0b32192c02902821c7a10dc7fb045e0c9203cc0790436102c3fc442f885e4d642c74507914a12e643487b6895f12bc25c919089b71184a1944979d0a09f4805448f892e4ae223dc6f30466185c40243a58c2e18742ec883a843701e410d815b046619f41c78e1505de0bb41ef8441239e0e9412c862104021aa4418848f103910ee52f90048793402c515911e86fb09fc89e430d8dce136a07ad46f0a3501e603c830d0bee0df405880b50436020ca4385910e5a0f2407a86fd05250f261be80b5016201e40419487061a1644396821b0e4e1f7a1bec7bf00f10c86429832108563c42186c079053a020c03c4309958a2a0454d40c5893207f203cc0c5016a02c40518079056a187c014821b074a0ff400d8137103a0c14079940b0532048609081fc859f42e473e827120c906be0e78aaf25a62a5a062c0c50d7a01e2062c0c500f20df4954861f0c3a04040d785fd170a05cc1e680c7059b0adc3e59424835f01e406280290c2e187c30e81010a2e1a541dc8173061103f67878429222103161b0807906fa4eec30f861d281604040d780c50bfa2c7c1e681a704920b3434d882d29de21142368a5c818b4eec03c86170c3a06bc1be92a90c3e502c16786c504920dd4080836106fe03141b080fd117e21c446388a908da10ea062c8b114da29f45598aaf152e2a9c50f94cf109a03141e48a8a8493092430342cf8c3e069a124c5ff04f6202a0d7c0790c3e502c16081a795b22e1207ec5f50c3a185c1ef80ed07721db203cc1af01fa00a403c82cf062a02d405880b701460e349dd82b310c21ddc186845f01ea18643108249105a53bc422850706c61ba409481a70e2d0926960838d0ade00a4283814904920d8c42f8b9d003d0d8e531950a861b0ed445b41af8de603f40148079059e0c5405b92c9071a4eec15985390e362184186864908be11ec30c865f04021a6c28288af0a9a53b444c8acd15662a1c55e81af14ed0c5607d82b505660ed4014835906ba04841d2430d805228fc3798699249e0032167c079059e0dd415b802905563a9498480c910390b9e50f8ab306d22a5a167c07906ea00a415b82ab091e0bcc09b830483af1bcc34c40fd86ea01e206dca47066628d203cc1d700f202d405880b7014603f49dd80db056a0acc014886125ae032c167883f105a2114a7783fd10c6141c40e857314b604a4027901721a63a548a88eb307ee3e4a167d0032232427485c88571cfa2c3c630873b062a41920ebc079016e03f49dd80db01f60ad415992d728021ca406581d7163e53bca05838108da06fc86741d7a13a419485c82e7037e444a07bd20b29e503be065882d108a53bc0eb850080af0d8c02b4079a7760b3403c8ea510c2032c3e9821b26121f340bb40cb918222f203cc2cd01fa01e40b980cb0c32188407b80ef07221a3496b82a9059e226c2bc830d0d5103be07e82cd019603dc22f93bb28021ca4077882d108a53bc42e86e9104a1f9c4018bad0a032a2453c8331152503be9dd82cd04362c9c0b68173281603bc1b08d0d2a1a509418783050a02008432e82fa81df05b4a0587d301de140427f86af113e212c9694501803e14041de8413000a125a280c573003e44dc1de8f108197086c593816d28164eec1da81011a262e14065879d018e2b643948501113a20b4a77885d27fe2292280c2c1082e34840df884e8643214c89142cd86fe00a429e8515294903f637980fd056a00a438d86490a720acc96b80b701464eec06d858d0cbe18941e5845f08f603ec4308505114e22bc10094ed14b61a6c2c588990fce21bc54a8be9145103f61668ea501fa3844280861910f611ec9dd821b2612141406580c90f3a0f8446542cd8a0203dc30c887b08f61bcc9dd88c90cb6141403c8bf9119608bca00940306420b3415485790d51232e18f87290e3a34343e948c98e3608cc3b6487b8de60dfc014871b0a7a197ca52817310f5140637992bf0e9618942c680290e520d841bf87d280d31be411193eb08fa02d405880b7101e0ed4034860d056a00a414b807b01e614040c6436385a60da41b18ae880af0b4c02b48c5950a2b2ca108aba91832ce41b48363152922ee45d838102a2193445e908b04fe099c59183e9210922f65148a1b143922ee50f8a2f1482045416994fa9173156c2af8ba4916f4de41ae48b58dd6082497e418d833212740c68570915f1abc55743e7971629345a883e7115d22ce5d28b3f06ca2d7a457ca4d266e2cea456c2b50d79191e24386469157021c18648a7800e00140878ba30b8e08e4624873f17c22f7c3af8d68914b46ac8c384231e8d18d631a8e948ea31d449d248a38afe19d2450c3631679226e15892d68fb7154c44d426b8fb639dc82f826b1ff9227e2c38781153a2a6453d81af14d51dae947876b254e12aa44ed3930add18d68b490170c6a456a425c553113a1554519884b145122762a985551491226e374926d288522663748bf50b1d21eea8892908f6f21ec92987b6912f20c40c64069a57e18940349494912b0b8c6ab489388820802173c2bb05cd22465cd91228ed31da41004069847e001c030937900d1223e1b381d6911b17c49a8880c9117085c7f78e4704e23f6a444c639024d212e1698228867b183ca7c4217842e0cf413e827b1cb5198e11786d30cfa)) (q (ReplayFast.packedGroup 6 0xa4c0a393f70146207463686170c3a0acc15a88ab061e102c18286bd07be192428484ff0bae0f3411083cf0d36009c4fd88af06c644eca76889910591e5654b8ab114fa2acc50f87951551073e54b82e7039e020ca7845cf8286173a413c1f308b5207605c80b307fa49d240ac81510fe392240ac3e907ee392a407c73d0b8237123dbc6830b7a0c62264c4c907c1068e89f8f1f0852449a0bcd4eb0f6d005e00b81790345202e32889b48f170a6c07b878a900b111c0fe47fb895249bc36147efa222419473e91192006173458793511b7d06063748bf503011f7e4dd89b106ca26ba3e9cb810ad11f361f48eae827f205409f47c381221f0a302ce751ff243e430290da8f9700a415a82b30f6e4f9c90480828ebb42ec3ae8e6a8f7f037473f84231d051bf684f94c10df91ede85d9055218e3fbc19185cd1119136e4db899d1376223c4d7409f813e136a385c70b20da0aec850479d93623a644db478ba9d620d23b5c9b1136e2d644dd4763936226741b489ba8e671cdc7c587331f311d761fb90c08eaf154c44c4017a24a005c73f474781321062396c46f08da26da079ce4301e610ec2e0872d06de08e2396c73d0e0617c42e6906720d610a477a4727813207f2385d123228e3a240c7906c8dfb44f488f906b1d0a063e2df818e8d8b1ddc20946bd89a6134418746b985ae0cc453346af8b0202ea041c0830d5d09d613a83bd018d04fe183813f061d09d613a826f050e397a13ace6f04ea4162357cb09136506e653580bf247904ee09d81b88d1b2a8c16b8a748cff09ec1438e4e8ceb183c12441d996a20cd45c4406780ce0762331c02908fd197e4d689b88cb34b1c97846539c3e3c741428ee28c9f4c3410545ed88b6035497842179ff239d414090c0828f051c4458217240d0cae33e832a85a3185416845df936611c455740df81be26ca168c0d705a10c9e33e83268bab00d401f8e308b63047417d45a38cb2168c329415f82be4a222c8c70b00050c861908853223d153626885728a0f2acc54b8365151512be25783e488c7141c238846313bd141e65089e485f340ec81141e985f2141c0f4854c8b1f10a443a44bb910e071a11ec479047912be92181c883d310b48b641bd83e207a20dbc1bd036e07f2090d3770175047608e812089571dac25584bb095d15e636e86d10d311496a128351056d0d3689b834d0a4a108478a4561a9fe14747c045518a3a12822a6cf2b084a45ea144c28904f6410225cd189097246b2266c46b099914f615d859e86fb0df48054525a26e3c4223cc04108f1146e2aa8a508a2b0e3c3c544dd9dc23fcc2118ff689b72cc423944b988463d22256c76308f208d224ecac12751124e3f79185095a462a247c3510559120e5598a8b155e17b450f447d8076216223cc039007a3b4a239d54717024e92230c4930ce9116654d8ac706d22882226c369166910fe7f98ffb09663d62205cb21061d0f3e26e845a862b095c18a43b38da604621cfd0e321e6108c78643718b8209fc3ae432d865a0dc481284251dc90dc621084231ddd0cb6774901f085a40da07ac029004619f407a431ba0123b8c211900483d307a40e341b18de606c218cc4b50ead0c561df83de85f3117c25c42f78aaa22e216ec6cb0cc5009e31d802684934fec2a841a78abe069a0b3c67f02cd08b61df843e8417082c90c4223847e0dc210ac0390eb9069e1b3938a831f09e43a3418da8de11e20b7c4c52889057e8f991fe823300a401183df08821792081ca5b1172295a080c80b0c9e43ac2118f0681ff0b5c50e40f394de4492073c39505b9032615d89aa818f0e7c58a833316c102d64e180b4816f11cc10a40b5953626d416b8a708163447c7c884bd227d020e2d882d505b22baa03fc043017601ee008831880f31474a5c40698c76222202fca9f14d62a2426d8a98805301e49f5847d04461be402f880f076a1b84306806929d2040c9179315016e02d4064802908b2013444b857105ee1272034c07908fa017c407860b0c1a0ed49f586f900fe02dc05a80b1056a00a4041806900f60be40c6408380f211f402f807f056a490405b80a3101e1834a8282eb0c164fac29b90ff04464af418a87291176032c1c08ab3152e22d4545407f80f2143403c8bf100ba05cc23e805f018e4b3c689807f00f2203c30593eb27e2020c11983de81074fc4424405f80f2143402f4071953a2a6453583cf08c2063a02fc07921fe11f4111805f115a040c07f8029018e02d4226807908fa017c07f82b3115a4de439393eb0df235242fe83cd00e20d5c92185610cc20c1a038c07908fa03fc05a8223020600a4241922f02324a7a02fc08300f211f417593eb0766017c03880a3016e03cc28481730ae2021c0b6848e80e317f42ea83b300f24fac23e822302024b3c10181730a0601fc284831b02dd017e2fe85d51a9201e487f824108fa0bac9f5822300e2028c05a80b101e60a64101805f10ee1ad202fc5fd0baa0ecc196815f0bbe149402f40718bfa175403c847d0c2e1be43ee92ef21fe09049f58bf102024b3c0d380bd018e080c0b9832b044a1a6c96782e30766352412082eb0bce14dc205812509f2142412480e7059a0dd4065806f05822c7c124882d108a01c4230822d0d661ae437388c4845b209c410879f0ee64b346ab8a8e80e301c455b8ab51532) (q (ReplayFast.packedGroup 6 0x43845158ffe84630aa4118463586ea1aa22f4d225056d114e0118c6d08a516ee2268c608b23549c06980d707c115262a48bb284e309c41338e4e8b072cbc9d242c98b2201da118c2310591156e2ad8f828adb289c05589b88ad7164c255455b9c7a037476d4557a58a551c599432597760c942b94165847e001c2d781650b0514d605980b9005504ee11f80070275140627784a2889b4b1495d822d2a360b221a2c34525a243da1a2d5011e06109c78341c783e607ac0e3433b9d723fe487c82851ce9045608a8345089a0cec1b3811489d31d64813447f81a216ea032c06508b5116622d80d1083110d636685e487a30f6433d4371983e20121b5c64116fd0d8e8c0841f1e5d0d762e6836a86b306942e285c1232d0d3e2ad855914510d164508b54866f15642ad8a50862f032c31a418b8eee46741ac83570c82062a184d1931ea6108c8db42f7a376470c258918684eb062429741958e720652114cac304522a6a091c1232201073e3d5843483773b442118f9e828f00ec77540f78da61b6436e8768818b111c06240ed9c3a0a347784071837606d42f44027a092463c7e784b11f65007e07680270de61a0401480230b1a051c9fb829b059e007c0e782b505621c6c29c871d0c4a4824285850d0cb60c0c2a681190b92117c23f807123a2110c07b832d077a08d4407817e839f007c0148023059e03b414d93f7028e009c37980cb0e36142c28686490a9a120c39680f7077a45442ac82f71451007e0148023059e03b414d93f7028e009c2c6801f0de60e341ba871b0a721414285850d068e15340e88afd10ca073c23f939504ea01c418480b5077a454483f8ea323261d8c1ca831701ba3cb218bcfb1056649c4852803d05760dc2184c8232a2e116213ac17106ea00a4011858d0de61a3c18087bb066e0c7c1ee84e8839f009c07681af8052008c0cdc58d0265051e72180ed804e1bcc30b80290046213430f850d27ee17d42fd82cf01da142c2b981470196066c01386f30c2e00a4011884d0c3e14342fd82cf028e142c2b993f703d206bc03893952a8106be06580290e5a03dc5c983bd137620bc79581ab81ba3a7a0cdc2b5061e0d1436040f7805228844da8ac3158e4d1c54640f385ae285a038c023059e073a00fc0270de600a4011807127ee0a6c29c850b0a1a007c079845f0c3211fc3c580f7272a020c00b8709088644dc3df86db0fbe1e72079c01f00e2210c079401f804e00a401180710a1a142c14d93f70d02390c15982b524121fbc167801e831f121c29a4071804e1bcc01480230bea187c30b850d0a7201c46bb82010a16121c2b4832080e3009c30f850d27ee17ec014888b056601c490480830e5a447c28580db877a02d200fc01f039e032c3bb856d0ef62242013c02900460b3c01340c78cca2e2204ac0db1089015e0638308804f015c013802927ee0a6c0cd818f0356025428482750cbe211418480ab2676164c3164095804e066c9fb829b0356063c02b8029035e197c41688450e5a53bc42e882501561f9c3b893530e5611fc04684430a021e0c04a41af804e390a0d5c18f004e0a6c9fb8057005203dca7588430e12005c0d5850308ee164c2649136835711fc3b584430f7d063e013819b05364fdc58f818e833700a40118136831f009c14d93f700ae00a407b8ab11566287c54b82e713661b9c05592511e3a3c4470f8ef51b22063a077c2e7035d036e06d8335065e28ea074ca370662293a071c56d095502567a98f2d07f238a202bc0271c8600a401193f70536015c09b809502924c0c184809301222c7c1de80050e2d025602b8029004e390c14d93f7004604dc32f8845040e20b41599209056a02540519287103a03bc22f94ef01c60c3c074864902f31a6c3ab40efa7ee0ed451f835d239e03ba02bc2b5004e0a6c9fb8e43012a00a402b8345260615ac049809106c6032a02bc027012a0acc721829b02f2066c90493f700520ad4943805708be212c40e8ae70ed5066e8a391231d120fe43854057a4120a6c9fb8029076a210c038835d00ae1bf443c870a81d3197c10386e90416155c3f387eb0e561c640d5850106ea535c1a786490ea60f4435c8a6b14f60e2405f866b01d21f841fc8fb120fe45440cd831723f91d4e3f887890fd61c6469e875281c72a5c1738ab31366038c53640959022507c014802710220a6c9fb8e43056a4c0c04a8093076a28fc1ae91cf01963a3c58f87ca90230ad4408881d8a12102a3a9ca6b0ea626c2408c6bd0ae51f760ae858287a31a344dc42cf859e0f42013c61f004d015e02b80ca8ebb087c8f74675807e00d4719411180d607f408880d1005518b623783bd1021173e23780ab1079101e31691f487a30dfc2e742cf8286207202bc2cf00ae267c16a840686c70e3438b41378cfa473a038c1470eba3fbc85d8e6b20aa0f4440640278526051c9fb8029004e05240a18137028a19d403886170c3a17f411087dd06c6020c05a83bd000a0f34418865f108a11bc408483186420b04290857080e300a4013814302920a4c981809301220ad46a4866128ca1c5a013c293028e4fdc2f3802900464a1c31e941123ea009c30b861d1a9217f411087dd079a0f3c1b180831062197c237868d0d7220f406e80ab00e21b5442248318642273c16043639ce22c7c42740278052008c31e91f52822) (ReplayFast.packedGroup 6 0x3dc00c80210022121409e861f03320f1c09f8141000a1e2421681f59062021a0a0c4a707725074185413d86fa098a07bc6170c3e18740148023033203dc0a0813d001e0f1c0a783b6827b04f41db8165a5822d020a0c61d01ee187c01480230332185c19385fb0bee143c1e28165058605040fa85db097210620fac0290046066433d84a729790596287802302ca0f8c0a085db0fb90596287807d28ee50740d8806d049e059207bc61f0c3a00a401181990c2e0c9c2fd80f70a1e05740fa82c3082e27ec3378549027d03de30f861d0052008c0cc8617064e17dc2f4848b01ee152420c8615027e019c4fd82c3052503de26384870bf214c40fb81f301ee116c0a9941c8bd3185c30f861d0052008c26183c7001e17a436986dd107e18542fc88270a61185630f86170052152420c813f08aa27ea2f4c61f0c2e1874014802303ee152420c813f13f62e5c27f806689171d34043885b00090a4e0148023027107d630b8029004617dc30e888307be1fdc0fa883727e2020414943b78bb61d32193c61f0c3a2f4a17bd5470bd109be30f861d0052008c0cc41f7890e07dc91141b1a40a1c14926413f9bee185c30e8029004644ec09f82650bee0664313857f094e0ee481f830b2376470c88683070b8a08dc8f583b102260ad4158873b230e0bdc7a388a5215604143e2804104561a5c1db87110916013c18890890a22139413185570f0504fe9fb802921ee37dc30e886f0d3604fc94d908904de088489d90f70cbe20b45e98533041e21b40c08361072a192455186511cce015a09fc0291bee21bc36986170c3a008c3408695036211ec28b857f064e04fc15a830b0e1647ac17b43278c2e37dc30e80290046145c2bf91bb08f6443434a91c30bea1a0443786d3062220ec19387670536461c96391eb05620c3a137c26f227517e62d792230e0e1182194c06d0bc60f941f18c95045e1a4c1ef86370c761e9c30a85f8853707e4194878482d320c40248169053604ec0b5487b82d220c615a883123d6028c14c8306906305cc003823f09c2007a368c8790dae1b441c8817323d620c243cc007047e507243bc37f06f6292212ac255026d1f4e37c92be8a77084c014802306f24ebc84680b907f9123e29d854715a9076e0a1850b0a0a14340c3821306f2072c3e984a310ee123c0ed48778052008c1098379211a4ebc05c83fd0ba6142c0c381cb0a1a1f4c06a86a081d7028c07540df87f6037a40fd367103d21d63158d0287431bbc19a82d9074121c601480230c72147c449406582a64ea4032445988b2104a437c61d0052008c10183cd0a7217f20b5c02902e205ac357486984fa52a2432c2810259218e94d801e90b31714019828104711df63be8e04908b03944224857a3fe214e159844c909f014c1f6954e85230a44426c0611097010c04248498b820a146a9484587e252a2421c09d0d6920fe3b481c890733d6c80284b3201920d62eb94b890630e3c12e801e8f7b1ef47cc427184e248b210ec289043911f623c847c839b0dfc0e646558b8a08dc3a088010caa5024315910a905f0c4c3a4471380721c4c057482580524f12411c02906c20e549f389b0810b00a4042481589a207a2408c03327c5203e2c9866280cb3184032826281b7036c04148058026006c04240d980ba03623f8cb0105ae27da333c66715f11fbe2848660859300c416443d187a2121a3f0cebd018638a21d1c3c509f630da184c4f3074509c61388e6085570dd415582b6839307241f2417f86124dec0bf47df877a448a3ebc45d06a302741a881f68f970b9c41c42f98bc252e2134cf6f04d20be22d6cb4b16360cc45be452b8b5a47ea1a8c52b0831047608e83510b0913e607b84f88aaf16442ab41238246138a3e0c4ff17f11efe26b81768137026c0fe41cf839e1f9a3ceca3105ae2912191c3231fe61704870421da1f20874872478b8de619fa3c4c85b1896109c6204783aa822f6c20b477ba58e1e14165467f9422189225cc4870ed10d8e1b184b88a7f139429f4497a3da3fe21bec72b026d085e10b867f092d0a263bd828906f91dee87c8ff9050643020eec1dd1c5d1dc616a8af08d9726942a989a881ff03fc50b46ad8446098a21ac6cb0869096637386ac831b09640c6475990ba1d6451445498a92298c532854714c11dae11f80070c42186439385848ea71d4c506854714251d8e4f08205140510be107842e8bcb08042f284868eb3155456a46478ade1f5c32347538aa614ec507472b8e0a1fe2393c2550e091c6e08b81008b1f14e40eb43638b1e0d8a1e7c099079d1b163878ae4837706ec7cd424184821c6a229c81520550db61b684528a9315542a4448f822e1b1204dc09b091d0f4630883d08d4b08cc35243d58052008a1d6c3ad07a91c6ea0887c08d4308cc350470584661c1203ac6a700e914ce58b94ee870b064c299414d8d060e1209ec14d027a00aa33ccbb70e4e10620b1c5af0cf2058a1c2cf4b070a46ba07bc6cb01ed1c2e81f91c31e8e26f48dd4103869e040a384c20f288d1bf651c8a590662290a36dce211c4e12c471644f582b619f427a46d9866a0ccc4e445498abe1522360ce2501863ad233dc1ff0dc21e8a337c5af0cde228a22bc7a308ae18441f2466599c647c437a80ba86b3093c24241a586b2069481485bd204d11fe23f845a8cb7))))) (q (q (q (ReplayFast.packedGroup 6 0x151c0a78b4903a22d4410787d10301074637c8630829f151c34e84651afa1ed4401814f04b107160278624827f19a49db8666821304242868b5082132d5404185fb004614e437989dd041e11c40848b4f0d3a04fa084c9dd08e2083c5aa84090fce1eac2a98587010617ec01185390de607140848a410156223c2198b3508061dfa0e2c69b027f1d5c324869882132774238820f16aa10243f287b30fce154c37485770046020c29c86f315d60e24495810908064d5c2178b490c1a10443c681d10a2a080433982ad166a2c4c003869f05760afc12282430eae1fcc3018d0f0c52170c1d6410993ba11c41078b5508121fa43ea85870046020c29c86f325da2c4424081c50f1a14541008663162604fc27781090ccd07162fd86f30dc221c434c41558bf6163203ac07506c20dfc1ba815513ba290459a855f011a1a7c397882b0a1a2bfc0e285091695055603a820906fe055203ac30d0106143457f86e713ba01d410382bd148101d64ee8a5300ea028c1b28b3527962904291813b28390d96159877680eb1be469782b7009e290414f8625052a069c23b8b3500ea1a9c111430d8412055415ec1430a45082637c808305ae143458081e3057a2b8a0aac6f90a12020c4d1820902aa0af635385d1009e01920aac50d15fe140c33386690af61bbc1c183cf138227b44ea89f70ab2194434f836502aa0c3441086870ee61fcc1db82bd266e268a1e7c2d715c6078c580414f8c9219445a5814f1bad078e1b2869f15fe1bbc10682d703c62b74335833116da1e1ca73872f05c60234517814306fe0c120f1c69f076e28bc2af80ab02f6078c328850915ed0ede70a8509070f1984a5e42198432159c635436d870e1b9c33586c6864f00a44fd42f788320f3c20942c3809e4cba152d0b921aa0a0c7f8429385261bb43778b5085272e243788b5284f33e6c1fa8fa684df0334308845507b20f742eb878a83831e943b74191832241042df9020832317042e39188819b070430887a303f207ac0f9845507b2178c066867b0b660cac0c8840d054a201402180450a1e16bc40a861a83ef220c18741d380860a5404241c18c2211542eb952e8357134442041918bc6175c14a418f8886203a06fc4431bbd03267c380c9031e39041438f988193032476f8f6b031e39049608fb503a63f2c30f81908193063c06f80c9009e0a5a064c0df031e39047c380dd01920ac47d488231f3103267b98f8700523ddc90480c881bf06ac014802319223dac06f8fd70bb2187430b83df07720c2a06fc18f1c8200a42f380df03223f2a0d5c235031f00a4a058fb504de063c7dd826500c62da47c281f70355063e0e08fd71ed617040148c91077609bc7dd806316d207dc76f8043031e3f5413c83f51f96203c0ba816d08961b7c35741f78052008c0fb427996d2018c014802304f23b7c0fbc4291f9618840fb42799ed601040e08fd700c600a40118c91008608ec39e87030be217241f183e502ba074c7e581750896160421c86ae84df3dac7da81c11fae3e1c127c0410b8209fc11d935128c1093604b802300860db41fe86de83ef324421684231faa3f0c22189cf107d06467eb884903223eec0fb89bf25823f0c76f8425196a3f520fbc06f1f6a27f47e184231dbe0a7442b41d383a610a476f41d383ee0f5401482b31ed63e1c0e98e4101ca09f44d98235809e0a720e9c0411f0e07dc0e080431fae09fc3be85c90b96173420d83df1f763dcc7e188570b76025c0e941f787ee0fd472081c11fad070e2a180848383502c7da861f1f9632440278429084e106c76f8fd51f864894290886e8357010c76f40f988a21b7c07c41919ee6064476f819925823ed20c8cf73032206647da83c7196a00447ea8f8701ba1f1c7dd8673084a3f0a0ccc5c107f20f5a0c8c0331f960fec7b982790b9a1df47c3418f884e10847e58fc302c3110c915413f83fe1b8422e413d8fc2471c1f9919e8223187c09f40f781ee157c2a98a4c81ef146c5c5409f87a21da203bc1f323b2115a032c29504465322027c61d0c2e013c05180f7196a00a402a82b50c3e008c455819880ab20c402481c102d5013e09e88790c2e187c30e80290046013c1dc8198809f187430f8029004606642fd86170c3a03dc09e84d310be0c1c01480230c3a187c30b85f70bf603dc09e80650afe134c42f82650386134c65a86170c3e18740148023056215c42b98487031e0644112851503e605840b992c71106013c0808029058217fc1b782350e861c3c03b86870eaa01541de86db1d3e107c74e407780ee1bf404f846f077a06ac41e409f94820b5c51740778b9e02ac2d680770db50196269885f183e027c088941d09ea01943c1409f856e0bdc04f81958cee1ce20b0c1f30f4600a4011806724d219dc0b080190f7606520a0c563265104461dc84a70afe19dc3d38739082627fc2448011004203448fc8111036e165c323409f813e11cc08b824d00c904f609e86170c3a1fd4137413d8c3e18740148023033203dc65a8087000a187c132813d0c7210a46408cbb025a37ca09ec00508fa021c003838d0722099421482db190232ec69a8dfd274a12f468a86bb0d0903de07b80210032004419385f70c2e187c30e802900460f1c242813d028227ec6a380d10f4607dc3c4800483ef210c00f41418052008c30e86170bee) (ReplayFast.packedGroup 6 0x9a6148929b1a92279c0b98805281626c44f08269249a272419986c3094a09cc13b87370f7909a6402826885234a6c6a489e702e62014a0589b10bce01bc14889e1053209a693782690ff50a6603785e713ce0a444f0929b02e6502c4d88503249a118c4e483330cc602c2148c9df13ba142427f89e508c6278c376866907fd09e667d832a84ef05cc01488051a920e9c4f089dd0fbe09ce000860d1ba21b0c3fd85a50a3e13c428e82010c462e5a133c3950371092e6a486608493434404b90cb054a04b47f8418d8bc20632123c50d058908c600085888353004401081a8837700440dd41ff8b820d720fdc379000d07d600083bf0a7217ec379860f0d32129c1ef8251052907b6367840a839f000410986b08377008411841a986b2092209fc37f027d066622184c8831f14343f741178c1a4ea42f6410f84da032207cc3ed2955025e0878e3328163e6c7bd80f91f4a10b421084271da23e7c7d080430566025c0b0844501f6199430f94df1f3a3e9c1f5925d010503e67ae810f1c66502c7cd80f9022e3b44214861f1f41045e000810f1c6600a4a058f9b1ef60a441598f6d1eea099c15782bb0e761d3c8f387610b563e7c7ce922b08a2093207ccfa7021e38cca058f9b1ef6093c7ce80f91da206ec214818f1f4103e60008f7b021e38cca0581171f4e09fc7cd804103323e8413c841b0efa3e7c2e4922b23f203e20ccc0010b26203c5dd844b0d69045e7d384a9098213447d180c90c5616d47c4410f821e0f14125810f25823d74768842b084a3e847cf861f137e3e9c4248f9c821f3dec087827d1eb9043e7cd810f00520acc7ae85c71ef6045c7d083f7083603947cf8869136648ac02992c51f3a020c22782c2822f3d7440687430e1e01bc33a811719ee3e7208bc1611f3e10847d28025061d043e7bd8f9b1eba20343a1870f1da20adc0dd80dd0852213c08b8fa108863e72033c0ab0aaa073c2c5405b8dd64fd40d4882102521dcc44a830a801318340338b96800f0a9c1ab81f3103d001613288510e51000600081fb03da00143df940b000100161e28001800e000402d8d1f04ee0024002803b0002001c02d8d1f04ee179c11f8c9b052a08ec39e8703033205cc633812d1a7250b408783048333016c0028001000e06645f0405b83ea07fc02d80010bce001c11f838d07220a54014807b0559016e02d8001000e09cc2f38005047e0e441c58009052a07fc0df82b701060fac0878b291961016e6848001000e09cc2f3823f05760a540ff8c2b194606fc2cf805b1ae107fe003823f003d0006002838d072200040ff81f518a2108c6f593a5056d07fe0fa81ff000a091c61241ff83fe000414c82a1060d07d605181f4810f01f4040802a80030afc3688001010e07fe0148005000e08fc37081ff003e013c30f81bf00f60b6c22d8416857f1b440008087000a091e214861f1a69000600083031996385c00082fd1aca350c003823f071e0e441c58267052a360c2bc8313150a052453d8a87005206544054001800e00146a18ccb055e1d0c392873b020a099c646837300760dfc1238e17097a0ac468d82bb0002167a123c0071a86332c1338bc9047e0e3c1c5864905fe359414a8d8302160c4c172824705d2286453d8a87057e18bc0d0839928d90dce0fa8c50821f00a400385cd000a16fc1c7838b0bde1a040b9865f010e0dfc05580948013001c2e6800505320a840878087008208ec418873b18ae30a48f3831300110a860fa82a0804b164c268826d031e203c225802502a62eec00f81730d6a1b5c2a68b2b06fe128c182402589a2164c0c784ef101e2eec012844b0daa1b5c595436d89de2fba115c05104550d962778364815f03740574365898215440108cfe86a73a6450e430d821a14aa0cfc19f1e0d0b5e5a58aa905b227b20dcc2d715ce06e434642d785aa2bc456d835315dd0af65798aa505aa27a2079c2d901e509664d98465154d092e2678fa4848b16bc70a826080131d24004824a848700f433694230d8a1d0a10cd4230012211a108c43109e908262d78460829f16dc0a742078726020a0f1c3bb08f9074610880290e1106ae11783a4832b0cd435c41798ad6124a0a7c5af0329019e2eb80668213064c35394d6810700a40a7810901061434a5940838106053c2fd80230a721bcc08482110b1a1fc41b982950f1a192422f871d02f2088a0a7c1090106008c027814f03a20b5c0d58a2e83a3053c041804f0046268c0d5c37f297a139c27a81ab2991053e08487f10106013c03a94b315fe1bbc0e88369053a01bc0ee814e83a3020c01184f4829f1a1c99f413fa97a1344273407582122bfc377808314a60e0c37c81c508be11dc0a789c113d615f430489f700ea27c46be869d0a8e1ee4a19836d0d8e275409f89ca829f053c08482d7145e2c040f1837f15c6061c17a8219070d053e0418a530df2071423b845f0212053c0e882d7160107460418a530df2071422f847713ee053e0848075029e27044f5839b13e1053e2af836905ae2bd497f8afa8213020c4ee8aeb021202fc5298aff009e2d540a78a41040e1be403a81d10c4a2d3c5a4845f0735081e3738b5129aa02a20a7cb5513ba053c5a7807516a2083c23885530fa22264325869f06c22cd43bb814304260acc9d7414f96aa020c027810915fe294c57589dd0d3a)) (q (ReplayFast.packedGroup 6 0x187c1bf802906ba0ac434d9209068a0c8404a8141015605a20b5c6951a92060c26286bf09fe33ec1108029100a1364268830505f64f846a4861f044200a4402830505f6175c0b582a7045905ae1108029100a0c1417d817500f6008c0b580430a4a0b1406c82f7001105ae014829106aa0d720a0c65f02820cbc19a89d082d32c7c037816902d60b4c16c8335138d05ae03781b9028105a6299882d0cbe099c2ae41638d1a0b643b8413b872652fa095c15102563eda081c02900461102062c2b9073a11aa04bc097100e3fca04bc041007a3df200cc6190c1a105c00c8cbf0022185c30783c7012e033463180c51802020a04bc60d082e00441e380190c2e025c06680c58c2e18343268cbf0c16183c01480a3053a097c394825881473fe487c90e5109239d204bc60d003232fc307802914a601ec631837b0105024e307816329f2007a047c3c7003d012602481b70052008c34a819a80934b04014808f009221ec00f813b02d5023e0db808f0c3e186415780290046024c0218f85012e0c7c1ef4097811e2132049d3f7036e0acc047861f0c321a040148023003e218431e82a50a16143419486630f86117415a82cf244a27fc0818109062d023e30f81b7055e117c32486810052008c051826525820f7c2e482b3056a1bdc0fa829d0a0a142c28694d900fa05a40ba816d00de024c0488663018a02ec2a0830503fa072c0158437032e076c25180bd0a6e091c083851103e2020c04781d5012e000c342872120264064a269014811f0ef49ec87ad0f3e1f3c20084bf0f1e404c80f8feb107218040478395075e070419c41f180520c8c12481d518f617bc3ff8745046e10fa0eac8b312921d8c4eb41b78de600a401182b50a721a6417683068367175c0ccc04f0d7d061e262836c81f7017c05d4093812203ec011804307fa537c02f83910cc50246048809305890616132884d0e51060e30e86170d2a0d62057c02f015d05e626882a50cc1056614a81be82af013c1ae40f58b8a09ec6c740ad8cc607a204ec0ad15420b5457740998ce6110c04c809d070e198a06dc27d0471033604c83708183014c422407187ca114413b405f80be01c430785090b3214341ac94bc80eb09a418540718286017c2c98b410a120f2c0388185030600a401180b9005601d403080f50a120f2c038818300be06cc0c381430b3218641c440758a120f2c038805f0366164c0a1928280e301d402f859300e2050c1098599058a18cc0fe801f02b20ddc14c40758286017c2c9837f0de901c60a181d480d700a401182ce80bf017c038829d005214242818ce900e21f4c37c86250286182c035805f078a318c03a937d0a6e1d7417a874b1c86030203ac02307bd01c602f93f719d24df403581430a06143428482130052179c65a804f0496352424f80cd00ea01c405a80db0fc605e203acd4919d201d4038c07125360acc11640cd9ce23e045548b7d13da2ddc5a58669041a0e8202fc1430a1a084c014805f009e33a49be81b51a9201c61ae93af0d51017e28483a702da4fdc9be85370df233a4035850300521f4c1da86252a6201c419f807b04ba036439485d3036e0304874912b07020e5402f40718df233a4a9884130c4a1f4c28483a702da4df4286802904a601f4038810080ef1a0ca288d5c80d7140c03b859300d607e40a1837324e901ae1098503019a01dc2ca856300d60c0c0a1853b0ba503360a181f1042601dc2ca85030ac6061c06640778a06084c03b815703e6112c1c741578a0601dc0cc859902861424109830903fa0b94035815708920bf4297837706050c260a181f1042601dc2cc8503030e0624066c30300c605da03bc5030a1a084c184816d00c650e45fc807703fa114406643098426167436481430a0614240bb863d250e05648fc849b198a16bc22b830915bd0d1e1a381e885330a6492186ac836b010c0da8290872700a4011808100fa073a1c8c0290046112c03181ce871f01ac1f0438d8c760f7a1c5ca5303890e261508304870f166c1724383a08a06847b2434982f60d22137c26f28722e5a1b9cbf9287209bc60f84510589000600085b0813f000404f424d800209320b5c00102d50dc6000884286bb000443741c98002072208ec00102390c26000830886b3000442f409b8002026a1abc0010bc90d1e00086788683000435740c580020312199c00106e101c600080708607000425742fd80021e820dbc001036d0bb6000847a85cb000427b42db80021c5a162c0010d690b0e000879880d7000403542bf80021512157c00106810a960008346854300042c242998002103a148c001081909e60008c1684ef00043e4427380020f32134c0010771080e00082028403000410041fd800207f2105c0010ee907561bf85228283502c402817302821a4434a85050a1614344f081d5094215a425541d5804600042fa8487040505060b689b10bce008c4f38d490282192413c89c906661a2440c87ed031e27944ee846d288627a20a0c5e713624a6c134817328160754271814109fe2ef4148807b0832187c5cb414193ce13fc4f186690a1227944ee814113d226840e8820b08da1f948d387730666272494b82e305da355c4e941d584d213fc4f1850913ca4a6c4f389b10bce277424081d5066608844e441d58cd21bb434588190fb213ac0ea846d234d) (q (ReplayFast.packedGroup 6 0x43e486090db1ff2171c3418875097a087487a943b0c0906ee87c90c11ff2436c2e3803f0b9206ec03b90fa83773fe486d81bb00c6178c14a8085002604b40c390f4837716bc87c8ff921b620343a18793043a43943408bb909bd02b618990db101a1cec8f3810511f21a5c87285a521e901160dd93950c1e070c2a182cb008e011402182b10392142c2869541064a02b20e4c2cb056206ec9ca9541103a198c0f486bd06490706092830a834f17640cc41a183823aea0cdc29f034d060e118827301f105f602186a082cb02941e24161969211944ee414f829e27ac4f889f7134610141b48bdc829f11945258b7102fa2dd2087c9f513ee27cc4ee85b91345036e5cb860d08b100f678d8f191e3e00f477140a5814a135c2678164814b133c00580a5281600a40278509064e056408b826b01ee11bc0c140a5899e130c00580a5015f0ed4296853103e648d438340a58016142419383c7110a2e5a044d0f521f63fe401e8f7e80cf123c0fa8ad0809b3f1c89d91bb1d6e47043db91c2802b2e0c56a85591585002e9608cb5021e47ac136940b0396086400582b1002a113403386210df20134100406784ca47fc847404d80520a740ac401584da47ac1e2940b078e003c10c800b0f221f841b0810f00520054a98860d0c4a117c27f81530392423c14b869b014a26ec3ed89b6802b043c0e78cbf0c49002e1e3800f0432502c08787910776002c014801502a60f8433f8729052e54c422f89bf009a4f8413a84db10ba28a456a877900cd013618183790a9100561e3800f001600541e2810f23d609b427d80890b5e0f640e7804c81130f8c1ef860d04d2053c5a0854880170864158844d0016502c3c886c90052188437c86fb0336125c044842b1dc102262378082801709b48f5800b019208640e583c72816474408780db05620d6c08683b102c2030c0d081ff04761cec3a184250e2a022484d822b20c50226057842b011242b44df90a883ff424c88390b100a214f20b0c35b1c5a3d5c7868efd1df6014415d81fe81b70a7406d400b8432072c1e284a9021e002c01e82650e52036e15885748017072c8f58207021e502c10c81611daa144c70d85c523a20f142548ecd01b6107439d8ed70f2e1f140e785a1086e002c1d7860105623b2a0b0cedd1c360f1c0088403137e105c227816107f60ac476692c5265e020a103c1cb078a12a48f582490c56081a124c10f23d609242128fc0849326fc2158fc8843322041e242078b6a00ea0e5c791040e47ac7e6826d239241141e284a928160f1c3f0810f238e0a142de81cb0431081e103879104da3d44776940b1c4e043c7a791eb1db22c3c3a088010e861c941e284a90006157c2d186831e31081e8f5940b078a12a4087879108561094124824d137e3efc0d08206849b40f475a8fc50b820a140d08b0f17ae1d0c0058715015e43d2103c3c50952502c8f58791137e3ac481a8fbf21da081c2e080dd17ae002c3894249a37a26fc8d94207850a0a34806410f821e0f12100d03f2386205c7e341cf8746198a0b0ced7137e3b520acc72d0bbd043e2eb83c701f2003c27e94188133197c36c809881f3013c2fe40e584fe037e2e0886a8183142c282926e813326e44f3832f13a100ee072803b196a3e2a01dcf791eb6171c0878ecf01be38c40608f9101ba00ec21180f91f1e02647c6410f81be0eec7ad81591f2e007c7bc829d049e0acc2ba8f8c81cb03947678f95021e3d6c0728ecf1ef205647cb8e010e761c047ca83c7002210940b08f8e82b303040ac416181be38c40608f91137e105c4bb8f8c821f10b47c540e5a5823e2c7ca80c11f2210847c7816124563e3421b80e50c3e3e5a072c0df1c623de42ea85bf10121e6c3a280db1eb503060608ecf01ca4b047c540c18182037c71840c19eb603947c580c10b8a043a060cf7904fa073c7cb8029004603947c580c1083e3e3415f8f8e839f03947c5845f0bce09247bc40e59eb601042e38f7901be38c41fb80e50076036c39f875f05be0b8415c820681bf037ca0582011f16099430b861f27ee3de40e78f91010610a40e180431d9d080602780290c3e3e44a05824d0bbe080412c41cf809e073a126cf8b00520fa420d842708523e347c78f951d9e175c6e0824c839f3de4a058f8b037e3e341f481598c3e3e4206fd40b1f16037c7c68f971ef2093c7ad40df82b200a47bc802300c6377ca1c81bf02ba020406f8b6927ee020c22680d726020ac40e781151f11037e0148f79037e502c7c5808102b250e4281815d1bbe3e5c1fa8f9101be0e440ba84ff068215cc1a641599ef209540ac8f8c84ab3e5c7bc8f5b2816093c7c541598bc60562129c02900460952124cf971f220fec072828b00de0bac14e89b2807709f41438f5a806b00ec01a80411c3907060e083f70f99090e2ec8704846f027433889b6845b16f414282428403140c10f9335005201ec13789ff06b907f68608e751efe436c43290f483eb154c567405d80ba11720f8c201090e10620ead1bb025a3f1a0e0d18b22f20fc4753403d807a19b43a187250e761f1435585a70a964802052c0a50ab6070440b81cba1fa03747a641c19dde03747fe419b8ea633640c1c6cb0aaa157c509416b888e03620b4c1250c350506027816b00520dfc03f869502d650543248cfb03061344110850927ee) (ReplayFast.packedGroup 6 0x116a046c37f087901ce0038ad3044a001c569807300be289a039c02913722b5c039860f017e001c5698509011902fe98091f103362a4a039cad70052065c2b68aa306d21bac4dc8a751b2211bc5584007800e289c0398a9302f62b5c1b386e9005238bc4dc407380e629d456b8007144e00a44dc80bf27464fdc0b1407395ae1ba40038a2711864ce41538aa306d200a44dc92c703d607e406980cf011a04e40bb806f03b9001e0628ad700524ddc4dc8aa3041e10243f287eb0ee61c6403981630c1e001c10988c306fe050c167806f0a8605b406b8a930d3e29a499288550e3d035e0fd817d275d001e46183611686001c6b982f301a614d40a54073805226e410780c515ae10243f5871926ee2a8c46180731686084c167814300de03ac9d740c5805211c44dc408d818a289c55880291372035c55d846903e62b141a78ad70ada4b849fb87b10f5e2a8c39888290dd60da404686b315261a6ca7b40c5956200a44dc80d7157611a4562937715462b5c1e2855900be2b4c331820517262a4c6778568814b18b4409866281471264162408b818a3b02044c3f3185d01fe1da932f26ee294c9e086f70092079c00c829d113a502c0f4406da0f623e48b84063864e00c2020c7a9175500e615380828013187c3488029009e141403d940b0bea1bcc01180090d2217d41018487082a091c0f440098c1a07c40044035806a010401c8f2a806b051c810402f80da00d4017802d23d100d6036802f09ae018a017c03506de39240178ee480db05cc031c1e3006e474428583a6806f11e477280371ebd017622f8b9713f50166022808280ab117c052403f80c60172018c0310026015401f829706be01b2018c04f002701543c880130a0a016486d80550952014401890fb096e43dc25e8f7f1a924a0428f835c80631a54125401380aa016425484a300fe004c08380210036047c08d80310a1e017c01486f917a60f1405d8cff020100c601f8e751efe00c485b80510d2a022c87d90c12a763fe410b882f20b901fe02c84a900aa128c028803f24de19046a482310f22024a028c05900a23dfc036807f21f612f400590da80ff00fc73a90f91ff23dfc02a8b0f0e86061c00983c702bd014602891eb21b501c63418cf280db00fc051405980b23dfc8f58055007e01b40b48e7080db436c01f80891ff1016601f8e750062015403687231ff2016487d812f021642dc03f90f90c0a01c4261850121c901fe02a803f1cea00c40368723025204bc08590b70c8a08cc03f812d094613cc10b85051afe140c114929b249a015a096cff900aa00fc26190db1ce2022610b8a2a80ff175c1ef407187e608b202ccff900da1c8c01f8e75006204bc001810b216e085c02c82ff21b6433c960819e80db1d0402a803f1cea3fe403690fb098a18e45878d8521f101b67fc8741007e085c3364055807e01b402a90fb09aa12a4302806d00aa43ec26c84d51efe06cc0964055807e39d402a80891ff101563a088010e861e4c324806d21ea3fe402a807100fe3dfc26990f7068a132c15a90ce80e3171401f8e7500661d0440087430e4a1cec3e290f50c5601b425484d7099e3dfc38690f680ab01b4254803f1cea43e419d83ab21b6135c267805480db43d401f8e7500da43ec3158ff9006617140388f7f021a12d40b8873b0e861d043e287251002123409886570a22065c2a5857121ed05c67fc806d21f600fc73a808990b24302038c03f1cea3fe403890f9161e01c487c806d21f643d401f8e750e861e4c8f58dbd21b501c601f8e751ff200cc03690fb21ea01c485b811301124174138874906264302044c03f21ea01b487d91eb00e242dc86d84b11ff239d4860821714562164738873b0a7e054a038c0710bb208cc1ef863f0c86080a038d1eb007e007a036d0c121ea00fc7fc821700da3dfc03891eb21b60c0485b880d0e76041434b8313034e4172038c05109c2436a036c03f1ff204a41e281fc80b30eec01f8a2b0c0a06cc738403fa81600fa02ac08921ed00fe0b98f7f21b600fc028c3bb00b205cc1dd82891ff2171c73a94c7102239d4028805320ba439414e91dd23fe178c03683bb00b206d40b8815b00aa04042f58c1f00e2105a0dac345051e4e849154059851201647bf41699ff2436c0b48a2b06be06d4a63805902e63dfa0dac5a5003d05a614485a5042d04b601f8e7100fe1a5486d812d21e901fe01f8e7521ea43ec86d85c300fe05a40568e7082d343ec87a803f1cea436c2e1807f025b3fe42598a2b04ca4a6c13840ad8bae03e203fc681063100fe05690f5028243ec86d84b3005200fc096807b02ea0c342888419051e04040da807e825b436c87a8265025a3fe2056c14121b643ec25e85c3218200a401f80ad04ca50c43038805216e17640dd40ad9ff2436c86085a521ca04a440681c90e7616bc2ec91e720ba02b447c90b7062205a20e4cff921b620343a18725033243ec25e812d21ea50dc083810b216e06ee32280c101f101667fc90db101a1d0c0af81bb00b1057e87c90c10e1e3fe40948e75053a07f4a6386050bba0f04a8e90e520ba13bc1b2815e80b33fe486d880d0e8220040e490fb00b21a040e584a90966511487a41cba1b628ac874943b025a43d202ccff921b6203487c873d0e061cec3e285c7043a50eca1c90f509ca01642d485ee8393)))) (q (q (ReplayFast.packedGroup 6 0xd3c510855f158d01a62848758807f0214a5e805f007e2a8403580290046023c021807d0a8202640a180b30a6a0ff40348660810b52f402f803f154213441bf84e6807f00a402f89e5007e11bc5a8403f84ca00a402f803f006208dc3078023011e02cc05c83fd0286084c0e18176807f023c05c826500be00a410988250cc601ac148808523b200fa04cc049011f0dfc0a181bd038e04ec00192748117014c164407b88be059202cc04f022d00de0f180368097012c09e405783564992023c0470fc1009630f92568027008c44140058c1e1dea001d3f70052008c01280950006001422f8029100a008c0b9802500260c3c18594bd06c20ac415a837500ae14dc4078593258a209411b86211d360a8415e85150d361f6a02bc005281600a403d8173004a1ccc1a68417258a111c05a81230589004e0b9940b00522014012803b061e0c2c15a8eff21923fbc85d8817085a430c85f90c5098219144194003800a502c014807b004605b40b98025061e0c2ca5e82b1056a0dd402b80131c2a1334047887d00b2020c310861f07be022c0d2832b0b920634196817f005a09ec11e80770e860324a4f8725069e000c05a855f0aaa142456a408f80460b2c12b83de811700a4011816b082e19f43eb82c480b30014a05802900f6008c310867d033a05ac1a882c480af05cc012830b05c60c3c1ba82b505620d84a5e816d000a502c22f802900f62014011817500de14dc407859328524b1441284ff0c42187c13482a103be0ccc1ef832b0a2a11742e4818d0d3602f40168057034a1374785839f050601da02bc23703a2162c97987e5057a1dcc1cc805701e626a202bc0a90692276a009cb3709c612ac02b4005a816022c014802302da05cc0128059011e0254002830b0026056428485030df2128c7c0805715520cfc195824321d100160128029004602540478059011620140b9830f061652f41ba8013000a185c94d861d04420a82002c00521d2189437c810f08e2076204ac1b70012163a047c08f16d200a4402816d02e60094187830b06ea0ac4226857510fa1ca430e82a0811f2da4012817300b200a4402816d061e0c2c1ba82b1002611340ac887d0df20a8202cc1bf011600a403d880502ea05cc0128059012a0ac415a808f04f617fc20b92c5000e020c1208150811f00a40ac850d011e4a6c6a482210c35023e37c92bf2a62020c20b809880b306fc045802900f62014011817502e6009404a82b5013a016409b86070c360c2c3218157011e026204ec2b5056206fc014807b00460184428809d013e4ea424885ff04f602942c78363029a01ca052c0092535026601480230b1e026204fc85106c200a403780d9048254c4a5e83750512189411b84db0dca077407f409d8052008c32c91f108b60a242c78083082e02660398c9d0d060d8a04ac173004a0c3a045c173004a303ca058173007600a403d802506420b0421d81a319fe205c89c912108523c62012c02501360504a0a808b005205b4284850d0a06017c0c7884128720bc4112807b0df24afc394953129be1e54874912b016a026405280948137050401281af02de00a40118141004a022c04d8729019e056404f84d109fe0824296826f0da61f0408c40258116009404e86190cc6001c01f409d855e063a012c621247e00940458141109600a4011880502e65054157818f0cc204dc04d80cf09a213fc1c28a07019614cc1a640258052022c0a0884b00465054347850d0136209404e8357004a06fc0ce408b80c203ac045817502e600a467d884d100a035c28586930d1e0ca428680c1021615cc06980af00c203ac04580d70d1e0a942868693005201ec426811b0cc5042e1bf84ba81d708bc2d780eb04c1035e03080d709fe054c0b7810b109a05b40ba8cfb282a047408fc0af068d047603080d70a1200a403d884d045e20943108663055e082c16e811b82360ac417f92c5260e096a08dc17502e60adc1668305058e0c5408e82c48217134406b40eb8c761fe2069c14101a608fc4288061109a0b7406b86f3018a0d0c35488670eca500206bc2450cc1034e0a080cf8e520274039809b005205640ba8173281601bc01193f700ce05bc09b809f09fe134432e8441019e198c2ab803f03a607341a6819d012a2c7c04c8195015606e2067d18703aa40fa04fc16f005205b4011850f0cc213e415781bf00610276014816d02ea05cc03d940b0a0a0124123809d068e209433182af018a155c31a82cc813b00a4011858e813700a403d808f882e001e0478419000e007c1e284c3099e47ac005809b250e488c1d985308137183430f863d08b5001e04784190052008ca05800702ae18740a0861f02e61b4c35189ff0a4e121c0f2851717a620d2003d40b011e10643068029004604dc9fb817302ea05b414a80070886111c310847706660d5c162809f23ea1ca429c8189032614a428784e30c92120c06582370a664882003c08f083200a4011813702ea05b414a860d000e0ac42c1849d0c4a11cc0c9809b08a210d43a840078c1a04cc168860d011e106401482952a12010c9fb9531076a0adc003819329ad001e1bf872909b6001c0ac809d0061023e00880cd011d032e01493f7052a001a062c02900460a942c7400780de161c01181370e52001c26d80cb0dda07740ac809506a502fe2f182230c42) (ReplayFast.packedGroup 6 0x2400f400d8c1a16449ca83d923ba003431081b0801f0a5415885ba800b00a49fb8083007a00140018406800b020c307803d0046001437c805f0a1a142416b8337001e00342c98003008a2c7c4398794801f143494d4005807a00e4002809100062182002c039007a001428582d70de6020c3078023297a003c1e98e150a2e1b8a007c6f32566142c282860f24fa09843c2800f003621848f482fd0462007424382db01c500e601c803d000a142c16b8505010626cc54b8aaf155608342a780470c961924a5e8a1f0a32193c55680f11515011e17381db0a0d00e601e8ab316aa0b644fb4005807a012c27f82d702ba00140238003297d0016041803d00720dd49db844d000a062c17c4047807a011c54b807315662abc0d68a8a809700f4041802300962c7c12b8e1507bd011e08782d9008e2d42025c03d0006143c041860f007a008c0a482cf0c7a1e049639301021e0a7c1f382d9008f290459a864f16a9011612b872a807b4fdc041860f009e008c022803d0fa501169fb8083008a183c02783750109011602293f70106013c307802303520dfc14e829500c2004c12881f7071a0c12022c04f27ee020c9968115008a4afcaa486e500a60a7402a806f01ee023c025804680ab013c19392c505620a74159940b01f9014e02793f701064afc3729549265a183c13281a9053a0a54a05806f00c2004c07b808f008e012c1e4913b0a9a02c2025c68703ba031a023ca41146e268c198808c808b013c9fb80830c1e008c01ec1a9053a0a54030803580260944019c62107be0abc03a401184361c9c195400984da0042000c035000211341548591007a00240d984ef230a011424e83db062240848c58031000200f40df8e9f006609f42e282390e760414023804b102e3eb2025c1450d49011e8c5862b2212044c1744045800200d4a9e8008807b013c004403580020024018804f037e47fc00f400980120034000829518c2059c0a94009a23e462400080310572113442982b11e56453c073902080030004004803500ae000c00f4035801a00060048031009e0004041822500fd00269d482b922e2408400480352312212474f911f007a05cc7d6403da3120a8c39d874f007900d60278034807b0acc91590a30ec245ea01ac009006a21340224035a04200248b88e9f10924624024886280133cac81082b90062447c13d8009006a01cc01e802b0bce02448c580f50b8a1cec10a91e7072a0e5c8cd809300d900f601a90210062447c13d8f2b005200f40318e9e807b000c01ad0210062447c13d803522e2013c8c4819100560fbc11d40098062408401a911f04f61a0401e8f2b22e2002474f805301ba02448c585c5108d00f68b89189005633ca016d04f20520fac8184025819a105a008ccb50022502c960807b004a187c1e283c70986011c016806701863afc72882831d0d00b630f809a804b0044a0592c1078a0f1c26186c080230f140168025281647ac00592c10952130c26783c7002200f4807831d013500f68e88055007a4134025904e80ab3da47b3804b851a026a01ec03d1dda411c8168383051a0fcc045403d8f6e0c3482585110a26106481c402d804a47ac96083c50f2232d41e3861f09520154008802d208640f47758f63207e109418690330a221062012d40b004a00f41e2861f00aa085a01ec31d004b0f14a058025002a0a74012804f002900962678055007a00948e6861f238500962e284cf00aa12a401e91eb009647047e980252845012e2678055022100f6019940b23d6002c96085e7050a170404e8791078a12a42678089078e012c038862b007a2164a068c76807b00ec01e80a725e9027614285e72816026e14e8014811345248d28089019101c6025809b00763ee41f980708137089c336809b0e75012e025914100e2467a04dc3b1021a1edc37f8053225d019e033865281331a1c05580e9148102460cc85d90121024e2ec80f881230504136801e811f293c1498b8903ba27d2046ca41149a11c4969406381ba26ca028c11502c204240a7404d88be0036001800d23d60f14430805509aa005465a84c3009900369fb808d0c4a1be400f800d0052008c04783df0bc600ac167806301060144430815880c7178c37c93a904ae018c1938b1f227a3a1414580ee811f4fdc04686250df2007c0068029011e00ac70a91dc811f008c4308159059e385458f80ee811b007c0818e150679003651f802900461434006813303ae18ec136809b01250216153933d258a198c31240638df2018a034ca07056a2c32021c043012203ea01fc2ef024d00ae87480018052008c631912b0002010c048818510f602ec090819706fe0e041ca8069005600fc083846d032204aa034c06918c50006631800100d30184013c2950005000663181730002318c0d780030562294c205830f0d7a05bc0f480af08b100060148c630046000c00086cd02aa0e2a000cc6300060a5415b837f02e601a40008263275255048f881e903e60ed43e9889c800344ac0a8827b00d216bc0148023056e00342e4837502a212b439d87c5006e44ac631816d02ea021464e81a50616186c03b81250002041c1b180270e8e1a1428885a11f9d02161da816f02f2047a034cc630422000a033c0ed05060a04715401580d2019c02f801480cf0214034808d00cd021602f806980d2)) (q (ReplayFast.packedGroup 5 0xc1328087001e1a040248095026a1c742a6802f0b920cb406f817e8023532427682ef007e143c26283a8801f0004306800b001a1174068802900460354441863d0006021c04081f903e62ccc00384770c420044309826327e217840078661038252e2007c0070c420004306800b001a1174014802301aa0344441863d0006184c59981f303d607e400882c30d36098c2e4808704ca002491480bd08ee187c254813f29be0b341ba9243092a14dc2a681a5001e00ec23a831a801f06941ba83610052003c34380150036005c01684750191006e27484751f82108c7d940178052515434184dd13ce269c50a89d9072e016a00ac1a5006e0052007c1a5006e01bc0078949018e00563ad8475019201dc76e400f834a0264055800f10360e7c03b8f0a801f03843ce836110da21dc05b8a32801b003411a8001000e0034223861f0052008c00740138646196c2f887fd0ffe1e4c3a283c304763fca007d4d900fa028a006c0030002001c223861f001600240068861002a003c60f82db00d6002c003861f001a00240008861002a003c00f844708ee183401480230ade148405f8032801b000400384770c3e1834014800d018a1b8c34d864910c226cc5598aaf041e154c0c0400d8002001c00284770c3e00349fb8b1f03c221843e5400d800e001430f800b1cd6431c85e88491fdd001e000800b172e003402c8006801b003400580090055003e2f9947907f21cd2006c005006100060068001000a00c4002800b0c3e08d44308015101e3ff473b91031092439a000c009001a08d400580010c3e198c35b801703de164c00a85f328f20fe442491748003007c11a800b0052008c000845318c6085c1de86170c3a02440c185d9012600540d084670d020bb4088836b0ca900360068663281600a4007880f004a010c0ce400f801a186430f940b0052008c007801302e6203c01b8025065a05fc07285c90065004e00686630052010a007c00d0cc600a4021800d0c3e000c14a80610c42186401480230036003c1ba82ab002600cc1668222801f006c340861f052a018433186210c3200a4011801d00421dac00782630b5e1424330876c803b006c30f829500c2198c31086190052008c20b801301b20ab401985af04461aa4040821f010e028413c401b8c3e0a5403086190052008c0d48034801f094c1be400da816002c01880050056013c001400b801a4aec005801f1c72009a006c60d001a000c00d804f003a04cc0a985e3005205cc01183df02ce003c0f6401d801a006c30685e3005205cc011803280370034001804f0529003611a800d015a0bb402091dd0035003600691ff0037) (q (ReplayFast.packedGroup 3 0x116c06881f903e6001c9d4802900ba002401580050046536423f80bb046a05cc1a28005012e099401480230a9a158400885c900250056000800f064e183422f8133147e002c014805d08b607cc003814300d2159403c400f801e089400580090002117c01580292a62005402f800508be1c6c0284015aa620894002800100520acc02f8050801f000422f87d30df200a400683b5001e017c10f806529b2056c1a0400f801a1be4000845f038a002c004802b000a003c00c8100801f432c2148f00801b013400040078002117c00580da8003000400380090c1a002c006845d03d6035406884770c3e00a401188830c7a) (ReplayFast.packedGroup 1 0x48001009e185c30e80910306000c369801f10c6015c2ec82ed05360d2c9634001802a000400783270c1a117c00681330016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34146 : (runProg 6 (evenMask 217) (s34146,get4 s34146 0) p34146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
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
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h38 h76 h82 h86 h88 h90 h92 h100 h102 h108 h118 h120
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u120 (R u118 (R u86 Z2783 86) 118) 120)
  have u114 := (R u120 (R u118 (R u86 Z2792 86) 118) 120)
  have u126 := (R u120 (R u118 (R u86 Z2794 86) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3803,(R (R Z7214 u82 82) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z4887,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1844 u44 44),Z6008,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2719 49),Z6658,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u76 Z181 76),Z4146,Z7359,(R u76 Z181 76)⟩,⟨Z984,Z5240,Z984,Z984⟩,⟨Z2083,Z6142,Z2083,Z2083⟩,⟨Z3071,(R Z6820 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R Z403 u88 88),Z4448,(R Z7556 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1324 90),(R (R Z5472 u100 100) u126 126),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2274 108),Z6282,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3318,(R Z6948 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),Z4678,Z7745,(R u15 Z634 15)⟩,⟨Z1553,(R Z5775 u100 100),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6479 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3614,(R Z7089 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R Z7250 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z792 79),Z5066,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1929 38),Z6040,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u120 (R u118 Z2899 118) 120),Z6721,(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩⟩,⟨⟨Z244,Z4194,(R Z7430 u92 92),Z244⟩,⟨Z1037,Z5264,Z1037,Z1037⟩,⟨Z2131,(R Z6184 u82 82),Z2131,Z2131⟩,⟨(R u63 Z3140 63),Z6842,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4498,(R Z7646 u92 92),(R u65 Z449 65)⟩,⟨Z1366,Z5626,Z1366,Z1366⟩,⟨Z2329,(R (R Z6356 u88 88) u92 92),Z2329,Z2329⟩,⟨Z3413,Z6982,Z3413,Z3413⟩⟩,⟨⟨Z689,Z4757,Z7784,Z689⟩,⟨Z1631,Z5843,Z1631,Z1631⟩,⟨(R u49 Z2510 49),Z6538,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3656,Z7121,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3980,(R Z7275 u82 82),(R u1 Z45 1)⟩,⟨Z922,(R Z5138 u100 100),Z922,Z922⟩,⟨Z2002,Z6074,Z2002,Z2002⟩,⟨(R u113 Z2955 113),Z6747,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4240,(R (R Z7505 u88 88) u92 92),(R u15 Z309 15)⟩,⟨Z1141,Z5293,Z1141,Z1141⟩,⟨(R u108 Z2163 108),(R Z6211 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3241 63),Z6873,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4540,(R Z7674 u92 92),(R u76 Z496 76)⟩,⟨Z1455,Z5693,Z1455,Z1455⟩,⟨(R u38 Z2353 38),(R Z6388 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3493,Z7013,Z3493,Z3493⟩⟩,⟨⟨Z715,(R Z4803 u100 100),Z7827,Z715⟩,⟨(R u38 Z1730 38),(R Z5907 u92 92),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2545 49),Z6567,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3691,Z7149,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4028,(R Z7317 u88 88),(R u65 Z117 65)⟩,⟨Z967,Z5183,Z967,Z967⟩,⟨(R u38 Z2031 38),Z6106,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z3012 u114 114) u126 126),Z6772,(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩⟩,⟨⟨Z367,Z4344,(R Z7528 u88 88),Z367⟩,⟨(R (R Z1208 u22 22) u56 56),Z5443,(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2182,Z6250,Z2182,Z2182⟩,⟨(R u127 Z3261 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4588 u100 100) u126 126),Z7708,(R u79 Z551 79)⟩,⟨Z1500,Z5736,Z1500,Z1500⟩,⟨Z2375,Z6434,Z2375,Z2375⟩,⟨Z3553,(R Z7045 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z735 15),Z4852,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1813 u100 100),(R Z5974 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2635 113),Z6602,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3739,(R Z7181 u82 82),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3847,(R (R Z7230 u82 82) u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z4892,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1879 38),Z6018,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2826 63),Z6670,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4160,Z7379,(R u1 Z200 1)⟩,⟨Z988,Z5247,Z988,Z988⟩,⟨Z2105,Z6155,Z2105,Z2105⟩,⟨(R Z3095 u44 44),(R Z6825 u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),Z4456,Z7590,(R u1 Z408 1)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5501,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6302 u92 92),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3326,(R Z6955 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z648 79),Z4694,Z7751,(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5784 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2475 u44 44),Z6495,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3619,(R Z7107 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R Z7256 u82 82),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5072 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1937 38),Z6050,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2914 49),Z6727,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u38 Z260 38),Z4206,Z7467,(R u38 Z260 38)⟩,⟨(R u86 Z1052 86),(R Z5270 u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2136,(R Z6192 u82 82),Z2136,Z2136⟩,⟨(R (R Z3175 u117 117) u126 126),Z6849,(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨Z459,(R Z4512 u126 126),(R Z7652 u92 92),Z459⟩,⟨(R Z1390 u92 92),Z5636,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2339,(R Z6363 u88 88),Z2339,Z2339⟩,⟨Z3451,Z6993,Z3451,Z3451⟩⟩,⟨⟨Z694,(R Z4767 u126 126),Z7797,Z694⟩,⟨Z1659,Z5855,Z1659,Z1659⟩,⟨(R u49 Z2515 49),Z6544,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3671,Z7127,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,(R Z7282 u82 82),(R u65 Z66 65)⟩,⟨Z940,(R Z5147 u126 126),Z940,Z940⟩,⟨Z2009,Z6080,Z2009,Z2009⟩,⟨Z2965,(R Z6754 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),(R Z4252 u126 126),(R (R Z7511 u88 88) u92 92),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),Z5299,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2168,(R Z6220 u82 82),Z2168,Z2168⟩,⟨(R u127 Z3248 127),(R Z6884 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R Z4552 u126 126),(R Z7684 u92 92),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1470,(R Z5709 u100 100),Z1470,Z1470⟩,⟨(R u38 Z2357 38),(R Z6402 u92 92),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3500,Z7019,Z3500,Z3500⟩⟩,⟨⟨Z719,Z4827,Z7839,Z719⟩,⟨(R (R Z1762 u100 100) u114 114),Z5943,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2594,Z6574,Z2594,Z2594⟩,⟨Z3703,Z7155,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R Z7334 u92 92),(R u65 Z128 65)⟩,⟨Z972,Z5210,Z972,Z972⟩,⟨Z2037,(R Z6116 u88 88),Z2037,Z2037⟩,⟨(R u63 Z3024 63),Z6792,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z375,Z4352,(R Z7536 u88 88),Z375⟩,⟨(R Z1259 u26 26),(R Z5453 u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2210 u44 44),Z6256,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3267 63),(R Z6909 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4634,Z7727,(R u76 Z593 76)⟩,⟨Z1516,Z5743,Z1516,Z1516⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z6450 u92 92),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3572,(R Z7050 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z743 79),(R Z4858 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1819,Z5990,Z1819,Z1819⟩,⟨Z2657,Z6616,Z2657,Z2657⟩,⟨Z3760,(R Z7191 u82 82),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R (R Z7235 u82 82) u92 92),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),Z4899,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1912,Z6027,Z1912,Z1912⟩,⟨(R u127 Z2849 127),Z6692,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4168,Z7394,(R u65 Z221 65)⟩,⟨Z1006,Z5254,Z1006,Z1006⟩,⟨Z2110,Z6166,Z2110,Z2110⟩,⟨(R u108 Z3105 108),Z6831,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z423 1),Z4470,(R Z7633 u92 92),(R u1 Z423 1)⟩,⟨Z1341,Z5591,Z1341,Z1341⟩,⟨Z2295,Z6316,Z2295,Z2295⟩,⟨Z3359,(R Z6972 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z659 79),(R Z4708 u126 126),Z7758,(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5823,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2479 u44 44),Z6518,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3637,(R Z7111 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R Z7264 u82 82),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5098,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1946 38),Z6062,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u49 Z2929 49),(R Z6736 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4214 u100 100),Z7487,(R u86 Z276 86)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z5275 u100 100),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2144,(R Z6198 u82 82),Z2144,Z2144⟩,⟨Z3200,Z6857,Z3200,Z3200⟩⟩,⟨⟨(R Z484 u26 26),Z4522,(R Z7657 u92 92),(R Z484 u26 26)⟩,⟨Z1401,Z5643,Z1401,Z1401⟩,⟨Z2344,(R Z6371 u88 88),Z2344,Z2344⟩,⟨Z3458,Z7000,Z3458,Z3458⟩⟩,⟨⟨Z702,Z4773,Z7804,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5864,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z6553,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3679,Z7133,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4004,(R Z7293 u88 88),(R u1 Z91 1)⟩,⟨Z950,(R (R Z5156 u100 100) u126 126),Z950,Z950⟩,⟨Z2016,Z6090,Z2016,Z2016⟩,⟨Z2977,(R Z6758 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),Z4324,(R Z7516 u88 88),(R u79 Z341 79)⟩,⟨Z1181,(R Z5306 u126 126),Z1181,Z1181⟩,⟨(R u108 Z2174 108),(R Z6231 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3252 127),Z6890,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z512,(R Z4566 u100 100),Z7693,Z512⟩,⟨Z1490,(R Z5713 u100 100),Z1490,Z1490⟩,⟨Z2361,Z6412,Z2361,Z2361⟩,⟨Z3519,Z7026,Z3519,Z3519⟩⟩,⟨⟨Z723,Z4836,Z723,Z723⟩,⟨Z1772,Z5956,Z1772,Z1772⟩,⟨(R u49 Z2610 49),Z6586,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3716,Z7162,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z160,Z4122,Z7344,Z160⟩,⟨Z976,Z5215,Z976,Z976⟩,⟨(R u38 Z2045 38),Z6130,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3049 127),(R Z6797 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z379,(R Z4366 u126 126),(R Z7543 u88 88),Z379⟩,⟨(R u90 Z1265 90),Z5462,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2218 108),Z6264,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3274 63),(R Z6914 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4648 u126 126),Z7734,(R u108 (R u76 Z604 76) 108)⟩,⟨(R u86 Z1528 86),(R Z5763 u100 100),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z6458 u92 92),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3585,Z7062,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z747 79),(R Z4863 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1825,Z5996,Z1825,Z1825⟩,⟨(R Z2670 u56 56),Z6628,(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3764,(R (R Z7204 u82 82) u88 88),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R Z7245 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),Z5060,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6034 u82 82),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u120 (R u118 Z2888 118) 120),Z6707,(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4176,(R Z7401 u88 88),(R u65 Z233 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5260,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2122,(R Z6174 u82 82),Z2122,Z2122⟩,⟨(R Z3119 u92 92),Z6838,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z440 65),Z4484,(R Z7640 u92 92),(R u65 Z440 65)⟩,⟨Z1355,(R Z5607 u126 126),Z1355,Z1355⟩,⟨Z2318,Z6335,Z2318,Z2318⟩,⟨Z3395,(R Z6976 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z676,(R Z4730 u126 126),Z7772,Z676⟩,⟨Z1624,Z5828,Z1624,Z1624⟩,⟨(R u108 Z2497 108),Z6531,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3649,(R Z7117 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3895,(R Z7269 u82 82),(R u1 Z41 1)⟩,⟨(R Z887 u22 22),Z5120,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1978,Z6067,Z1978,Z1978⟩,⟨(R u113 Z2946 113),Z6741,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4232,(R (R Z7501 u88 88) u92 92),(R u86 Z290 86)⟩,⟨Z1129,Z5288,Z1129,Z1129⟩,⟨Z2154,(R Z6204 u82 82),Z2154,Z2154⟩,⟨(R u63 Z3234 63),Z6866,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z489 76),Z4532,(R Z7667 u92 92),(R u76 Z489 76)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5659,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2349,(R Z6378 u88 88),Z2349,Z2349⟩,⟨Z3467,Z7008,Z3467,Z3467⟩⟩,⟨⟨Z708,Z4782,Z7814,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5883,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2539 113),Z6558,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3684,Z7141,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4012 u100 100),(R Z7310 u88 88),(R u1 Z103 1)⟩,⟨Z963,Z5176,Z963,Z963⟩,⟨Z2027,Z6099,Z2027,Z2027⟩,⟨(R Z2991 u26 26),(R Z6765 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z349,(R Z4332 u100 100),(R Z7523 u88 88),Z349⟩,⟨Z1199,Z5431,Z1199,Z1199⟩,⟨(R u108 Z2178 108),Z6242,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3257 127),Z6895,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4576 u100 100),Z7699,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1495,Z5728,Z1495,Z1495⟩,⟨(R u38 Z2365 38),Z6420,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3539,(R (R Z7039 u82 82) u88 88),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z730 15),Z4847,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,(R Z5964 u82 82),Z1808,Z1808⟩,⟨(R u113 Z2624 113),Z6591,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3722,(R (R Z7174 u82 82) u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4138,Z7352,(R u76 Z172 76)⟩,⟨Z980,Z5235,Z980,Z980⟩,⟨Z2065,Z6136,Z2065,Z2065⟩,⟨(R u127 Z3057 127),(R Z6803 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z390,Z4428,(R Z7549 u88 88),Z390⟩,⟨Z1277,(R Z5467 u100 100),Z1277,Z1277⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨(R u127 (R u120 Z3298 120) 127),Z6928,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z618,Z4660,Z7740,Z618⟩,⟨(R u86 Z1534 86),(R Z5769 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6468 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3596,(R (R Z7083 u88 88) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z751 79),Z4877,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1834,Z6002,Z1834,Z1834⟩,⟨Z2682,Z6640,Z2682,Z2682⟩,⟨Z3793,(R (R Z7208 u82 82) u88 88),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R (R Z7227 u82 82) u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R Z4888 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z6014,Z1871,Z1871⟩,⟨(R Z2724 u54 54),Z6659,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u76 Z184 76),Z4148,Z7361,(R u76 Z184 76)⟩,⟨Z985,Z5243,Z985,Z985⟩,⟨Z2084,Z6144,Z2084,Z2084⟩,⟨Z3086,(R Z6821 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R Z404 u88 88),Z4450,(R Z7561 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1333 90),Z5484,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6290,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3320,(R Z6949 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),Z4680,Z7747,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5777 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6482 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3615,(R Z7091 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R Z7251 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),Z5068,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1931 38),Z6042,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 Z2902 120),Z6722,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z247,Z4196,Z7446,Z247⟩,⟨(R Z1046 u22 22),Z5266,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2133,(R (R Z6186 u82 82) u92 92),Z2133,Z2133⟩,⟨(R u127 Z3162 127),Z6844,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4500,(R Z7648 u92 92),(R u65 Z450 65)⟩,⟨Z1381,Z5628,Z1381,Z1381⟩,⟨Z2330,(R Z6358 u88 88),Z2330,Z2330⟩,⟨Z3417,Z6984,Z3417,Z3417⟩⟩,⟨⟨Z690,(R Z4758 u100 100),Z7791,Z690⟩,⟨(R (R Z1653 u88 88) u92 92),Z5845,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2511 49),Z6539,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3661,Z7122,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3982,(R Z7277 u82 82),(R u65 Z62 65)⟩,⟨Z934,Z5141,Z934,Z934⟩,⟨Z2004,Z6076,Z2004,Z2004⟩,⟨(R u113 Z2956 113),(R Z6748 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4246,(R (R Z7506 u88 88) u92 92),(R u15 Z317 15)⟩,⟨Z1142,Z5294,Z1142,Z1142⟩,⟨(R u108 Z2164 108),(R Z6212 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3242 63),Z6878,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4546,(R Z7675 u92 92),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1464,Z5694,Z1464,Z1464⟩,⟨Z2354,(R Z6390 u88 88),Z2354,Z2354⟩,⟨Z3495,Z7015,Z3495,Z3495⟩⟩,⟨⟨Z716,Z4806,Z7829,Z716⟩,⟨Z1736,Z5911,Z1736,Z1736⟩,⟨(R u49 Z2549 49),Z6568,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3696,Z7151,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R Z7319 u88 88),(R u65 Z118 65)⟩,⟨Z969,(R Z5186 u126 126),Z969,Z969⟩,⟨(R u38 Z2032 38),Z6108,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3018,Z6775,Z3018,Z3018⟩⟩,⟨⟨Z369,Z4346,(R Z7530 u88 88),Z369⟩,⟨Z1235,(R Z5444 u100 100),Z1235,Z1235⟩,⟨Z2187,Z6252,Z2187,Z2187⟩,⟨(R u127 Z3263 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4624,Z7711,(R u79 Z555 79)⟩,⟨Z1503,Z5738,Z1503,Z1503⟩,⟨Z2378,Z6435,Z2378,Z2378⟩,⟨Z3555,(R Z7046 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z737 15),Z4853,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1814 u100 100),Z5978,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2636 113),Z6604,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3756,(R Z7184 u82 82),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3848,(R (R Z7231 u82 82) u92 92),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R Z4893 u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1880 38),Z6019,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6671,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4162,Z7380,(R u1 Z201 1)⟩,⟨Z989,(R Z5248 u100 100),Z989,Z989⟩,⟨Z2107,Z6156,Z2107,Z2107⟩,⟨(R Z3096 u44 44),(R Z6826 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4464,Z7612,(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5504,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6310,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3352,(R Z6956 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z656 79),Z4696,Z7753,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5785 u100 100) u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2476 u44 44),Z6496,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3620,(R Z7108 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R Z7258 u82 82),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5090,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1939 38),(R Z6054 u92 92),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2920 49),Z6728,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4208,Z7470,(R u38 Z262 38)⟩,⟨(R u86 Z1057 86),(R Z5271 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2141,(R Z6194 u82 82),Z2141,Z2141⟩,⟨Z3196,Z6852,Z3196,Z3196⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4513 u100 100),(R Z7653 u92 92),(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1392 u92 92),(R Z5637 u126 126),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2341,(R Z6364 u88 88),Z2341,Z2341⟩,⟨Z3452,Z6994,Z3452,Z3452⟩⟩,⟨⟨Z695,Z4769,Z7799,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5856 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z6546,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3672,Z7128,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R Z7287 u82 82),(R u65 Z68 65)⟩,⟨Z941,(R Z5149 u100 100),Z941,Z941⟩,⟨Z2010,Z6086,Z2010,Z2010⟩,⟨Z2966,(R Z6755 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z334 79),Z4318,(R Z7512 u88 88),(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),Z5301,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2169,(R Z6222 u82 82),Z2169,Z2169⟩,⟨(R u127 Z3249 127),Z6886,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4558 u100 100),Z7688,(R u90 Z502 90)⟩,⟨Z1471,(R Z5710 u100 100),Z1471,Z1471⟩,⟨Z2358,Z6406,Z2358,Z2358⟩,⟨Z3501,Z7021,Z3501,Z3501⟩⟩,⟨⟨Z720,(R Z4828 u100 100),Z7841,Z720⟩,⟨(R (R Z1763 u102 102) u114 114),Z5951,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2597 49),Z6576,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3704,Z7157,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R Z7336 u92 92),(R u65 Z129 65)⟩,⟨Z973,Z5211,Z973,Z973⟩,⟨Z2039,Z6118,Z2039,Z2039⟩,⟨(R u63 Z3025 63),(R (R Z6794 u88 88) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z376,Z4354,(R Z7539 u88 88),Z376⟩,⟨(R Z1260 u26 26),(R Z5454 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2212 u44 44),Z6258,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3268 63),(R Z6910 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4636,Z7729,(R u108 (R u76 Z595 76) 108)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5748,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2396 u102 102),(R Z6454 u92 92),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3575,(R Z7052 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z744 79),(R Z4860 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1821,Z5991,Z1821,Z1821⟩,⟨Z2667,Z6618,Z2667,Z2667⟩,⟨Z3761,(R Z7192 u82 82),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R Z7238 u82 82),(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4900 u126 126),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1918 u102 102) u117 117),Z6030,(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R u127 Z2850 127),Z6699,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4170,Z7396,(R u65 Z225 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5256,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2115,Z6167,Z2115,Z2115⟩,⟨(R u108 Z3109 108),Z6832,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4472,(R Z7634 u92 92),(R u1 Z426 1)⟩,⟨Z1343,(R Z5598 u100 100),Z1343,Z1343⟩,⟨Z2300,Z6318,Z2300,Z2300⟩,⟨Z3375,(R Z6973 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z660 79),Z4716,Z7763,(R u79 Z660 79)⟩,⟨Z1606,Z5824,Z1606,Z1606⟩,⟨(R u108 Z2491 108),Z6519,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3639,(R Z7112 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R Z7265 u82 82),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5101 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u38 Z1948 38) u54 54),Z6063,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u49 Z2932 49),Z6737,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4216 u100 100),(R (R Z7489 u88 88) u92 92),(R u86 Z281 86)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z5276 u100 100) u126 126),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2145,(R Z6200 u82 82),Z2145,Z2145⟩,⟨(R Z3201 u54 54),Z6862,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4524,(R Z7659 u92 92),(R (R Z485 u12 12) u26 26)⟩,⟨Z1403,Z5648,Z1403,Z1403⟩,⟨Z2345,(R Z6372 u88 88),Z2345,Z2345⟩,⟨Z3460,Z7001,Z3460,Z3460⟩⟩,⟨⟨Z705,(R Z4774 u100 100),Z7805,Z705⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5865 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z6554,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3680,Z7134,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4006,(R Z7307 u88 88),(R u1 Z92 1)⟩,⟨Z951,Z5166,Z951,Z951⟩,⟨Z2019,Z6091,Z2019,Z2019⟩,⟨(R Z2988 u26 26),(R Z6760 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4326,(R Z7518 u88 88),(R u79 Z343 79)⟩,⟨Z1187,Z5308,Z1187,Z1187⟩,⟨(R u108 Z2175 108),(R Z6232 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3253 127),Z6891,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4568 u100 100),Z7694,(R u15 Z530 15)⟩,⟨Z1491,(R Z5715 u100 100),Z1491,Z1491⟩,⟨(R u38 Z2362 38),Z6414,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3524,Z7031,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z726 15),Z4838,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1786,Z5958,Z1786,Z1786⟩,⟨(R u113 Z2621 113),Z6587,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3718,Z7167,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4124,Z7345,(R Z162 u12 12)⟩,⟨Z977,Z5218,Z977,Z977⟩,⟨Z2048,Z6131,Z2048,Z2048⟩,⟨(R u127 Z3050 127),(R Z6798 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z380,(R Z4368 u126 126),(R Z7545 u88 88),Z380⟩,⟨(R u90 Z1267 90),(R Z5463 u126 126),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2219 108),Z6266,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z6918 u88 88),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4652,Z7735,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1529,(R Z5764 u100 100),Z1529,Z1529⟩,⟨(R (R Z2400 u102 102) u126 126),(R Z6460 u92 92),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3589,Z7067,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z748 79),(R Z4864 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1828,Z5998,Z1828,Z1828⟩,⟨Z2671,Z6630,Z2671,Z2671⟩,⟨Z3765,(R (R Z7205 u82 82) u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R Z7247 u82 82),(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z5061,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u38 Z1925 38),(R Z6035 u82 82),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 Z2891 120),Z6713,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4184,(R Z7410 u88 88),(R u65 Z237 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5261,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2125,(R (R Z6178 u82 82) u88 88),Z2125,Z2125⟩,⟨Z3124,Z6839,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),Z4488,(R Z7643 u92 92),(R u65 Z441 65)⟩,⟨Z1357,(R Z5610 u100 100),Z1357,Z1357⟩,⟨Z2319,Z6338,Z2319,Z2319⟩,⟨Z3397,(R Z6978 u92 92),Z3397,Z3397⟩⟩,⟨⟨Z677,(R Z4732 u126 126),Z7779,Z677⟩,⟨Z1628,Z5833,Z1628,Z1628⟩,⟨(R u108 Z2498 108),Z6534,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3651,Z7118,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3930,(R Z7271 u82 82),(R u1 Z42 1)⟩,⟨(R Z888 u26 26),Z5125,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1989,Z6068,Z1989,Z1989⟩,⟨(R u113 Z2947 113),Z6742,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4234,(R (R Z7502 u88 88) u92 92),(R Z295 u102 102)⟩,⟨Z1130,Z5290,Z1130,Z1130⟩,⟨Z2155,(R Z6206 u82 82),Z2155,Z2155⟩,⟨(R u63 Z3235 63),Z6868,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4534,(R Z7669 u92 92),(R u90 Z491 90)⟩,⟨Z1447,(R Z5668 u100 100),Z1447,Z1447⟩,⟨(R u38 Z2350 38),(R Z6379 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3488,Z7009,Z3488,Z3488⟩⟩,⟨⟨Z712,(R Z4783 u126 126),Z7819,Z712⟩,⟨Z1712,(R Z5887 u82 82),Z1712,Z1712⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),Z6559,(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,⟨Z3686,Z7144,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,(R Z7312 u88 88),(R u1 Z104 1)⟩,⟨Z964,(R Z5177 u126 126),Z964,Z964⟩,⟨Z2028,(R Z6102 u82 82),Z2028,Z2028⟩,⟨(R u90 Z2995 90),(R Z6767 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z353,Z4338,(R Z7524 u88 88),Z353⟩,⟨(R Z1203 u22 22),Z5432,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2179,Z6244,Z2179,Z2179⟩,⟨(R u127 Z3258 127),Z6897,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4582 u100 100),Z7701,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1496,Z5730,Z1496,Z1496⟩,⟨(R u38 Z2366 38),Z6424,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3543,(R (R Z7041 u82 82) u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z731 15),(R Z4848 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1809,Z5966,Z1809,Z1809⟩,⟨(R u113 Z2632 113),Z6598,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3733,(R (R Z7176 u82 82) u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z173,Z4140,Z7355,Z173⟩,⟨Z981,Z5236,Z981,Z981⟩,⟨(R u120 Z2066 120),Z6138,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u127 Z3061 127),(R Z6805 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z392,(R Z4432 u100 100),(R Z7551 u88 88),Z392⟩,⟨Z1287,(R Z5468 u100 100),Z1287,Z1287⟩,⟨(R u108 Z2269 108),Z6278,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 (R u120 Z3299 120) 127),Z6931,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4668,Z7741,(R u15 Z621 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5770 u100 100),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6470 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3602,(R Z7084 u88 88),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z752 79),Z4879,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1837,Z6004,Z1837,Z1837⟩,⟨(R u120 Z2691 120),Z6644,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3794,(R (R Z7209 u82 82) u88 88),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R (R Z7228 u82 82) u92 92),(R u1 Z6 1)⟩,⟨Z758,Z4889,Z758,Z758⟩,⟨(R u38 Z1873 38),Z6015,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2806,Z6662,Z2806,Z2806⟩⟩,⟨⟨(R Z190 u100 100),(R Z4150 u100 100),Z7367,(R Z190 u100 100)⟩,⟨Z986,Z5245,Z986,Z986⟩,⟨Z2095,Z6146,Z2095,Z2095⟩,⟨(R Z3092 u44 44),(R Z6822 u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z405 u88 88),Z4452,(R Z7563 u88 88),(R Z405 u88 88)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5486,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6291,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3324,(R Z6951 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z646 79),Z4688,Z7748,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5778 u100 100) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6490 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3616,(R Z7092 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R Z7253 u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z794 79),Z5069,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1933 38),(R Z6046 u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u120 (R Z2910 u88 88) 120),Z6724,(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨(R u38 Z251 38),Z4202,Z7449,(R u38 Z251 38)⟩,⟨(R Z1048 u22 22),(R Z5267 u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2134,(R (R Z6188 u82 82) u92 92),Z2134,Z2134⟩,⟨(R u127 Z3163 127),Z6845,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4508,(R Z7649 u92 92),(R u65 Z452 65)⟩,⟨(R Z1388 u92 92),Z5630,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2331,(R Z6359 u88 88),Z2331,Z2331⟩,⟨Z3418,Z6988,Z3418,Z3418⟩⟩,⟨⟨Z691,Z4764,Z7793,Z691⟩,⟨(R Z1656 u88 88),(R Z5849 u126 126),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2512 49),Z6540,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3665,Z7124,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R Z7279 u82 82),(R u65 Z63 65)⟩,⟨Z935,Z5144,Z935,Z935⟩,⟨Z2006,Z6078,Z2006,Z2006⟩,⟨(R u113 Z2958 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4248,(R (R Z7508 u88 88) u92 92),(R u15 Z320 15)⟩,⟨Z1154,Z5296,Z1154,Z1154⟩,⟨(R u108 Z2165 108),(R Z6218 u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3244 63),Z6880,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4548,(R Z7677 u92 92),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1468,Z5698,Z1468,Z1468⟩,⟨Z2355,(R Z6398 u88 88),Z2355,Z2355⟩,⟨Z3496,Z7016,Z3496,Z3496⟩⟩,⟨⟨Z717,Z4809,Z7831,Z717⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5915,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2550 49),Z6570,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3697,Z7152,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R Z7332 u92 92),(R u65 Z126 65)⟩,⟨Z970,(R Z5189 u126 126),Z970,Z970⟩,⟨(R u38 Z2034 38),Z6110,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3019 63),Z6776,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z372,Z4348,(R Z7532 u88 88),Z372⟩,⟨(R Z1256 u26 26),Z5447,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2189,Z6254,Z2189,Z2189⟩,⟨Z3264,(R Z6907 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z556 79),Z4628,Z7714,(R u79 Z556 79)⟩,⟨Z1504,Z5739,Z1504,Z1504⟩,⟨Z2381,Z6438,Z2381,Z2381⟩,⟨Z3560,(R Z7047 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z741 15),Z4855,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1815 u100 100),(R Z5982 u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2645,Z6608,Z2645,Z2645⟩,⟨Z3758,(R Z7185 u82 82),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R (R Z7232 u82 82) u92 92),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),Z4894,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1885,Z6025,Z1885,Z1885⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6690,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4164,Z7387,(R u1 Z212 1)⟩,⟨Z990,Z5251,Z990,Z990⟩,⟨Z2108,Z6158,Z2108,Z2108⟩,⟨(R Z3097 u44 44),(R Z6828 u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4466 u126 126),Z7614,(R u1 Z415 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5508 u126 126),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6312,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3353,(R Z6958 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z657 79),Z4704,Z7755,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5817,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2477 u44 44),Z6500,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3632,(R Z7109 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7259 u82 82),Z35⟩,⟨(R u49 (R u1 Z831 1) 49),Z5091,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1942 38),(R Z6056 u92 92),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2921 49),Z6730,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u38 Z265 38),Z4210,Z7473,(R u38 Z265 38)⟩,⟨(R Z1075 u117 117),(R Z5272 u100 100),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2142,(R Z6195 u82 82),Z2142,Z2142⟩,⟨(R Z3198 u54 54),Z6853,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4514 u100 100),(R Z7654 u92 92),(R (R Z482 u12 12) u26 26)⟩,⟨Z1393,Z5638,Z1393,Z1393⟩,⟨Z2342,(R Z6366 u88 88),Z2342,Z2342⟩,⟨Z3455,Z6997,Z3455,Z3455⟩⟩,⟨⟨Z696,Z4771,Z7800,Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5858,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6547,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3674,Z7130,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,(R Z7289 u82 82),(R u65 Z70 65)⟩,⟨Z948,(R Z5153 u100 100),Z948,Z948⟩,⟨Z2013,Z6087,Z2013,Z2013⟩,⟨Z2971,(R Z6756 u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z335 79),Z4320,(R Z7514 u88 88),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),(R Z5302 u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2172,(R Z6223 u82 82),Z2172,Z2172⟩,⟨(R u127 Z3250 127),(R Z6887 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z503,(R Z4560 u100 100),Z7689,Z503⟩,⟨Z1473,(R Z5711 u100 100),Z1473,Z1473⟩,⟨(R u38 Z2359 38),Z6410,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3510,Z7023,Z3510,Z3510⟩⟩,⟨⟨Z721,Z4831,Z7850,Z721⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6578,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3706,Z7159,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4046 u126 126),(R Z7339 u92 92),(R u65 Z130 65)⟩,⟨Z974,(R Z5212 u100 100),Z974,Z974⟩,⟨(R u38 Z2041 38),(R Z6122 u92 92),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z3037 63),(R Z6795 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z377,Z4356,(R Z7540 u88 88),Z377⟩,⟨(R u90 Z1262 90),Z5457,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2214 u44 44),Z6260,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3270 63),(R Z6911 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4644,Z7731,(R u108 (R u76 Z600 76) 108)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5749 u126 126),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2397 u126 126),(R Z6455 u92 92),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3582,Z7057,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z745 79),(R Z4861 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1822,Z5992,Z1822,Z1822⟩,⟨(R Z2668 u56 56),Z6620,(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3762,(R (R Z7202 u82 82) u88 88),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R Z7239 u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R Z4903 u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1919 u102 102),Z6031,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),Z6700,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4172,(R (R Z7399 u88 88) u92 92),(R u65 Z226 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z5257 u126 126),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2116,(R Z6170 u82 82),Z2116,Z2116⟩,⟨(R u108 Z3111 108),Z6835,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4474 u100 100),(R Z7635 u92 92),(R u65 Z434 65)⟩,⟨Z1344,Z5601,Z1344,Z1344⟩,⟨Z2312,Z6322,Z2312,Z2312⟩,⟨Z3378,(R Z6974 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z669,(R Z4718 u126 126),Z7765,Z669⟩,⟨Z1617,Z5826,Z1617,Z1617⟩,⟨(R u108 Z2492 108),Z6522,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3641,(R Z7114 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R Z7266 u82 82),(R u1 Z39 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z5116,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R u38 Z1950 38) u54 54),Z6064,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u113 Z2940 113),Z6738,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4224,(R Z7490 u88 88),(R u86 Z285 86)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5285,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2146,(R Z6202 u82 82),Z2146,Z2146⟩,⟨(R Z3203 u54 54),Z6863,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u76 Z486 76),Z4526,(R Z7660 u92 92),(R u76 Z486 76)⟩,⟨Z1412,(R Z5653 u100 100),Z1412,Z1412⟩,⟨Z2347,(R Z6374 u88 88),Z2347,Z2347⟩,⟨Z3464,Z7002,Z3464,Z3464⟩⟩,⟨⟨Z706,Z4777,Z7807,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5875,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6555,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3682,Z7136,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4008,(R (R Z7308 u88 88) u92 92),(R u1 Z100 1)⟩,⟨Z952,Z5168,Z952,Z952⟩,⟨Z2024,Z6092,Z2024,Z2024⟩,⟨(R Z2989 u26 26),(R Z6761 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4328,(R Z7519 u88 88),(R u79 Z344 79)⟩,⟨Z1188,(R Z5309 u126 126),Z1188,Z1188⟩,⟨(R u108 Z2176 108),Z6234,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3254 127),Z6893,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4572 u100 100),Z7696,(R u15 Z531 15)⟩,⟨Z1492,(R (R Z5716 u100 100) u126 126),Z1492,Z1492⟩,⟨(R u38 Z2363 38),Z6416,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3536,Z7033,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z727 15),(R Z4839 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1788,Z5960,Z1788,Z1788⟩,⟨(R u113 Z2622 113),Z6588,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3719,Z7169,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z164,Z4130,Z7346,Z164⟩,⟨Z978,Z5220,Z978,Z978⟩,⟨(R Z2055 u56 56),Z6132,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 Z3051 127),(R Z6799 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z383,Z4422,(R Z7546 u88 88),Z383⟩,⟨(R u90 Z1268 90),(R Z5465 u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2223 108),Z6268,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3296 127),(R Z6920 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4656,Z7737,(R u108 (R u76 Z609 76) 108)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5767 u100 100) u126 126),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2401,(R Z6464 u92 92),Z2401,Z2401⟩,⟨Z3591,Z7071,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z749 79),(R Z4866 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1830,Z5999,Z1830,Z1830⟩,⟨(R u120 Z2678 120),Z6632,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3771,(R (R Z7206 u82 82) u88 88),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R Z7248 u82 82),(R u65 Z26 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z5062,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u38 Z1926 38),(R Z6036 u82 82),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u120 (R u118 Z2896 118) 120),(R Z6714 u82 82),(R u120 (R u118 Z2896 118) 120),(R u120 (R u118 Z2896 118) 120)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4186 u126 126),(R Z7423 u92 92),(R u65 Z238 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5262,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2128,(R (R Z6180 u82 82) u88 88),Z2128,Z2128⟩,⟨(R u63 Z3127 63),Z6840,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4492,(R Z7644 u92 92),(R u65 Z446 65)⟩,⟨Z1361,(R Z5613 u100 100),Z1361,Z1361⟩,⟨Z2326,Z6347,Z2326,Z2326⟩,⟨Z3399,(R Z6979 u92 92),Z3399,Z3399⟩⟩,⟨⟨Z682,Z4751,Z7781,Z682⟩,⟨Z1629,(R Z5834 u126 126),Z1629,Z1629⟩,⟨Z2504,Z6535,Z2504,Z2504⟩,⟨Z3652,Z7119,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3950,(R Z7272 u82 82),(R u1 Z43 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5128 u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1999,Z6070,Z1999,Z1999⟩,⟨(R u113 Z2952 113),Z6744,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z4236,(R (R Z7503 u88 88) u92 92),Z300⟩,⟨Z1133,(R Z5291 u126 126),Z1133,Z1133⟩,⟨Z2156,(R Z6208 u82 82),Z2156,Z2156⟩,⟨(R u63 Z3238 63),Z6870,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z492,Z4536,(R Z7670 u92 92),Z492⟩,⟨Z1452,(R (R Z5671 u100 100) u126 126),Z1452,Z1452⟩,⟨Z2351,(R Z6380 u88 88),Z2351,Z2351⟩,⟨Z3489,Z7010,Z3489,Z3489⟩⟩,⟨⟨Z713,Z4800,Z7820,Z713⟩,⟨(R u38 Z1723 38),Z5895,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2543 49),Z6560,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3688,Z7145,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R Z7313 u88 88),(R u65 Z115 65)⟩,⟨Z965,Z5178,Z965,Z965⟩,⟨Z2029,(R Z6103 u82 82),Z2029,Z2029⟩,⟨(R u90 Z3001 90),Z6768,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z365,Z4340,(R Z7525 u88 88),Z365⟩,⟨(R (R Z1204 u22 22) u56 56),(R Z5433 u100 100),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2180,(R Z6246 u92 92),Z2180,Z2180⟩,⟨(R u127 Z3259 127),Z6898,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4584 u100 100),Z7702,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1497,(R Z5731 u126 126),Z1497,Z1497⟩,⟨Z2367,Z6426,Z2367,Z2367⟩,⟨Z3546,(R Z7042 u82 82),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z732 15),(R Z4849 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1810,Z5968,Z1810,Z1810⟩,⟨(R u113 Z2633 113),Z6599,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3735,(R Z7177 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4142,Z7356,(R u76 Z175 76)⟩,⟨Z982,(R Z5237 u100 100),Z982,Z982⟩,⟨(R u120 Z2076 120),Z6139,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u127 Z3062 127),(R Z6818 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4440,(R Z7553 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1320 90),(R Z5469 u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2271 108),Z6279,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3300 127),Z6945,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4672 u126 126),Z7742,(R u15 Z622 15)⟩,⟨(R u90 Z1538 90),(R Z5772 u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6472 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3604,(R Z7085 u88 88),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z753 79),Z4883,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1840 u44 44),Z6006,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2697 u100 100) u114 114),Z6650,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3799,(R (R Z7211 u82 82) u88 88),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3842,(R (R Z7229 u82 82) u92 92),(R u1 Z7 1)⟩,⟨(R u15 Z760 15),Z4890,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1874 38),Z6016,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2820 63),Z6663,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z194,(R Z4152 u100 100),Z7373,Z194⟩,⟨Z987,(R Z5246 u126 126),Z987,Z987⟩,⟨Z2104,Z6147,Z2104,Z2104⟩,⟨(R Z3094 u44 44),(R Z6823 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z406,Z4454,(R Z7565 u88 88),Z406⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5499,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u108 Z2280 108),Z6292,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3325,(R Z6952 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z647 79),(R Z4692 u126 126),Z7750,(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5779 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,Z6494,Z2454,Z2454⟩,⟨Z3618,(R Z7094 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R Z7254 u82 82),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5071,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1935 38),(R Z6048 u88 88),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2912,Z6725,Z2912,Z2912⟩⟩,⟨⟨(R u38 Z256 38),Z4204,Z7452,(R u38 Z256 38)⟩,⟨(R u86 Z1051 86),(R Z5269 u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2135,(R Z6190 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3166 127),Z6847,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,(R Z4510 u126 126),(R Z7651 u92 92),Z455⟩,⟨(R Z1389 u92 92),Z5634,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2338,(R Z6362 u88 88),Z2338,Z2338⟩,⟨Z3420,Z6992,Z3420,Z3420⟩⟩,⟨⟨Z693,Z4766,Z7795,Z693⟩,⟨(R (R Z1657 u88 88) u92 92),Z5853,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2514 49),Z6542,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3668,Z7125,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R Z7280 u82 82),(R u65 Z65 65)⟩,⟨Z939,Z5146,Z939,Z939⟩,⟨Z2007,Z6079,Z2007,Z2007⟩,⟨Z2961,(R (R Z6752 u82 82) u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),(R Z4250 u126 126),(R (R Z7509 u88 88) u92 92),(R u79 Z328 79)⟩,⟨Z1167,(R Z5297 u126 126),Z1167,Z1167⟩,⟨(R u108 Z2166 108),(R Z6219 u82 82),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3247 63),Z6882,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4550 u126 126),(R Z7682 u92 92),(R u76 Z500 76)⟩,⟨Z1469,(R Z5704 u126 126),Z1469,Z1469⟩,⟨(R u38 Z2356 38),(R Z6399 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3498,Z7018,Z3498,Z3498⟩⟩,⟨⟨Z718,Z4811,Z7837,Z718⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5931,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2551 49),Z6572,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3699,Z7154,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R Z7333 u92 92),(R u65 Z127 65)⟩,⟨Z971,Z5209,Z971,Z971⟩,⟨Z2035,(R Z6114 u88 88),Z2035,Z2035⟩,⟨(R u63 Z3023 63),Z6778,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z374,Z4350,(R Z7535 u88 88),Z374⟩,⟨(R Z1257 u26 26),Z5452,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2204,Z6255,Z2204,Z2204⟩,⟨(R u63 Z3265 63),(R Z6908 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4632,Z7715,(R u79 Z557 79)⟩,⟨Z1510,(R Z5742 u126 126),Z1510,Z1510⟩,⟨Z2387,Z6447,Z2387,Z2387⟩,⟨Z3561,(R Z7049 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z742 79),Z4857,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z5986,Z1817,Z1817⟩,⟨Z2647,Z6615,Z2647,Z2647⟩,⟨Z3759,(R (R Z7188 u82 82) u88 88),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R (R Z7234 u82 82) u92 92),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R Z4897 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,Z6026,Z1897,Z1897⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6691,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4166,Z7392,(R u1 Z213 1)⟩,⟨Z995,Z5252,Z995,Z995⟩,⟨Z2109,Z6159,Z2109,Z2109⟩,⟨(R u108 Z3100 108),Z6829,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4468 u126 126),Z7629,(R u1 Z420 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5587,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6314,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3357,(R Z6971 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z658 79),(R Z4706 u126 126),Z7756,(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5819,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2478,Z6510,Z2478,Z2478⟩,⟨Z3633,(R Z7110 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R Z7262 u82 82),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5092 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u38 Z1945 38) u54 54),Z6058,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u49 Z2927 49),(R Z6731 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4212,Z7485,(R Z268 u22 22)⟩,⟨(R u86 Z1110 86),(R Z5273 u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2143,(R Z6196 u82 82),Z2143,Z2143⟩,⟨(R Z3199 u54 54),Z6855,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4516 u100 100),(R Z7656 u92 92),(R (R Z483 u12 12) u26 26)⟩,⟨Z1399,Z5639,Z1399,Z1399⟩,⟨Z2343,(R Z6368 u88 88),Z2343,Z2343⟩,⟨Z3456,Z6998,Z3456,Z3456⟩⟩,⟨⟨Z697,Z4772,Z7802,Z697⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5859 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z6548,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3675,Z7131,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,Z4002,(R Z7291 u82 82),Z88⟩,⟨Z949,(R Z5155 u100 100),Z949,Z949⟩,⟨Z2015,Z6088,Z2015,Z2015⟩,⟨Z2976,(R Z6757 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z340 79),Z4322,(R Z7515 u88 88),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z5303,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2173 108),(R Z6230 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3251 127),(R Z6889 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4564 u100 100),Z7690,(R u90 Z504 90)⟩,⟨Z1478,(R Z5712 u100 100),Z1478,Z1478⟩,⟨Z2360,Z6411,Z2360,Z2360⟩,⟨Z3517,Z7024,Z3517,Z3517⟩⟩,⟨⟨Z722,Z4834,Z722,Z722⟩,⟨Z1770,Z5955,Z1770,Z1770⟩,⟨(R u49 Z2606 49),Z6580,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3710,Z7160,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R Z4048 u126 126),(R Z7340 u92 92),Z141⟩,⟨Z975,Z5214,Z975,Z975⟩,⟨(R u38 Z2043 38),Z6126,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3045 127),(R Z6796 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z378,Z4364,(R Z7542 u88 88),Z378⟩,⟨(R u90 Z1264 90),Z5460,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2217 108),Z6262,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3271 63),(R Z6913 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4646 u126 126),Z7733,(R u76 Z602 76)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5762 u100 100),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z6456 u92 92),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3583,Z7058,Z3583,Z3583⟩⟩,⟨⟨(R u79 Z746 79),(R Z4862 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1824,Z5994,Z1824,Z1824⟩,⟨(R Z2669 u56 56),Z6627,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3763,(R (R (R Z7203 u82 82) u88 88) u92 92),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R Z7244 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),Z5058,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6032,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u120 (R u118 Z2886 118) 120),Z6706,(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4174,(R Z7400 u88 88),(R u65 Z227 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5258 u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2121,(R Z6172 u82 82),Z2121,Z2121⟩,⟨(R u108 Z3114 108),Z6836,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4476 u100 100),(R Z7639 u92 92),(R u65 Z437 65)⟩,⟨Z1349,Z5604,Z1349,Z1349⟩,⟨Z2316,Z6334,Z2316,Z2316⟩,⟨Z3392,(R Z6975 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z671,(R Z4720 u126 126),Z7767,Z671⟩,⟨Z1623,(R Z5827 u126 126),Z1623,Z1623⟩,⟨(R u108 Z2493 108),Z6530,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3642,(R Z7115 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R Z7268 u82 82),(R u1 Z40 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5117 u100 100),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1977,Z6066,Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6740,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4228,(R Z7494 u88 88),(R u86 Z287 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5286,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2153,(R Z6203 u82 82),Z2153,Z2153⟩,⟨(R u63 Z3233 63),Z6865,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4528,(R Z7663 u92 92),(R u90 (R u76 Z488 76) 90)⟩,⟨(R Z1416 u26 26),Z5656,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2348,(R Z6375 u88 88),Z2348,Z2348⟩,⟨Z3465,Z7006,Z3465,Z3465⟩⟩,⟨⟨Z707,Z4780,Z7812,Z707⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5879,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z6556,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3683,Z7138,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4010 u100 100),(R Z7309 u88 88),(R u1 Z102 1)⟩,⟨Z961,Z5174,Z961,Z961⟩,⟨Z2025,Z6098,Z2025,Z2025⟩,⟨(R Z2990 u26 26),(R Z6763 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4330 u100 100),(R Z7522 u88 88),(R u79 Z346 79)⟩,⟨Z1190,(R Z5312 u126 126),Z1190,Z1190⟩,⟨(R u108 Z2177 108),(R Z6238 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3256 127),Z6894,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4574 u100 100),Z7698,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1494,Z5726,Z1494,Z1494⟩,⟨Z2364,Z6418,Z2364,Z2364⟩,⟨Z3538,Z7035,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z728 15),Z4842,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1789,(R Z5962 u82 82),Z1789,Z1789⟩,⟨(R u113 Z2623 113),Z6590,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3721,Z7171,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4132,Z7349,(R Z165 u12 12)⟩,⟨Z979,(R Z5221 u126 126),Z979,Z979⟩,⟨(R u120 Z2064 120),Z6134,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 Z3056 127),(R Z6802 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z386,Z4426,(R Z7548 u88 88),Z386⟩,⟨(R u90 Z1271 90),(R Z5466 u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2224 108),Z6270,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3297 127),Z6925,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4658,Z7738,(R (R u76 Z612 76) u92 92)⟩,⟨(R u90 Z1532 90),(R Z5768 u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6466 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3595,Z7081,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4867 u100 100) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1831,Z6000,Z1831,Z1831⟩,⟨(R u120 Z2680 120),Z6638,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3773,(R (R Z7207 u82 82) u88 88),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R Z7249 u82 82),(R u65 Z27 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z5063 u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u38 Z1928 38),Z6038,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 (R u118 Z2897 118) 120),(R Z6719 u92 92),(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4188 u126 126),(R Z7427 u92 92),(R u65 Z239 65)⟩,⟨Z1023,Z5263,Z1023,Z1023⟩,⟨Z2130,(R Z6182 u82 82),Z2130,Z2130⟩,⟨(R u63 Z3128 63),Z6841,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4496,(R Z7645 u92 92),(R u65 Z447 65)⟩,⟨Z1364,(R Z5615 u100 100),Z1364,Z1364⟩,⟨Z2327,(R (R Z6354 u88 88) u92 92),Z2327,Z2327⟩,⟨Z3412,(R Z6981 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z688,Z4756,Z7783,Z688⟩,⟨Z1630,Z5839,Z1630,Z1630⟩,⟨(R u49 Z2509 49),Z6536,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3654,Z7120,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3978,(R Z7274 u82 82),(R u1 Z44 1)⟩,⟨Z917,Z5134,Z917,Z917⟩,⟨Z2001,Z6072,Z2001,Z2001⟩,⟨(R u113 Z2953 113),Z6745,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4238,(R (R Z7504 u88 88) u92 92),(R u15 Z308 15)⟩,⟨Z1136,Z5292,Z1136,Z1136⟩,⟨(R Z2162 u44 44),(R Z6210 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3239 63),Z6871,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4538,(R Z7672 u92 92),(R u90 Z495 90)⟩,⟨Z1453,Z5689,Z1453,Z1453⟩,⟨Z2352,(R Z6387 u88 88),Z2352,Z2352⟩,⟨Z3491,Z7012,Z3491,Z3491⟩⟩,⟨⟨Z714,Z4802,Z7822,Z714⟩,⟨(R u38 Z1729 38),Z5903,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2544 49),Z6566,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3690,Z7146,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4024,(R Z7316 u88 88),(R u65 Z116 65)⟩,⟨Z966,Z5179,Z966,Z966⟩,⟨Z2030,(R Z6104 u82 82),Z2030,Z2030⟩,⟨(R u90 Z3007 90),Z6769,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z366,Z4342,(R Z7527 u88 88),Z366⟩,⟨(R (R Z1205 u22 22) u56 56),Z5436,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2181,(R Z6248 u92 92),Z2181,Z2181⟩,⟨(R u127 Z3260 127),Z6900,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4586 u100 100) u126 126),Z7705,(R u79 Z550 79)⟩,⟨Z1499,Z5734,Z1499,Z1499⟩,⟨(R u38 Z2368 38),Z6428,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3547,(R Z7043 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z734 15),Z4851,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1812 u100 100),Z5970,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2634 113),Z6600,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3738,(R Z7178 u82 82),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4144,Z7358,(R u76 Z178 76)⟩,⟨Z983,Z5239,Z983,Z983⟩,⟨(R (R Z2078 u100 100) u102 102),Z6140,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z3063 127),(R Z6819 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4444,(R Z7554 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1321 90),(R Z5471 u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6280,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3317,(R (R Z6947 u88 88) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z631 15),Z4676,Z7744,(R u15 Z631 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5774 u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6478 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3613,(R Z7088 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z754 79),Z4885,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1843 u44 44),Z6007,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2713 49),Z6652,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3800,(R (R Z7212 u82 82) u88 88),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34146 ok34146)
